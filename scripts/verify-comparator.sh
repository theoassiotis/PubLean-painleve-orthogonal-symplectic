#!/usr/bin/env bash
set -euo pipefail

# Run from a dedicated checkout with pinned dependencies already available.
# The second argument is a new or empty directory for verification logs.
if [[ $# != 2 || ( $1 != native && $1 != docker ) ]]; then
  echo "Usage: $0 {native|docker} EVIDENCE_DIR" >&2
  exit 2
fi
mode=$1
mkdir -p "$2"
evidence=$(cd "$2" && pwd -P)
if [[ -n $(ls -A "$evidence") ]]; then
  echo "Use an empty evidence directory." >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$root"
if [[ $(uname -s) != Linux ]]; then
  echo "Comparator sandbox verification requires Linux." >&2
  exit 2
fi
if [[ -L .lake || -L .lake/packages || -L .lake/build ]]; then
  echo "Use a dedicated build and package directory inside this checkout." >&2
  exit 2
fi

lean_prefix=$(realpath "$(lean --print-prefix)")
export PATH="$lean_prefix/bin:$PATH"
export LEAN_NUM_THREADS=2
# Restrict inherited CPU affinity as the inner bwrap clears environment variables.
affinity=$(python3 -c 'import os; print(",".join(map(str, sorted(os.sched_getaffinity(0))[:2])))')
time_limit=${COMPARATOR_TIMEOUT:-30m}

run() {
  local label=$1 status=0
  shift
  printf '%s\n' "$label"
  {
    printf 'command:'
    printf ' %q' "$@"
    printf '\n'
    TIMEFORMAT='elapsed seconds: %R'
    time "$@"
  } > "$evidence/$label.log" 2>&1 || status=$?
  printf '%s\t%d\n' "$label" "$status" | tee -a "$evidence/status.tsv"
  return "$status"
}

{
  cat verification/source.json
  sha256sum lean-toolchain lake-manifest.json lakefile.toml comparators/ComparatorChecks/*.lean comparators/*.json
  lean --version
  lake --version
  printf 'mode: %s\nCPU affinity: %s\n' "$mode" "$affinity"
} > "$evidence/source.log"
expected=$(sed 's|^leanprover/lean4:v||' lean-toolchain)
if [[ $(lean --version) != "Lean (version $expected,"* ]]; then
  echo "The active Lean toolchain does not match lean-toolchain." >&2
  exit 2
fi

python3 verification/check.py > "$evidence/source-check.log"

run project-build taskset -c "$affinity" lake build
# Delete only the generated check artifacts in this dedicated checkout, so the
# comparator elaborates the Challenge and Solution sources inside its sandbox.
rm -rf .lake/build/{lib/lean,ir}/ComparatorChecks

comparator=(taskset -c "$affinity" lake comparator)
if [[ $mode == docker ]]; then
  # Only the Dockerfile enters the public-base build context. The checks then
  # run offline, with no credential mounts and with the stock inner bwrap.
  image=$(docker build --quiet - < comparators/Dockerfile)
  printf 'sandbox image: %s\n' "$image" >> "$evidence/source.log"
  docker run --rm --network none "$image" dpkg-query -W bubblewrap git >> "$evidence/source.log"
  comparator=(docker run --rm --network none
    --user "$(id -u):$(id -g)"
    --security-opt seccomp=unconfined --security-opt systempaths=unconfined
    --mount "type=bind,src=$root,dst=$root,readonly"
    --mount "type=bind,src=$root/.lake,dst=$root/.lake"
    --mount "type=bind,src=$lean_prefix,dst=$lean_prefix,readonly"
    --workdir "$root"
    --env "PATH=$lean_prefix/bin:/usr/bin:/bin"
    "$image" taskset -c "$affinity" lake comparator)
fi

# Each invocation checks statement agreement, allowed axioms, and all the
# bundled kernels (including Lean's default kernel). Run them sequentially.
status=0
for suite in main support laplace; do
  run "$suite" timeout --kill-after=30s "$time_limit" "${comparator[@]}" \
    "--config=comparators/$suite.json" --paranoid || status=1
done
exit "$status"
