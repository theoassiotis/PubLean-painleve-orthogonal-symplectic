# Verification

Use Lean 4.35.0 and the committed manifest. The source-only check requires Python 3.11 or later.

```bash
python3 verification/check.py
lake build
lake build ComparatorChecks
lake env lean verification/Check.lean
bash scripts/verify.sh native /tmp/orthosymplectic-evidence
```

The Python check validates inventory hashes, executable Lean tokens, the exact statement ledger, intentional challenge holes, local import availability, pinned public packages, local Lake requirements and documentation links. It performs no elaboration.

The Lean consumer checks the ten comparator statements and their transitive axioms. Comparator compares challenge and solution types and verifies the permitted axioms, then runs Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron sequentially using `--paranoid`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Intentional proof placeholders occur only in the designated Challenge modules.

The main and support challenges import the statement interface and its transitive mathematical dependencies. The Lemma 6.2 challenge imports only Mathlib and spells out the Laplace transform, complex powers and Gamma integral. The named production proof for Lemma 6.2 is absent from that challenge's imports.

The `docker` mode supplies the existing offline rootless container arrangement for systems where direct Bubblewrap namespace creation fails. It allows nested namespaces and proc mounts in the outer container while retaining the stock inner Bubblewrap sandbox. It mounts the dedicated source tree and toolchain read-only and the local build directory writable. No sandbox-disabling comparator option is used. The image recipe is in `comparators/Dockerfile`. The two-CPU affinity cap and 30-minute per-suite timeout are retained.

[Results and evidence](VERIFICATION_REPORT.md) · [Statement contracts](verification/statements.json)
