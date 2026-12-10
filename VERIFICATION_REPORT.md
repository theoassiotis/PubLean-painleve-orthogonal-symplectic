# Verification report

The mathematical source identifier is `50b3de561290342e9aab7d9d30a65b6e1078dea1a88a938ee475f31c10b0d5c4`, computed from the ordered executable-token digests of the mathematical library and bundled companion sources. File-level identifiers are in [verification/lean-sources.json](verification/lean-sources.json).

## Historical proof checks

The retained evidence records Linux checks on 6 December 2026 with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All ten configured declarations passed Comparator's statement agreement and permitted-axiom checks. Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron accepted each solution export.

| Historical check | Result | Elapsed |
| --- | --- | --- |
| Ordinary project build, 6,733 jobs | Exit 0 | 5.2 seconds |
| Main comparator, seven declarations | Exit 0 | 1,249.741 seconds |
| Support comparator, two declarations | Exit 0 | 324.988 seconds |
| Lemma 6.2 comparator, one declaration | Exit 0 | 260.540 seconds |

The original mathematical sources, challenge and solution tokens, theorem names, configuration contents, public pins and effective companion sources are preserved in this snapshot. Packaging changes comprise comments, local dependency paths, comparator source placement and standalone verification entry points. The historical checks apply to the prior executable mathematical sources and configurations. The source compilation below validates the local-path arrangement. Comparator and standalone kernel results in this report retain their historical scope.

The [evidence directory](verification/evidence/main.log) contains selected historical command, export and kernel verdict lines, exit statuses, axiom queries and unsuccessful sandbox launch probes. Machine paths and launcher labels have been normalised. Replayed warnings and private provenance records are omitted. The copied evidence files have individual SHA-256 hashes in [verification/files.sha256](verification/files.sha256). The full raw originals are preserved separately.

## Earlier source checks on 10 December 2026

The source checks compare executable Lean tokens and non-comment layout with the fixed mathematical baseline, inspect local dependency completeness, validate file and statement manifests, check documentation links and inspect the existing verification claims against their evidence. The reproducible source validator is [verification/check.py](verification/check.py). Its final result is recorded in `verification/evidence/source-check.txt`. Shell entry points were syntax checked. These checks perform no Lean build, comparator execution or standalone kernel replay.



## Fresh source build on 10 December 2026

The tested Lean source and build inputs are commit `e9b4e014671050945bf13ee169d50e04107cc04b`. The checkout was cloned from that uploaded commit into a new build directory on Linux x86-64. It initially contained no compiled paper or companion artifacts. All required companion sources came from `vendor/`. The nine public dependencies were fetched at the committed revisions. Their matching standard build caches were reused. The build used Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with two Lean threads and CPU affinity 0,1.

| Check | Result | Scope |
| --- | --- | --- |
| `lake resolve-deps` | Exit 0 | Nine pinned public Git dependencies and the bundled local package graph |
| `lake --no-cache build` | Exit 0, 4,577.250 seconds | 6,733 jobs, including all 262 owned modules and the required companion proof closure |
| `lake --no-cache build ComparatorChecks` | Exit 0, 14.383 seconds | Compilation of the existing challenge and solution modules |
| `lake env lean verification/Check.lean` | Exit 0, 5.317 seconds | Ten named statement/axiom consumers and the `MainStatements` example |
| Source inventory and contract validator | Exit 0 | File hashes, Lean fingerprints, package paths, pins, statement contracts and links |

Each of the ten solution axiom queries reported exactly `propext`, `Classical.choice` and `Quot.sound`. The Lean search paths were confined to the fresh checkout and pinned toolchain. The working Lean files, toolchain, dependency manifest and Lake settings were unchanged throughout compilation.

The standalone source validator required a directory-scope correction. Its initial configuration scan reached installed dependencies under `.lake` and compared an upstream input tag with the root's resolved revision. It now excludes generated `.lake` and `.git` configuration directories, consistently with its source inventory. Installed public checkout revisions were verified separately against the root manifest. The corrected validator passed with the populated dependency tree. The checker's exact digest is recorded in the environment evidence.

The statement consumer requires the verification library's compiled modules. Its initial invocation after the default build reported an unknown `ComparatorChecks` module prefix. Building `ComparatorChecks` supplied those modules, and the consumer then passed. The README now includes this prerequisite. Challenge placeholders remain confined to their designated files and are distinct from the accepted solution proofs.

The changes associated with this build comprise that Python configuration-scan correction, the README prerequisite, this report, new verification evidence and the file inventory. Lean definitions, statements, proofs, imports, namespaces, dependency pins and comparator configurations remain identical to the tested source commit.

[Build log](verification/evidence/clean-build.log) · [Environment and source identity](verification/evidence/clean-build-environment.json) · [Verification-library compilation](verification/evidence/verification-library-build.log) · [Interface and axiom output](verification/evidence/interface.log) · [Check exit statuses](verification/evidence/clean-build-status.tsv) · [Final source validation](verification/evidence/source-validation.log)

The two unsuccessful setup/check invocations are retained in [the initial source-validation log](verification/evidence/source-validation-initial.log) and [the interface prerequisite log](verification/evidence/interface-before-library-build.log). New log copies normalise checkout, toolchain and runtime path prefixes. Diagnostic messages, warnings, exit statuses and historical evidence are preserved.

This record establishes compilation and the displayed interface/axiom checks for the specified sources. Paper correspondence and mathematical scope remain as documented in CORRESPONDENCE.md and CORRECTIONS.md. Comparator, independent-kernel and proof-export results remain the historical results above.

[Commands and check scope](VERIFICATION.md) · [Mathematical scope](CORRESPONDENCE.md)
