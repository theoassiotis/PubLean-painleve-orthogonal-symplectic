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

The original mathematical sources, challenge and solution tokens, theorem names, configuration contents, public pins and effective companion sources are preserved in this snapshot. Packaging changes comprise comments, local dependency paths, comparator source placement and standalone verification entry points. The historical checks apply to the prior executable mathematical sources and configurations. They do not establish that the changed Lake path arrangement builds from a fresh checkout. A fresh clean build and comparator execution of this packaged snapshot have not been performed.

The [evidence directory](verification/evidence/main.log) contains selected historical command, export and kernel verdict lines, exit statuses, axiom queries and unsuccessful sandbox launch probes. Machine paths and launcher labels have been normalised. Replayed warnings and private provenance records are omitted. The copied evidence files have individual SHA-256 hashes in [verification/files.sha256](verification/files.sha256). The full raw originals are preserved separately.

## Source checks performed on 10 December 2026

The source checks compare executable Lean tokens and non-comment layout with the fixed mathematical baseline, inspect local dependency completeness, validate file and statement manifests, check documentation links and inspect the existing verification claims against their evidence. The reproducible source validator is [verification/check.py](verification/check.py). Its final result is recorded in `verification/evidence/source-check.txt`. Shell entry points were syntax checked. These checks perform no Lean build, comparator execution or standalone kernel replay.

[Commands and check scope](VERIFICATION.md) · [Mathematical scope](CORRESPONDENCE.md)
