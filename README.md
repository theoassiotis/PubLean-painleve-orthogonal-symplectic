# Painlevé representations for orthogonal and symplectic joint moments

This Lean 4 formalisation accompanies *Painlevé representations for joint moments of characteristic polynomials from the orthogonal and unitary symplectic groups*, arXiv:2610.29947v1 (21 October 2026).

The principal exports prove the joint-moment limits for USp(2N) and SO(2N), their representation through a distinguished σ-Painlevé III solution, and the Jacobi hard-edge distributional limit. They retain complex exponents in the ranges specified in Theorems 1.3 and 1.5. The standard Bessel convention requires the scaling corrections documented below.

The entry point is `PainleveOrthogonalSymplectic.lean`. Exact definitions and proposition types are in `PainleveOrthogonalSymplectic/Statements.lean`, and the principal bundle is `PainleveOrthogonalSymplectic.mainStatements`.

Use Lean 4.35.0 and the committed dependency manifest.

```bash
lake build
lake build ComparatorChecks
python3 verification/check.py
lake env lean verification/Check.lean
bash scripts/verify-comparator.sh native /tmp/orthosymplectic-evidence
```

The comparator command also supports `docker` in place of `native` for the documented nested Bubblewrap arrangement. It performs substantial proof checking. The Python command runs source and inventory checks.

[Paper correspondence](CORRESPONDENCE.md) · [Mathematical corrections](CORRECTIONS.md) · [Verification commands](VERIFICATION.md) · [Verification results](VERIFICATION_REPORT.md) · [Dependencies](DEPENDENCIES.md) · [References](REFERENCES.md)

The release uses the [Apache License 2.0](LICENSE). Retained third-party terms and attributions are listed in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
