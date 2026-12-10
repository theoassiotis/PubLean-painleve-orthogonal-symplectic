# Mathematical corrections and scope

Each entry refers to arXiv:2610.29947v1. The formalisation preserves the standard Bessel kernel of Definition 1.1.

## C01 — hard-edge scaling, Definition 1.1, (6)–(8), Proposition 1.11 (28)

The standard Bessel points arise from 4N² times the Jacobi coordinates. The kernel at the N² coordinate scale is 4Kₐ(4u,4v). Thus the printed limit e(a) in Proposition 1.11 becomes 4e(a), and the moment statistic printed as 1+e(a)/2 becomes 1+2e(a). At a=h=1 the finite Jacobi mean tends to 3/2, while the printed standard-scale statistic has mean 9/8. This also agrees with the slope −1−1/(2a) in Proposition 1.10. An alternative paper convention is to redefine the Bessel process on the quarter scale and keep the printed formulas.

The implementation uses `standardBesselInverseSum`, `limitStatistic`, `standardScaledJacobiKernel` and `proposition1_11`. The correction propagates to both main moment theorems and their Laplace transforms.

## C02 — USp prefactor, Theorem 1.3 (6), Remark 1.4

A principal-complex-square-root reading of the printed Barnes expression gives the wrong sign for −3/2<s<−1 and has removable singular arguments. Use the positive continuation. Apart from the factor 2^(s²/2), its square is

```text
[G(2+s)^2 / G(3+2s)] · [2^(2s+1) Γ(s+3/2) / √π].
```

Barnes recurrence and Gamma duplication identify it with the intended expression away from the removable singularities. At s=−1 the full factor is 1. `uspConstant` and `GroupNormalisations.lean` give the positive formula and normalised pure Haar limit. This preserves the full USp range and positivity at h=0.

## C03 — complex moments and positive rank, (1), (2), Lemma 1.6, Lemma 6.2

Finiteness of complex expectations and transform integrals is expressed as absolute integrability. Complex powers use the real logarithm on positive bases, and the zero-base conventions affect Haar-null sets. Finite formulas involving inverse rank powers take N>0. These conventions are explicit in `positiveCpow`, `USpLemma1_6`, `SOLemma1_6` and `laplace_moment_identity`. They specify the mathematical meaning of the printed formulas.

## C04 — Cauchy splitting, Remark 2.2 (31)

Subtract the pole value e^ξ of e^(−v) at v=−ξ inside the Cauchy integral. The remaining analytic term is a divided difference. The nonanalytic term has prefactor 1 after cancellation with e^(−ξ). The Cauchy factor in RHP 2.1(d) and (30) is retained. The origin-factor and expansion modules implement this decomposition, which enters the small-time coefficient estimates.

## C05 — RHP uniqueness, RHP 2.1 (29)

The formalised RHP uses a normalised remainder bounded uniformly throughout all three open off-ray sectors, and ordinary one-sided traces on the rays away from zero. A reading using only bounds on each fixed closed subsector permits nontrivial entire determinant-one left multipliers concentrated near an excluded ray, so it does not imply literal uniqueness. The uniform bound and ordinary traces permit holomorphic gluing and Liouville's theorem. Values outside the domain are specified by zero extension.

The exact conditions are `ModelRH.infinity`, `rhTrace` and `ModelRH.extension` in `Statements.lean`. The existence construction verifies them and `RHUniqueness.lean` proves uniqueness. Theorem 1.5 concerns this RHP and its coefficient. The weaker subsector-only uniqueness implication remains outside the formalised scope.

## C06 — differentiated estimates, Proposition 4.3, Lemma 4.4 and §6

In the proof of Proposition 4.3 use the differentiated small-x asymptotic v′(x) → 1/a for a>0. The printed O(x²) remainder after the linear term is too strong for 0<a<1 and at a=1. After (89) the large-radius absorption requires |ξ|≥2B̃. In (165) use the local analytic prefactor and the Ω₃ entry e^(−iπa). In (172) use exactly −(v(z)−v(0))/2 as the leading term, since the displayed correction already absorbs the (a+b)/(2N) multiple of that term. For (174) the average is weighted by y^k ρₐ,ₖ₊₁(xy), whose endpoint exponent is integrable for a>−1.

These changes appear in `RHModelSigmaLeadingPositive.lean`, the uniform spectral jet and physical left-origin modules, and the averaged-jet identities used in Section 6. They support Propositions 1.8–1.10 and passage through the moment integral.

## C07 — degree zero, (139)

Use the beta value Γ(a+1)Γ(b+1)/Γ(a+b+2) for the degree-zero squared norm. The unsimplified Gamma quotient has a removable singularity at a+b=−1. The endpoint polynomial and diagonal-bound calculations use the beta expression, retaining the full shape range a,b>−1.

## S01 — alternative proof forms and partial coverage

The finite-N σ-Painlevé V equation is transported from a deformed Laguerre determinant through a reciprocal substitution. The contour construction uses a six-piece polygon variant with equivalent matching data. Proposition 1.7 follows from the stronger finite-rank representation and its zeroth derivative estimate and extends the printed b>0 restriction to b>−1 for a>0.

The individual Neumann-power majorant in Lemma 3.6, the literal quotient in Proposition 4.3 at a zero derivative, and the full raw matrix cutoff scope in Lemmas 4.8–4.10 are partial in the senses detailed in [CORRESPONDENCE.md](CORRESPONDENCE.md). The scalar bounds required by the main results have their full stated quantifiers. These are limitations of auxiliary formalised scope.
