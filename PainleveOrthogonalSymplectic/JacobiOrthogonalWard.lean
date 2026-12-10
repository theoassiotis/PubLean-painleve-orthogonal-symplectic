import PainleveOrthogonalSymplectic.JacobiOrthogonalTime
import SymplecticOrthogonal.JacobiHankelEntry

/-! Fixed-time one-dimensional Ward identities for the deformed Jacobi
orthogonal polynomials. All endpoint statements below use positive time. -/

set_option autoImplicit false

open Filter MeasureTheory Set Polynomial Finset
open scoped Topology BigOperators

open private jacobiPolynomialCore from PainleveOrthogonalSymplectic.JacobiOrthogonalRH

namespace PainleveOrthogonalSymplectic
noncomputable section

/-- Pairing against a degree-`n` monic orthogonal polynomial extracts the
leading coefficient of every polynomial of degree at most `n`. -/
theorem inverseJacobiPairing_eq_topCoeff {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) (Q : ℝ[X])
    (hQ : Q.natDegree ≤ n) :
    inverseJacobiPairing a b t (jacobiOrthogonalPolynomial ha hb ht n) Q =
      Q.coeff n * jacobiOrthogonalNorm ha hb ht n := by
  let : InnerProductSpace.Core ℝ ℝ[X] := jacobiPolynomialCore ha hb ht
  let : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  change inner ℝ (jacobiOrthogonalPolynomial ha hb ht n) Q = _
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hQ)]
  rw [inner_sum, sum_range_succ]
  have hz : (∑ j ∈ range n, inner ℝ (jacobiOrthogonalPolynomial ha hb ht n)
      (C (Q.coeff j) * X ^ j)) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [← Polynomial.smul_eq_C_mul, inner_smul_right]
    change Q.coeff j * inverseJacobiPairing a b t
      (jacobiOrthogonalPolynomial ha hb ht n) (X ^ j) = 0
    rw [jacobiOrthogonalPolynomial_monomial_orthogonal ha hb ht n j (mem_range.mp hj), mul_zero]
  rw [hz, zero_add, ← Polynomial.smul_eq_C_mul, inner_smul_right]
  change Q.coeff n * inverseJacobiPairing a b t
    (jacobiOrthogonalPolynomial ha hb ht n) (X ^ n) = _
  rw [jacobiOrthogonalPolynomial_leading_moment]

theorem inverseJacobiPairing_eq_two_topCoeffs {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) (Q : ℝ[X])
    (hQ : Q.natDegree ≤ n + 1) :
    inverseJacobiPairing a b t (jacobiOrthogonalPolynomial ha hb ht n) Q =
      Q.coeff n * jacobiOrthogonalNorm ha hb ht n + Q.coeff (n + 1) *
        inverseJacobiPairing a b t (jacobiOrthogonalPolynomial ha hb ht n) (X ^ (n + 1)) := by
  let : InnerProductSpace.Core ℝ ℝ[X] := jacobiPolynomialCore ha hb ht
  let : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  change inner ℝ (jacobiOrthogonalPolynomial ha hb ht n) Q = _
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hQ)]
  rw [inner_sum, sum_range_succ, sum_range_succ]
  have hz : (∑ j ∈ range n, inner ℝ (jacobiOrthogonalPolynomial ha hb ht n)
      (C (Q.coeff j) * X ^ j)) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [← Polynomial.smul_eq_C_mul, inner_smul_right]
    change Q.coeff j * inverseJacobiPairing a b t
      (jacobiOrthogonalPolynomial ha hb ht n) (X ^ j) = 0
    rw [jacobiOrthogonalPolynomial_monomial_orthogonal ha hb ht n j (mem_range.mp hj), mul_zero]
  rw [hz, zero_add, ← Polynomial.smul_eq_C_mul, inner_smul_right,
    ← Polynomial.smul_eq_C_mul, inner_smul_right]
  change Q.coeff n * inverseJacobiPairing a b t
    (jacobiOrthogonalPolynomial ha hb ht n) (X ^ n) + _ = _
  rw [jacobiOrthogonalPolynomial_leading_moment]
  rfl

theorem jacobiOrthogonalPolynomial_next_monomial_moment {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    inverseJacobiPairing a b t (jacobiOrthogonalPolynomial ha hb ht n) (X ^ (n + 1)) =
      -jacobiSubleadingCoeff ha hb ht (n + 1) * jacobiOrthogonalNorm ha hb ht n := by
  obtain ⟨hp, hdeg⟩ := jacobiOrthogonalPolynomial_monic_natDegree ha hb ht (n + 1)
  have h := inverseJacobiPairing_eq_two_topCoeffs ha hb ht n
    (jacobiOrthogonalPolynomial ha hb ht (n + 1)) hdeg.le
  rw [jacobiOrthogonalPolynomial_orthogonal ha hb ht (Nat.ne_of_lt (Nat.lt_succ_self n)),
    show (jacobiOrthogonalPolynomial ha hb ht (n + 1)).coeff (n + 1) = 1 by
      simpa only [hdeg] using hp.coeff_natDegree, one_mul] at h
  rw [jacobiSubleadingCoeff_succ]
  linear_combination -h

/-- The pairing depends on just the two highest possible coefficients. -/
theorem inverseJacobiPairing_eq_two_coeff {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) (Q : ℝ[X])
    (hQ : Q.natDegree ≤ n + 1) :
    inverseJacobiPairing a b t (jacobiOrthogonalPolynomial ha hb ht n) Q =
      (Q.coeff n - Q.coeff (n + 1) * jacobiSubleadingCoeff ha hb ht (n + 1)) *
        jacobiOrthogonalNorm ha hb ht n := by
  rw [inverseJacobiPairing_eq_two_topCoeffs ha hb ht n Q hQ,
    jacobiOrthogonalPolynomial_next_monomial_moment]
  ring

/-- The multiplication-by-coordinate recurrence coefficient. -/
theorem jacobiOrthogonalPolynomial_coordinate_pairing {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    inverseJacobiPairing a b t (jacobiOrthogonalPolynomial ha hb ht n)
      (X * jacobiOrthogonalPolynomial ha hb ht n) =
      (jacobiSubleadingCoeff ha hb ht n - jacobiSubleadingCoeff ha hb ht (n + 1)) *
        jacobiOrthogonalNorm ha hb ht n := by
  obtain ⟨hp, hdeg⟩ := jacobiOrthogonalPolynomial_monic_natDegree ha hb ht n
  have hQ : (X * jacobiOrthogonalPolynomial ha hb ht n).natDegree ≤ n + 1 := by
    calc
      _ ≤ (X : ℝ[X]).natDegree + (jacobiOrthogonalPolynomial ha hb ht n).natDegree := natDegree_mul_le
      _ = n + 1 := by rw [natDegree_X, hdeg]; omega
  rw [inverseJacobiPairing_eq_two_coeff ha hb ht n _ hQ, coeff_X_mul]
  have htop : (jacobiOrthogonalPolynomial ha hb ht n).coeff n = 1 := by
    simpa only [hdeg] using hp.coeff_natDegree
  rw [htop, one_mul]
  congr 2
  cases n with
  | zero => simp
  | succ n => simp only [coeff_X_mul, jacobiSubleadingCoeff_succ]

/-- The polynomial-derivative pairing entering the scalar Ward identity. -/
theorem jacobiOrthogonalPolynomial_flux_derivative_pairing {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (j : ℕ) :
    inverseJacobiPairing a b t (jacobiOrthogonalPolynomial ha hb ht j)
      ((X - X ^ 2) * (jacobiOrthogonalPolynomial ha hb ht j).derivative) =
      ((j : ℝ) - (j - 1 : ℝ) * jacobiSubleadingCoeff ha hb ht j +
        j * jacobiSubleadingCoeff ha hb ht (j + 1)) * jacobiOrthogonalNorm ha hb ht j := by
  obtain ⟨hp, hdeg⟩ := jacobiOrthogonalPolynomial_monic_natDegree ha hb ht j
  cases j with
  | zero =>
    have hd := derivative_of_natDegree_zero hdeg
    simp [hd, inverseJacobiPairing]
  | succ n =>
    have htop : (jacobiOrthogonalPolynomial ha hb ht (n + 1)).coeff (n + 1) = 1 := by
      simpa only [hdeg] using hp.coeff_natDegree
    have hhigh : (jacobiOrthogonalPolynomial ha hb ht (n + 1)).coeff (n + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hQ : ((X - X ^ 2) * (jacobiOrthogonalPolynomial ha hb ht (n + 1)).derivative).natDegree ≤
        (n + 1) + 1 := by
      have hd := natDegree_derivative_le (jacobiOrthogonalPolynomial ha hb ht (n + 1))
      rw [hdeg] at hd
      have hbase : (X - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans (by simp)
      exact natDegree_mul_le.trans (by omega)
    rw [inverseJacobiPairing_eq_two_coeff ha hb ht (n + 1) _ hQ]
    simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_X_pow_mul, coeff_derivative, hhigh, htop,
      zero_mul, one_mul, zero_sub, jacobiSubleadingCoeff_succ]
    have hc : (X ^ 2 * (jacobiOrthogonalPolynomial ha hb ht (n + 1)).derivative).coeff (n + 1) =
        (n : ℝ) * (jacobiOrthogonalPolynomial ha hb ht (n + 1)).coeff n := by
      cases n with
      | zero => simp [coeff_X_pow_mul']
      | succ m =>
        rw [show m + 1 + 1 = m + 2 by omega, coeff_X_pow_mul, coeff_derivative]
        push_cast
        ring
    rw [hc]
    push_cast
    ring

theorem integrableOn_inverseJacobiWeight_mul_polynomial (a : ℝ) {b t : ℝ}
    (hb : -1 < b) (ht : 0 < t) (P : ℝ[X]) :
    IntegrableOn (fun v => P.eval v * inverseJacobiWeight a b t v) (Set.Ioo (0 : ℝ) 1) := by
  have h := (integrableOn_jacobiMomentDensity_of_pos a hb ht P).re
  simpa only [jacobiMomentDensity, pow_zero, mul_one, RCLike.re_eq_complex_re,
    Complex.ofReal_re] using h

private theorem jacobiReciprocalFlux_eq (a b t : ℝ) {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    SymplecticOrthogonal.jacobiReciprocalWeight (a + 1) (b + 1) t v =
      v * (1 - v) * inverseJacobiWeight a b t v := by
  simp only [SymplecticOrthogonal.jacobiReciprocalWeight, inverseJacobiWeight,
    SymplecticOrthogonal.jacobiWeight, Real.rpow_eq_pow]
  rw [Real.rpow_add hv.1, Real.rpow_add (sub_pos.mpr hv.2), Real.rpow_one, Real.rpow_one]
  ring

private theorem jacobiReciprocalFlux_deriv_eq (a b t : ℝ) {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    (a + 1) * (SymplecticOrthogonal.jacobiReciprocalWeight (a + 1 - 1) b t v -
      SymplecticOrthogonal.jacobiReciprocalWeight (a + 1) b t v) -
      (b + 1) * SymplecticOrthogonal.jacobiReciprocalWeight (a + 1) b t v +
      t * (SymplecticOrthogonal.jacobiReciprocalWeight (a + 1 - 2) b t v -
        SymplecticOrthogonal.jacobiReciprocalWeight (a + 1 - 1) b t v) =
      (a + 1 - t - (a + b + 2) * v) * inverseJacobiWeight a b t v +
        t * inverseJacobiWeight a b t v / v := by
  simp only [SymplecticOrthogonal.jacobiReciprocalWeight, inverseJacobiWeight,
    SymplecticOrthogonal.jacobiWeight, Real.rpow_eq_pow]
  rw [add_sub_cancel_right, show a + 1 - 2 = a - 1 by ring,
    Real.rpow_add hv.1, Real.rpow_sub hv.1, Real.rpow_one]
  ring

/-- Scalar polynomial integration by parts with the flux `v(1-v)w`.
Both endpoints vanish for every real `a`, `b > -1`, and positive time. -/
theorem integral_inverseJacobi_polynomial_flux (a : ℝ) {b t : ℝ}
    (hb : -1 < b) (ht : 0 < t) (P : ℝ[X]) :
    (∫ v in Set.Ioo (0 : ℝ) 1,
      (v * (1 - v) * P.derivative.eval v +
        (a + 1 - t - (a + b + 2) * v) * P.eval v) * inverseJacobiWeight a b t v) +
      t * (∫ v in Set.Ioo (0 : ℝ) 1, P.eval v * inverseJacobiWeight a b t v / v) = 0 := by
  let R : ℝ[X] := (X - X ^ 2) * P.derivative +
    (C (a + 1 - t) - C (a + b + 2) * X) * P
  let d (v : ℝ) := R.eval v * inverseJacobiWeight a b t v +
    t * (P.eval v * inverseJacobiWeight a b t v / v)
  have hR := integrableOn_inverseJacobiWeight_mul_polynomial a hb ht R
  have hI := integrableOn_inverseJacobiWeight_div_mul_polynomial a hb ht P
  have hd : IntegrableOn d (Set.Ioo 0 1) := hR.add (hI.const_mul t)
  have hDeriv (v : ℝ) (hv : v ∈ Set.Ioo 0 1) :
      HasDerivAt (fun v => P.eval v *
        SymplecticOrthogonal.jacobiReciprocalWeight (a + 1) (b + 1) t v) (d v) v := by
    have h := (P.hasDerivAt v).mul (SymplecticOrthogonal.hasDerivAt_jacobiReciprocalFlux
      (c := a + 1) (b := b) (t := t) hv)
    rw [jacobiReciprocalFlux_eq a b t hv, jacobiReciprocalFlux_deriv_eq a b t hv] at h
    convert h using 1
    dsimp [d, R]
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_pow, eval_C]
    ring
  have hZero : Tendsto (fun v => P.eval v *
      SymplecticOrthogonal.jacobiReciprocalWeight (a + 1) (b + 1) t v)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (P.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (SymplecticOrthogonal.tendsto_jacobiReciprocalFlux_zero (a + 1) b t ht)
  have hOne : Tendsto (fun v => P.eval v *
      SymplecticOrthogonal.jacobiReciprocalWeight (a + 1) (b + 1) t v)
      (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero] using (P.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (SymplecticOrthogonal.tendsto_jacobiReciprocalFlux_one (a + 1) (t := t) hb)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hDeriv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hd) hZero hOne
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_self] at h
  change (∫ v in Set.Ioo (0 : ℝ) 1, d v) = 0 at h
  dsimp only [d] at h
  rw [integral_add hR (hI.const_mul t), integral_const_mul] at h
  convert h using 1
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v _
  dsimp [R]
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_pow, eval_C]
  ring

/-- The unnormalized scalar Ward identity for the degree-`j` polynomial. -/
theorem jacobiOrthogonalPolynomial_ward_mul_norm {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (j : ℕ) :
    0 = (a + 1 - t + 2 * j) * jacobiOrthogonalNorm ha hb ht.le j +
      t * (∫ v in Set.Ioo (0 : ℝ) 1,
        (jacobiOrthogonalPolynomial ha hb ht.le j).eval v *
          (jacobiOrthogonalPolynomial ha hb ht.le j).eval v * inverseJacobiWeight a b t v / v) -
      (a + b + 2 * j) * jacobiSubleadingCoeff ha hb ht.le j * jacobiOrthogonalNorm ha hb ht.le j +
      (a + b + 2 * j + 2) * jacobiSubleadingCoeff ha hb ht.le (j + 1) *
        jacobiOrthogonalNorm ha hb ht.le j := by
  let P := jacobiOrthogonalPolynomial ha hb ht.le j
  let Q := (X - X ^ 2) * P.derivative
  have hK := integrableOn_inverseJacobiPairing ha hb ht.le P Q
  have hH := integrableOn_inverseJacobiPairing ha hb ht.le P P
  have hM := integrableOn_inverseJacobiPairing ha hb ht.le P (X * P)
  have h := integral_inverseJacobi_polynomial_flux a hb ht (P * P)
  have he : (∫ v in Set.Ioo (0 : ℝ) 1,
      (v * (1 - v) * (P * P).derivative.eval v +
        (a + 1 - t - (a + b + 2) * v) * (P * P).eval v) * inverseJacobiWeight a b t v) =
      2 * inverseJacobiPairing a b t P Q + (a + 1 - t) * inverseJacobiPairing a b t P P -
        (a + b + 2) * inverseJacobiPairing a b t P (X * P) := by
    calc
      _ = ∫ v in Set.Ioo (0 : ℝ) 1,
          (2 * (P.eval v * Q.eval v * inverseJacobiWeight a b t v) +
            (a + 1 - t) * (P.eval v * P.eval v * inverseJacobiWeight a b t v)) -
            (a + b + 2) * (P.eval v * (X * P).eval v * inverseJacobiWeight a b t v) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro v _
        dsimp [Q]
        simp only [derivative_mul, eval_add, eval_sub, eval_mul, eval_X, eval_pow]
        ring
      _ = _ := by
        have hs := integral_sub ((hK.const_mul 2).add (hH.const_mul (a + 1 - t)))
          (hM.const_mul (a + b + 2))
        have hp := integral_add (hK.const_mul 2) (hH.const_mul (a + 1 - t))
        simp only [Pi.add_apply] at hs hp
        rw [hp] at hs
        simpa only [integral_const_mul, inverseJacobiPairing] using hs
  rw [he] at h
  simp only [eval_mul] at h
  have hK' := jacobiOrthogonalPolynomial_flux_derivative_pairing ha hb ht.le j
  have hM' := jacobiOrthogonalPolynomial_coordinate_pairing ha hb ht.le j
  change inverseJacobiPairing a b t P Q = _ at hK'
  change inverseJacobiPairing a b t P (X * P) = _ at hM'
  rw [hK', hM'] at h
  change 2 * _ + (a + 1 - t) * jacobiOrthogonalNorm ha hb ht.le j - _ + _ = 0 at h
  dsimp only [P] at h
  linear_combination -h

/-- The normalized one-polynomial Ward identity, in the full Jacobi range. -/
theorem jacobiOrthogonalPolynomial_ward {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (j : ℕ) :
    0 = a + 1 - t + 2 * j + t *
      ((∫ v in Set.Ioo (0 : ℝ) 1,
        (jacobiOrthogonalPolynomial ha hb ht.le j).eval v *
          (jacobiOrthogonalPolynomial ha hb ht.le j).eval v * inverseJacobiWeight a b t v / v) /
        jacobiOrthogonalNorm ha hb ht.le j) -
      (a + b + 2 * j) * jacobiSubleadingCoeff ha hb ht.le j +
      (a + b + 2 * j + 2) * jacobiSubleadingCoeff ha hb ht.le (j + 1) := by
  have hn := (jacobiOrthogonalNorm_pos ha hb ht.le j).ne'
  have h := jacobiOrthogonalPolynomial_ward_mul_norm ha hb ht j
  apply (mul_right_inj' hn).mp
  convert h using 1 <;> field_simp; ring

/-- The finite telescope of the individual orthogonal-polynomial Ward identities. -/
theorem jacobiWard_sum_of_local (a b t : ℝ) (c J : ℕ → ℝ)
    (hc : c 0 = 0)
    (hWard : ∀ j : ℕ, 0 = a + 1 - t + 2 * j + t * J j -
      (a + b + 2 * j) * c j + (a + b + 2 * j + 2) * c (j + 1)) (N : ℕ) :
    -t * ∑ j ∈ range N, J j = (N : ℝ) * (N + a - t) +
      (a + b + 2 * N) * c N := by
  induction N with
  | zero => simp [hc]
  | succ N ih =>
    rw [sum_range_succ]
    have h := hWard N
    push_cast
    linear_combination ih + h

/-- The finite-rank Ward telescope in the exact sum used by the Hankel derivative. -/
theorem jacobiOrthogonalPolynomial_ward_sum {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (N : ℕ) :
    -t * ∑ j : Fin N,
      (∫ v in Set.Ioo (0 : ℝ) 1,
        (jacobiOrthogonalPolynomial ha hb ht.le j.val).eval v *
          (jacobiOrthogonalPolynomial ha hb ht.le j.val).eval v * inverseJacobiWeight a b t v / v) /
        jacobiOrthogonalNorm ha hb ht.le j.val =
      (N : ℝ) * (N + a - t) + (a + b + 2 * N) * jacobiSubleadingCoeff ha hb ht.le N := by
  have h := jacobiWard_sum_of_local a b t (jacobiSubleadingCoeff ha hb ht.le)
    (fun j => (∫ v in Set.Ioo (0 : ℝ) 1,
      (jacobiOrthogonalPolynomial ha hb ht.le j).eval v *
        (jacobiOrthogonalPolynomial ha hb ht.le j).eval v * inverseJacobiWeight a b t v / v) /
          jacobiOrthogonalNorm ha hb ht.le j)
    (jacobiSubleadingCoeff_zero ha hb ht.le) (jacobiOrthogonalPolynomial_ward ha hb ht) N
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    (∫ v in Set.Ioo (0 : ℝ) 1,
      (jacobiOrthogonalPolynomial ha hb ht.le j).eval v *
        (jacobiOrthogonalPolynomial ha hb ht.le j).eval v * inverseJacobiWeight a b t v / v) /
          jacobiOrthogonalNorm ha hb ht.le j) N]
  exact h

end
end PainleveOrthogonalSymplectic
