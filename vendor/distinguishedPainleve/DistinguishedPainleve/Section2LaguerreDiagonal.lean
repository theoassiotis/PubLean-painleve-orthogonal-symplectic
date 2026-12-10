import DistinguishedPainleve.Section2LaguerreNormEvolution

open Finset MeasureTheory Polynomial Set
open scoped Topology

namespace DistinguishedPainleve

noncomputable section

private theorem degree_X_mul_derivative_sub_smul {P : ℝ[X]} {n : ℕ}
    (hm : P.Monic) (hn : P.natDegree = n) :
    (X * P.derivative - (n : ℝ) • P).degree < (n : WithBot ℕ) := by
  cases n with
  | zero =>
    have hP := Polynomial.eq_one_of_monic_natDegree_zero hm hn
    simp [hP]
  | succ n =>
    have hd0 : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (hn ▸ Nat.succ_ne_zero n)
    have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdeg : (X * P.derivative).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hd0,
        Polynomial.natDegree_derivative, hn, Nat.succ_sub_one]
      norm_cast
      omega
    have hScale : (((n + 1 : ℕ) : ℝ) • P).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul hn0,
        Polynomial.degree_eq_natDegree hm.ne_zero, hn]
    have hLead : (X * P.derivative).leadingCoeff = (((n + 1 : ℕ) : ℝ) • P).leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, Polynomial.leadingCoeff_derivative,
        hm, hn, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hm, one_mul, one_mul, mul_one]
    have hdX0 : X * P.derivative ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hd0
    exact hdeg ▸ Polynomial.degree_sub_lt_left (hdeg.trans hScale.symm) hdX0 hLead

/-- Chen–McKay (230), the diagonal recurrence coefficient from integration
by parts with the factor (xP_n(x)^2). -/
theorem deformedLaguerreRecurrenceAlpha_eq {α tilt t : ℝ} (hα : 0 < α) (ht : 0 < t) (n : ℕ) :
    let hα0 : -1 < α := (show (-1 : ℝ) < 0 by norm_num).trans hα
    deformedLaguerreRecurrenceAlpha (tilt := tilt) hα0 ht n =
      2 * (n : ℝ) + 1 + α + tilt - t * deformedLaguerreR (tilt := tilt) hα0 ht n := by
  let hα0 : -1 < α := (show (-1 : ℝ) < 0 by norm_num).trans hα
  let P := deformedLaguerrePolynomial (tilt := tilt) hα0 ht n
  let h := deformedLaguerreNorm (tilt := tilt) hα0 ht n
  let Ctilt := deformedLaguerrePairing α (tilt - 1) t P P
  let pair := deformedLaguerrePairing α tilt t
  have hNorm : h = pair P P := rfl
  have hNorm0 : h ≠ 0 := (deformedLaguerreNorm_pos hα0 ht n).ne'
  obtain ⟨hm, hn⟩ := deformedLaguerrePolynomial_monic_natDegree (tilt := tilt) hα0 ht n
  have hOrth : pair P (X * P.derivative - (n : ℝ) • P) = 0 :=
    deformedLaguerrePolynomial_orthogonal_of_degree_lt hα0 ht n _
      (degree_X_mul_derivative_sub_smul hm hn)
  have hSelf := integrableOn_deformedLaguerrePairing (tilt := tilt) hα0 ht P P
  have hDer := integrableOn_deformedLaguerrePairing (tilt := tilt) hα0 ht P (X * P.derivative)
  have hDerSub : pair P (X * P.derivative - (n : ℝ) • P) =
      pair P (X * P.derivative) - (n : ℝ) * h := by
    change deformedLaguerrePairing α tilt t P (X * P.derivative - (n : ℝ) • P) = _
    rw [hNorm]
    simp only [pair, deformedLaguerrePairing]
    calc
      _ = ∫ x in Ioi (0 : ℝ), P.eval x * (X * P.derivative).eval x *
          deformedLaguerreWeight α tilt t x - (n : ℝ) *
            (P.eval x * P.eval x * deformedLaguerreWeight α tilt t x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        simp only [Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul]
        ring
      _ = _ := by
        have hi := integral_sub hDer (hSelf.const_mul (n : ℝ))
        simpa only [Pi.sub_apply, integral_const_mul] using hi
  have hDerivative : pair P (X * P.derivative) = (n : ℝ) * h := by
    rw [hDerSub] at hOrth
    exact sub_eq_zero.mp hOrth
  have hLeft : pair (X * P).derivative P = h + (n : ℝ) * h := by
    rw [← hDerivative, hNorm]
    simp only [pair, deformedLaguerrePairing]
    calc
      _ = ∫ x in Ioi (0 : ℝ), P.eval x * P.eval x * deformedLaguerreWeight α tilt t x +
          P.eval x * (X * P.derivative).eval x * deformedLaguerreWeight α tilt t x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        simp only [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.eval_add]
        ring
      _ = _ := by
        have he := integral_add hSelf hDer
        exact he
  have hRight : pair (X * P) P.derivative = (n : ℝ) * h := by
    rw [← hDerivative]
    simp only [pair, deformedLaguerrePairing]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have hBase : deformedLaguerrePairing (α - 1) tilt t (X * P) P = h := by
    rw [hNorm]
    simp only [pair, deformedLaguerrePairing]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 := (show 0 < x from hx).ne'
    simp only [Polynomial.eval_mul, Polynomial.eval_X, deformedLaguerreWeight,
      Real.rpow_sub_one hx0]
    field_simp
  have hTilt : deformedLaguerrePairing α (tilt - 1) t (X * P) P = h - t * Ctilt := by
    rw [hNorm]
    simp only [pair, Ctilt, deformedLaguerrePairing, ← integral_const_mul]
    have hShift := integrableOn_deformedLaguerrePairing (tilt := tilt - 1) hα0 ht P P
    have hSplit := (integral_sub hSelf (hShift.const_mul t)).symm
    refine Eq.trans ?_ hSplit.symm
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hxt := (add_pos hx ht).ne'
    simp only [Polynomial.eval_mul, Polynomial.eval_X, deformedLaguerreWeight,
      Real.rpow_sub_one hxt]
    field_simp
    ring
  have hIBP := deformedLaguerrePairing_spatial_deriv (tilt := tilt) hα ht (X * P) P
  change pair (X * P).derivative P + pair (X * P) P.derivative =
    pair (X * P) P - α * deformedLaguerrePairing (α - 1) tilt t (X * P) P -
      tilt * deformedLaguerrePairing α (tilt - 1) t (X * P) P at hIBP
  rw [hLeft, hRight, hBase, hTilt] at hIBP
  change pair (X * P) P / h = 2 * (n : ℝ) + 1 + α + tilt - t * (tilt * Ctilt / h)
  apply mul_right_cancel₀ hNorm0
  rw [div_mul_cancel₀ _ hNorm0, sub_mul, mul_assoc t, div_mul_cancel₀ _ hNorm0]
  linear_combination -hIBP

end

end DistinguishedPainleve
