import PainleveOrthogonalSymplectic.JacobiFIKMatrix
import PainleveOrthogonalSymplectic.JacobiDegeneration
import PainleveOrthogonalSymplectic.SigmaReconstruction
import SymplecticOrthogonal.JacobiHankelExpansion
import PainleveOrthogonalSymplectic.JacobiFIKEndpoints
import Batteries.Tactic.OpenPrivate

/-! The probabilistic side of the finite Jacobi differential identity.
The partition function and its logarithmic derivatives are the actual
Jacobi integrals. The FIK endpoint product is reduced to its actual
orthogonal-polynomial integral. `JacobiFIKIdentity` joins these descriptions
in equation (161) using the Ward identity and differentiated orthogonality. -/

set_option autoImplicit false

open MeasureTheory Set SymplecticOrthogonal Polynomial Matrix
open scoped Topology

open private logLaplaceSigma laplaceRatio sigmaSlope hasDerivAt_logLaplaceSigma
  from PainleveOrthogonalSymplectic.JacobiDegeneration

open private jacobiPolynomialCore from PainleveOrthogonalSymplectic.JacobiOrthogonalRH

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The deformed partition ratio `Z_N(t)/Z_N(0)`. -/
def jacobiUnscaledPartition (N : ℕ) (a b : ℝ) : ℝ → ℝ :=
  laplace (jacobiLaw N a b) (finitePowerSum 1)

/-- Unnormalized inverse-sum moments under the positive-time tilt. -/
def jacobiTiltedPowerIntegral (N : ℕ) (a b : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ y, (finitePowerSum 1 y) ^ k * Real.exp (-t * finitePowerSum 1 y) ∂jacobiLaw N a b

private theorem ae_jacobi_inverseSum_nonneg (N : ℕ) (a b : ℝ) :
    ∀ᵐ y ∂jacobiLaw N a b, 0 ≤ finitePowerSum 1 y :=
  (ae_jacobiLaw_strictMono_pos N a b).mono fun y hy =>
    nonneg_finitePowerSum 1 y (fun j => (hy.2 j).le)

theorem analyticAt_jacobiUnscaledPartition (N : ℕ) {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    AnalyticAt ℝ (jacobiUnscaledPartition N a b) t ∧
      0 < jacobiUnscaledPartition N a b t := by
  let _ : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  exact analyticAt_positiveLaplace (measurable_finitePowerSum N 1)
    (ae_jacobi_inverseSum_nonneg N a b) ht

theorem iteratedDeriv_jacobiUnscaledPartition (N : ℕ) {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (k : ℕ) :
    iteratedDeriv k (jacobiUnscaledPartition N a b) t =
      (-1 : ℝ) ^ k * jacobiTiltedPowerIntegral N a b k t := by
  let _ : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  exact iteratedDeriv_laplace (measurable_finitePowerSum N 1)
    (ae_jacobi_inverseSum_nonneg N a b) k ht

/-- The concrete logarithmic derivative of the deformed Jacobi partition ratio. -/
theorem hasDerivAt_log_jacobiUnscaledPartition (N : ℕ) {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    HasDerivAt (fun u => Real.log (jacobiUnscaledPartition N a b u))
      (-(jacobiTiltedPowerIntegral N a b 1 t / jacobiUnscaledPartition N a b t)) t := by
  obtain ⟨hL, hpos⟩ := analyticAt_jacobiUnscaledPartition N ha hb ht
  have hD : deriv (jacobiUnscaledPartition N a b) t = -jacobiTiltedPowerIntegral N a b 1 t := by
    simpa only [iteratedDeriv_one, pow_one, neg_one_mul] using
      iteratedDeriv_jacobiUnscaledPartition N ha hb ht 1
  simpa only [hD, neg_div] using hL.differentiableAt.hasDerivAt.log hpos.ne'

/-- The concrete positive-time Hankel determinant is the partition ratio's numerator. -/
theorem jacobiUnscaledPartition_eq_hankelRatio (N : ℕ) (hN : 0 < N) {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) :
    jacobiUnscaledPartition N a b t =
      jacobiShiftedHankel N a b t (fun _ => 0) /
        jacobiShiftedHankel N a b 0 (fun _ => 0) := by
  let m : Fin 0 → ℕ := fun _ => 0
  have hWeight : (insertionWeight m : ℝ) - 1 < a := by
    simpa only [insertionWeight, Fin.sum_univ_zero, Nat.cast_zero, zero_sub] using ha
  have h := ((proposition4_1 N 0 a b m hN hb hWeight).2 t ht).2
  simpa only [Fin.prod_univ_zero, mul_one, jacobiMixedHankel_empty,
    jacobiUnscaledPartition, laplace] using h

/-- The actual finite Hankel partition function has logarithmic derivative
minus the first inverse sum under its normalized positive-time tilt. -/
theorem hasDerivAt_log_jacobiHankel (N : ℕ) (hN : 0 < N) {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    HasDerivAt (fun u => Real.log (jacobiShiftedHankel N a b u (fun _ => 0)))
      (-(jacobiTiltedPowerIntegral N a b 1 t / jacobiUnscaledPartition N a b t)) t := by
  have hZ : 0 < jacobiShiftedHankel N a b 0 (fun _ => 0) := by
    rw [jacobiShiftedHankel_zero_eq_jacobiNormalization N ha hb]
    exact jacobiNormalization_pos N ha hb
  have hEq : (fun u => Real.log (jacobiShiftedHankel N a b u (fun _ => 0))) =ᶠ[𝓝 t]
      fun u => Real.log (jacobiUnscaledPartition N a b u) +
        Real.log (jacobiShiftedHankel N a b 0 (fun _ => 0)) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have he := (eq_div_iff hZ.ne').mp (jacobiUnscaledPartition_eq_hankelRatio N hN ha hb hu.le)
    rw [← he, Real.log_mul (analyticAt_jacobiUnscaledPartition N ha hb hu).2.ne' hZ.ne']
  exact ((hasDerivAt_log_jacobiUnscaledPartition N ha hb ht).add_const _).congr_of_eventuallyEq hEq

/-- The left-hand side of (161), expressed without any unproved FIK input:
minus the tilted first mean plus time times the tilted variance. -/
theorem hasDerivAt_jacobiSigma_tilted_variance (N : ℕ) {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    HasDerivAt (jacobiSigma N a b)
      (-(jacobiTiltedPowerIntegral N a b 1 t / jacobiUnscaledPartition N a b t) +
        t * (jacobiTiltedPowerIntegral N a b 2 t / jacobiUnscaledPartition N a b t -
          (jacobiTiltedPowerIntegral N a b 1 t / jacobiUnscaledPartition N a b t) ^ 2)) t := by
  let L := jacobiUnscaledPartition N a b
  have hL (u : ℝ) (hu : 0 < u) : AnalyticAt ℝ L u ∧ 0 < L u :=
    analyticAt_jacobiUnscaledPartition N ha hb hu
  have h1 : iteratedDeriv 1 L t = -jacobiTiltedPowerIntegral N a b 1 t := by
    simpa only [pow_one, neg_one_mul] using iteratedDeriv_jacobiUnscaledPartition N ha hb ht 1
  have h2 : iteratedDeriv 2 L t = jacobiTiltedPowerIntegral N a b 2 t := by
    simpa using iteratedDeriv_jacobiUnscaledPartition N ha hb ht 2
  have h := hasDerivAt_logLaplaceSigma hL ht
  change HasDerivAt (jacobiSigma N a b) _ t at h
  simpa only [sigmaSlope, laplaceRatio, h1, h2, neg_div, neg_sq] using h

/-- Exact chain-rule normalization for the paper's `x = 2 N² t` scale. -/
theorem hasDerivAt_jacobiSigma_standardTime (N : ℕ) (hN : 0 < N) {a b x : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hx : 0 < x) :
    let c : ℝ := 2 * (N : ℝ) ^ 2
    let t : ℝ := x / c
    HasDerivAt (fun u => jacobiSigma N a b (u / c))
      ((-(jacobiTiltedPowerIntegral N a b 1 t / jacobiUnscaledPartition N a b t) +
        t * (jacobiTiltedPowerIntegral N a b 2 t / jacobiUnscaledPartition N a b t -
          (jacobiTiltedPowerIntegral N a b 1 t / jacobiUnscaledPartition N a b t) ^ 2)) / c) x := by
  dsimp only
  have hc : 0 < 2 * (N : ℝ) ^ 2 := by positivity
  have h := (hasDerivAt_jacobiSigma_tilted_variance N ha hb (div_pos hx hc)).comp x
    ((hasDerivAt_id x).div_const (2 * (N : ℝ) ^ 2))
  convert h using 1 <;> first | rfl | ring

/-- Fixed-time orthogonality extends from monomials to every lower-degree polynomial. -/
theorem jacobiOrthogonalPolynomial_lowerDegree_orthogonal {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (Q : ℝ[X]) (hQ : Q.natDegree < n) :
    inverseJacobiPairing a b t (jacobiOrthogonalPolynomial ha hb ht n) Q = 0 := by
  let : InnerProductSpace.Core ℝ ℝ[X] := jacobiPolynomialCore ha hb ht
  let : NormedAddCommGroup ℝ[X] := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ ℝ[X])
  change inner ℝ (jacobiOrthogonalPolynomial ha hb ht n) Q = 0
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [← Polynomial.smul_eq_C_mul, inner_smul_right]
  change Q.coeff j * inverseJacobiPairing a b t
    (jacobiOrthogonalPolynomial ha hb ht n) (X ^ j) = 0
  rw [jacobiOrthogonalPolynomial_monomial_orthogonal ha hb ht n j
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt hQ), mul_zero]

/-- Positive time makes the first reciprocal polynomial moment integrable
for every real hard-edge exponent; only `b > -1` is required at the other endpoint. -/
theorem integrableOn_inverseJacobiWeight_div_mul_polynomial (a : ℝ) {b t : ℝ}
    (hb : -1 < b) (ht : 0 < t) (P : ℝ[X]) :
    IntegrableOn (fun v => P.eval v * inverseJacobiWeight a b t v / v)
      (Ioo (0 : ℝ) 1) := by
  have h := (integrableOn_jacobiMomentDensity_of_pos (a - 1) hb ht P).re
  apply h.congr_fun _ measurableSet_Ioo
  intro v hv
  simp only [jacobiMomentDensity, pow_zero, mul_one, RCLike.re_eq_complex_re, Complex.ofReal_re]
  simp only [inverseJacobiWeight, jacobiWeight]
  have hp : Real.rpow v (a - 1) = Real.rpow v a / v := by
    simpa only [Real.rpow_eq_pow, Real.rpow_one] using Real.rpow_sub hv.1 a 1
  rw [hp]
  ring

/-- The divided-difference cancellation needed to differentiate a monic Jacobi
coefficient. Only the singular first integral's integrability is an explicit premise. -/
theorem jacobiOrthogonalPolynomial_inverse_product {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (Q : ℝ[X]) (hQ : Q.natDegree < n)
    (hI : IntegrableOn (fun v => (jacobiOrthogonalPolynomial ha hb ht n).eval v *
      inverseJacobiWeight a b t v / v) (Ioo (0 : ℝ) 1)) :
    (∫ v in Ioo (0 : ℝ) 1, (jacobiOrthogonalPolynomial ha hb ht n).eval v *
      Q.eval v * inverseJacobiWeight a b t v / v) =
      Q.eval 0 * (∫ v in Ioo (0 : ℝ) 1,
        (jacobiOrthogonalPolynomial ha hb ht n).eval v * inverseJacobiWeight a b t v / v) := by
  have hD := integrableOn_inverseJacobiPairing ha hb ht
    (jacobiOrthogonalPolynomial ha hb ht n) Q.divX
  have heq : (fun v => (jacobiOrthogonalPolynomial ha hb ht n).eval v *
      Q.eval v * inverseJacobiWeight a b t v / v) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (fun v => (jacobiOrthogonalPolynomial ha hb ht n).eval v * Q.divX.eval v *
        inverseJacobiWeight a b t v + Q.eval 0 *
          ((jacobiOrthogonalPolynomial ha hb ht n).eval v * inverseJacobiWeight a b t v / v)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
    have hq := congrArg (fun P : ℝ[X] => P.eval v) (Polynomial.X_mul_divX_add Q)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C] at hq
    have hq0 : Q.coeff 0 = Q.eval 0 := by simp [Polynomial.eval, Polynomial.eval₂_at_zero]
    rw [hq0] at hq
    rw [← hq]
    field_simp [hv.1.ne']
  rw [integral_congr_ae heq, integral_add hD (hI.const_mul _), integral_const_mul]
  have hz := jacobiOrthogonalPolynomial_lowerDegree_orthogonal ha hb ht n Q.divX
    (Polynomial.natDegree_divX_le.trans_lt hQ)
  change (∫ v in Ioo (0 : ℝ) 1, (jacobiOrthogonalPolynomial ha hb ht n).eval v *
    Q.divX.eval v * inverseJacobiWeight a b t v) = 0 at hz
  rw [hz, zero_add]

/-- The concrete adjacent-degree cancellation in the Ward/Heine route to (161). -/
theorem jacobiOrthogonalPolynomial_inverse_adjacent_product {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ) :
    (∫ v in Ioo (0 : ℝ) 1, (jacobiOrthogonalPolynomial ha hb ht.le (n + 1)).eval v *
      (jacobiOrthogonalPolynomial ha hb ht.le n).eval v * inverseJacobiWeight a b t v / v) =
      (jacobiOrthogonalPolynomial ha hb ht.le n).eval 0 *
        (∫ v in Ioo (0 : ℝ) 1, (jacobiOrthogonalPolynomial ha hb ht.le (n + 1)).eval v *
          inverseJacobiWeight a b t v / v) := by
  apply jacobiOrthogonalPolynomial_inverse_product ha hb ht.le (n + 1)
  · rw [(jacobiOrthogonalPolynomial_monic_natDegree ha hb ht.le n).2]
    exact Nat.lt_succ_self n
  · exact integrableOn_inverseJacobiWeight_div_mul_polynomial a hb ht _

/-- The actual FIK endpoint entry product, including its negative sign and
the degree-`n` squared norm. The matrix represents rank `N=n+1`. -/
theorem jacobiFIK_endpoint_entryProduct {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    jacobiFIKMatrix ha hb ht n 0 0 1 * jacobiFIKMatrix ha hb ht n 0 1 0 =
      -(((jacobiOrthogonalPolynomial ha hb ht n).eval (0 : ℝ) : ℝ) : ℂ) /
        (jacobiOrthogonalNorm ha hb ht n : ℂ) *
        (∫ v in Ioo (0 : ℝ) 1,
          ((jacobiOrthogonalPolynomial ha hb ht (n + 1)).eval v *
            inverseJacobiWeight a b t v : ℝ) / (v : ℂ)) := by
  have hnorm : (jacobiOrthogonalNorm ha hb ht n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (jacobiOrthogonalNorm_pos ha hb ht n).ne'
  have hc : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  change inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht (n + 1)) 0 *
      (jacobiFIKGamma ha hb ht n *
        (jacobiOrthogonalPolynomial ha hb ht n).eval₂ Complex.ofRealHom 0) = _
  rw [inverseJacobiCauchyTransform_eq_integral]
  simp only [sub_zero, jacobiFIKGamma, Polynomial.eval₂_at_zero, Polynomial.eval]
  change _ = -((jacobiOrthogonalPolynomial ha hb ht n).coeff 0 : ℂ) / _ * _
  simp only [Complex.ofRealHom_eq_coe]
  field_simp

/-- The FIK entry product is minus the singular adjacent-polynomial pairing
normalized by the previous squared norm. This is the exact sign in (161). -/
theorem jacobiFIK_endpoint_entryProduct_eq_inverse_pairing {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ) :
    jacobiFIKMatrix ha hb ht.le n 0 0 1 * jacobiFIKMatrix ha hb ht.le n 0 1 0 =
      -((∫ v in Ioo (0 : ℝ) 1,
        (jacobiOrthogonalPolynomial ha hb ht.le (n + 1)).eval v *
          (jacobiOrthogonalPolynomial ha hb ht.le n).eval v *
          inverseJacobiWeight a b t v / v : ℝ) : ℂ) /
        (jacobiOrthogonalNorm ha hb ht.le n : ℂ) := by
  rw [jacobiFIK_endpoint_entryProduct ha hb ht.le n]
  have hC : (∫ v in Ioo (0 : ℝ) 1,
      ((jacobiOrthogonalPolynomial ha hb ht.le (n + 1)).eval v *
        inverseJacobiWeight a b t v : ℝ) / (v : ℂ)) =
      ((∫ v in Ioo (0 : ℝ) 1,
        (jacobiOrthogonalPolynomial ha hb ht.le (n + 1)).eval v *
          inverseJacobiWeight a b t v / v : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_div]
    exact integral_complex_ofReal
  rw [hC, jacobiOrthogonalPolynomial_inverse_adjacent_product ha hb ht n]
  push_cast
  ring

end

end PainleveOrthogonalSymplectic
