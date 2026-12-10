module

public import PainleveOrthogonalSymplectic.BesselMatching
public import PainleveOrthogonalSymplectic.RHOriginZero
import Mathlib.Tactic.FinCases

/-! The exact local matching of (33), (35), and (40). The analytic part of the
zero-time Cauchy factor can be subtracted directly. -/

open Filter Set
open scoped Topology Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

theorem rhUpper_add (f g : ℂ) : rhUpper (f + g) = rhUpper f * rhUpper g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhUpper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem rhDiagonal_mul_diagonal (p q r s : ℂ) :
    rhDiagonal p q * rhDiagonal r s = rhDiagonal (p * r) (q * s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two]

private theorem rhDiagonal_mul_upper (q g : ℂ) :
    rhDiagonal q q⁻¹ * rhUpper g = rhUpper (q ^ 2 * g) * rhDiagonal q q⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal, rhUpper, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hq : q = 0
  · simp [hq]
  field_simp

private theorem analyticAt_rhUpper_of_analyticAt {f : ℂ → ℂ} {ξ : ℂ}
    (hf : AnalyticAt ℂ f ξ) : AnalyticAt ℂ (fun z => rhUpper (f z)) ξ := by
  have he : (fun z => rhUpper (f z)) =
      fun z => (1 : RHMatrix) + f z • (Matrix.single 0 1 (1 : ℂ) : RHMatrix) := by
    funext z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhUpper]
  rw [he]
  exact analyticAt_const.add (hf.smul analyticAt_const)


 
def rhLocalTheta (A : ℂ → RHMatrix) (a x : ℝ) (ξ : ℂ) : RHMatrix :=
  A ξ * rhOriginFactor a x ξ

theorem analyticOnNhd_rhLocalTheta {A : ℂ → RHMatrix} {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (rhLocalTheta A a x) (rhDomain ∩ Metric.ball 0 1) := by
  intro ξ hξ
  exact (hA ξ hξ.2).mul (analyticOnNhd_rhOriginFactor ha hx ξ hξ.1)

theorem rhLocalTheta_trace_jump {A : ℂ → RHMatrix} {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) (j : Fin 3) {ξ : ℂ}
    (hξ : ξ ∈ rhRay j) (hε : ξ ∈ Metric.ball 0 1) :
    ∃ m p : RHMatrix, rhTrace (rhLocalTheta A a x) j ξ false m ∧
      rhTrace (rhLocalTheta A a x) j ξ true p ∧ p = m * rhJump a j :=
  rhOriginFactor_mul_left_trace_jump ha hx (hA ξ hε).continuousAt hξ

/-- Noninteger Bessel factor (33) matches the exact zero-time Cauchy factor
with an analytic determinant-one prefactor. -/
theorem exists_besselThetaNoninteger_eq_rhLocalTheta {a : ℝ} (ha : -1 < a)
    (hSin : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) ∧
      ∀ ξ ∈ Metric.ball 0 1 ∩ Complex.slitPlane,
        besselThetaNoninteger a ξ = rhLocalTheta A a 0 ξ := by
  obtain ⟨F, hF, hZero⟩ := exists_rhOriginCauchy_zero_noninteger ha hSin
  let A := fun ξ => besselThetaRegular a ξ * rhUpper (-F ξ)
  refine ⟨A, fun ξ hξ => (analyticAt_besselThetaRegular a ξ).mul
    (analyticAt_rhUpper_of_analyticAt ((hF ξ hξ).neg)), fun ξ _ => ?_, fun ξ hξ => ?_⟩
  · simp [A, det_rhUpper, det_besselThetaRegular _ _ hSin]
  · have hne := Complex.slitPlane_ne_zero hξ.2
    let q := ξ ^ ((a : ℂ) / 2)
    have hq : q ^ 2 = ξ ^ (a : ℂ) := by
      rw [show (a : ℂ) = (a : ℂ) / 2 + (a : ℂ) / 2 by ring, Complex.cpow_add _ _ hne,
        pow_two]
    have hqInv : ξ ^ (-(a : ℂ) / 2) = q⁻¹ := by
      rw [show -(a : ℂ) / 2 = -((a : ℂ) / 2) by ring, Complex.cpow_neg]
    have hShear : -F ξ + rhOriginCauchy a 0 ξ = q ^ 2 * (-besselMatchingCoeff (a : ℂ)) := by
      rw [hZero ξ hξ, hq]
      unfold besselMatchingCoeff besselMatchingSine
      ring
    have hOne : rhDiagonal (1 : ℂ) 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
    rw [besselThetaNoninteger_eq_regular_mul a hne hSin, hqInv]
    change besselThetaRegular a ξ * rhDiagonal q q⁻¹ * rhUpper (-besselMatchingCoeff (a : ℂ)) *
      rhSectorFactor a ξ = _
    calc
      _ = besselThetaRegular a ξ * (rhDiagonal q q⁻¹ * rhUpper (-besselMatchingCoeff (a : ℂ))) *
          rhSectorFactor a ξ := by simp only [mul_assoc]
      _ = besselThetaRegular a ξ * (rhUpper (-F ξ) * rhUpper (rhOriginCauchy a 0 ξ)) *
          rhDiagonal q q⁻¹ * rhSectorFactor a ξ := by
        rw [rhDiagonal_mul_upper, ← hShear, rhUpper_add]
        simp only [mul_assoc]
      _ = rhLocalTheta A a 0 ξ := by
        rw [rhLocalTheta, rhOriginFactor, hqInv]
        norm_num [A, hOne, mul_assoc]
        rfl

/-- The exact matching jump (40) between the local factor and its zero-time
version. The spectral powers and sector multipliers cancel. -/
theorem rhLocalTheta_jump_eq {A : ℂ → RHMatrix} (a x : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    rhQuotient (rhLocalTheta A a x ξ) (rhLocalTheta A a 0 ξ) =
      rhQuotient
        (A ξ * rhUpper (rhOriginCauchy a x ξ) *
          rhDiagonal (Complex.exp ((x : ℂ) / ξ)) (Complex.exp (-(x : ℂ) / ξ)))
        (A ξ * rhUpper (rhOriginCauchy a 0 ξ)) := by
  let D := rhDiagonal (ξ ^ ((a : ℂ) / 2)) (ξ ^ (-(a : ℂ) / 2))
  let S := rhSectorFactor a ξ
  have hD : D.det = 1 := by
    have hp : ξ ^ ((a : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
    simp only [D, det_rhDiagonal, show -(a : ℂ) / 2 = -((a : ℂ) / 2) by ring, Complex.cpow_neg]
    exact mul_inv_cancel₀ hp
  have hJ : (D * S).det = 1 := by rw [Matrix.det_mul, hD, det_rhSectorFactor, mul_one]
  have hOne : rhDiagonal (1 : ℂ) 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  let V := A ξ * rhUpper (rhOriginCauchy a x ξ) *
    rhDiagonal (Complex.exp ((x : ℂ) / ξ)) (Complex.exp (-(x : ℂ) / ξ))
  let W := A ξ * rhUpper (rhOriginCauchy a 0 ξ)
  calc
    _ = rhQuotient (V * (D * S)) (W * (D * S)) := by
      simp [rhLocalTheta, rhOriginFactor, V, W, D, S, mul_assoc, hOne]
    _ = _ := rhQuotient_mul_right V W (D * S) hJ

end
end PainleveOrthogonalSymplectic
