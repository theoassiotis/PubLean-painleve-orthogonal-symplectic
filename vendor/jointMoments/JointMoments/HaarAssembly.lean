module

public import JointMoments.FiniteTransport
public import JointMoments.HaarCayley
public import JointMoments.MatrixObservable

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Assembly of Winn's labeled integral (10) in arXiv:2005.13961v2.
The matrix class test is measurable on the whole unitary group, and the
angular observable agrees with it on the full-measure Cayley chart. -/

open CauchyMoments Filter MeasureTheory
open scoped ENNReal

namespace JointMoments

@[expose] public noncomputable section

private theorem measurable_negativeTranslate (N : ℕ) :
    Measurable (negativeTranslate (N := N)) := by
  unfold negativeTranslate
  exact measurable_const.mul measurable_id

private theorem negativeTranslate_conjugate {N : ℕ} (V U : UnitaryMatrix N) :
    negativeTranslate (V * U * star V) = V * negativeTranslate U * star V := by
  apply Subtype.ext
  change (negativeTranslate (V * U * star V) : Matrix (Fin N) (Fin N) ℂ) =
    (V : Matrix (Fin N) (Fin N) ℂ) *
      (negativeTranslate U : Matrix (Fin N) (Fin N) ℂ) *
      (star V : Matrix (Fin N) (Fin N) ℂ)
  rw [negativeTranslate_eq_matrix_neg, negativeTranslate_eq_matrix_neg]
  change -((V : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) *
      (star V : Matrix (Fin N) (Fin N) ℂ)) = _
  simp only [Matrix.mul_neg, Matrix.neg_mul]

theorem ae_isUnit_one_sub (N : ℕ) :
    ∀ᵐ (U : UnitaryMatrix N) ∂unitaryHaar N, IsUnit (1 - (U : Matrix (Fin N) (Fin N) ℂ)) := by
  have hminus : Continuous (fun U : UnitaryMatrix N => 1 - (U : Matrix (Fin N) (Fin N) ℂ)) :=
    continuous_const.sub continuous_subtype_val
  have hs : MeasurableSet {U : UnitaryMatrix N | IsUnit (1 - (U : Matrix (Fin N) (Fin N) ℂ))} := by
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun hminus.matrix_det.measurable measurable_const).compl
  have hpre := (ae_haarProbability_cayleyChart N (unitaryHaar N)).mono fun U hU => by
    show IsUnit (1 - (negativeTranslate U : Matrix (Fin N) (Fin N) ℂ))
    rwa [negativeTranslate_eq_matrix_neg, sub_neg_eq_add]
  have hpost := (ae_map_iff (measurable_negativeTranslate N).aemeasurable hs).mpr hpre
  rwa [map_unitaryHaar_negativeTranslate] at hpost

private theorem matrixJointObservable_negativeTranslate_cayley {N : ℕ}
    (s h : ℝ) (H : HermitianMatrix N) :
    matrixJointObservable s h (negativeTranslate (hermitianCayley H)) =
      ‖Matrix.det (1 + (hermitianCayley H : Matrix (Fin N) (Fin N) ℂ))‖ ^ (2 * s) *
        (2 : ℝ) ^ (-2 * h) * |(H : Matrix (Fin N) (Fin N) ℂ).trace.re| ^ (2 * h) := by
  have hr : unitaryTraceResolvent (negativeTranslate (hermitianCayley H)) =
      (H : Matrix (Fin N) (Fin N) ℂ) := negativeTranslateResolvent_cayley H
  unfold matrixJointObservable
  rw [hr, negativeTranslate_eq_matrix_neg, sub_neg_eq_add]

theorem lintegral_matrixJointObservable_eq_labeled {N : ℕ} (s h : ℝ) :
    (∫⁻ U, ENNReal.ofReal (matrixJointObservable s h U) ∂unitaryHaar N) =
      ∫⁻ x : Row N, ENNReal.ofReal (
        ((2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * h) / (2 * Real.pi) ^ N /
          (N.factorial : ℝ)) * traceWeightedDensity s h x) := by
  let g := fun U : UnitaryMatrix N => ENNReal.ofReal (matrixJointObservable s h (negativeTranslate U))
  have hmeas : Measurable g := ((measurable_matrixJointObservable N s h).comp
    (measurable_negativeTranslate N)).ennreal_ofReal
  have hinv (V U : UnitaryMatrix N) : g (V * U * star V) = g U := by
    dsimp only [g]
    rw [negativeTranslate_conjugate, matrixJointObservable_conjugate]
  have hrot : (∫⁻ U, ENNReal.ofReal (matrixJointObservable s h U) ∂unitaryHaar N) =
      ∫⁻ U, g U ∂unitaryHaar N := by
    conv_lhs => rw [← map_unitaryHaar_negativeTranslate N]
    exact lintegral_map (measurable_matrixJointObservable N s h).ennreal_ofReal
      (measurable_negativeTranslate N)
  rw [hrot, lintegral_unitaryHaar_eq_cayleyWeyl g hmeas hinv]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  dsimp only [g]
  rw [← ENNReal.ofReal_mul (hermitianCauchyBaseDensity_pos N _).le,
    ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (cauchyWeylAngularConstant_pos N).le,
    matrixJointObservable_negativeTranslate_cayley]
  apply congrArg ENNReal.ofReal
  rw [← cayleyWeyl_traceWeight_diagonal s h x]
  ring

private theorem traceWeightedDensity_nonneg {N : ℕ} (s h : ℝ) (x : Row N) :
    0 ≤ traceWeightedDensity s h x :=
  mul_nonneg (huaPickrellWeight_nonneg s x) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Equation (10) and Haar integrability from the pointwise angular comparison
on the regular chart and the integrable real-eigenvalue weight. -/
theorem jointMoment_labeled_of_angular_comparison {N : ℕ} (s h : ℝ)
    (hraw : Integrable (traceWeightedDensity (N := N) s h))
    (hangular : ∀ U : UnitaryMatrix N,
      IsUnit (1 - (U : Matrix (Fin N) (Fin N) ℂ)) →
      jointIntegrand s h U = matrixJointObservable s h U) :
    Integrable (jointIntegrand s h) (unitaryHaar N) ∧
      jointMoment N s h =
        ((2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * h) / (2 * Real.pi) ^ N /
          (N.factorial : ℝ)) * (∫ x : Row N, traceWeightedDensity s h x) := by
  let a := (2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * h) / (2 * Real.pi) ^ N /
    (N.factorial : ℝ)
  have ha : 0 ≤ a := by positivity
  have hi := hraw.const_mul a
  have hn : ∀ᵐ U ∂unitaryHaar N, 0 ≤ matrixJointObservable s h U :=
    Eventually.of_forall (matrixJointObservable_nonneg (N := N) s h)
  have hna (x : Row N) : 0 ≤ a * traceWeightedDensity s h x :=
    mul_nonneg ha (traceWeightedDensity_nonneg s h x)
  have he := lintegral_matrixJointObservable_eq_labeled (N := N) s h
  change _ = ∫⁻ x : Row N, ENNReal.ofReal (a * traceWeightedDensity s h x) at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hna)] at he
  have hobs := (lintegral_ofReal_ne_top_iff_integrable
    (measurable_matrixJointObservable N s h).aestronglyMeasurable hn).mp
      (he.trans_ne ENNReal.ofReal_ne_top)
  have hae : jointIntegrand (N := N) s h =ᵐ[unitaryHaar N] matrixJointObservable s h :=
    (ae_isUnit_one_sub N).mono fun U hU => hangular U hU
  refine ⟨hobs.congr hae.symm, ?_⟩
  rw [jointMoment, integral_congr_ae hae]
  rw [← ofReal_integral_eq_lintegral_ofReal hobs hn] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (integral_nonneg (matrixJointObservable_nonneg s h)),
    ENNReal.toReal_ofReal (integral_nonneg hna), integral_const_mul] at hr
  exact hr

end

end JointMoments
