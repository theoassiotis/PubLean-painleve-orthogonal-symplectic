import JointMoments.FredholmFeatureCovariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Coordinates for the finite-dimensional part of the Fredholm
factorization. The same inverse is taken in the ambient operator space
and in finite coordinates. -/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace Ring

namespace JointMoments
noncomputable section

section Submodule

variable {α : Type*} [MeasurableSpace α]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The covariance of features in a closed submodule agrees with its
ambient covariance on that submodule. -/
theorem featureCovariance_submodule (μ : Measure α) (V : Submodule ℝ H) [CompleteSpace V]
    (r : α → V) (m : α → ℝ) (hr : StronglyMeasurable r) (hm : Measurable m)
    (hi : Integrable (fun x => |m x| * ‖r x‖ ^ 2) μ) (v : V) :
    featureCovariance μ (fun x => (r x : H)) m (v : H) =
      (featureCovariance μ r m v : V) := by
  have hiU := integrable_featureRankOne r m hr hm hi
  have hrH : StronglyMeasurable (fun x => (r x : H)) :=
    V.subtypeL.continuous.comp_stronglyMeasurable hr
  have hiH := integrable_featureRankOne (fun x => (r x : H)) m hrH hm (by exact hi)
  rw [featureCovariance, ContinuousLinearMap.integral_apply hiH,
    featureCovariance, ContinuousLinearMap.integral_apply hiU]
  have hInt : Integrable (fun x => (m x • rankOne ℝ (r x) (r x)) v) μ :=
    (ContinuousLinearMap.apply ℝ V v).integrable_comp hiU
  change _ = V.subtypeL (∫ x, (m x • rankOne ℝ (r x) (r x)) v ∂μ)
  rw [← V.subtypeL.integral_comp_comm hInt]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [smul_apply, rankOne_apply]
    rfl

/-- Inverting the identity minus the covariance preserves the equality
between the submodule and ambient feature operators. -/
theorem featureCovariance_submodule_inverse (μ : Measure α) (V : Submodule ℝ H)
    [CompleteSpace V] (r : α → V) (m : α → ℝ) (hr : StronglyMeasurable r) (hm : Measurable m)
    (hi : Integrable (fun x => |m x| * ‖r x‖ ^ 2) μ)
    (hsmall : (∫ x, |m x| * ‖r x‖ ^ 2 ∂μ) < 1) (v : V) :
    (1 - featureCovariance μ (fun x => (r x : H)) m)⁻¹ʳ (v : H) =
      (((1 - featureCovariance μ r m)⁻¹ʳ v : V) : H) := by
  let D := 1 - featureCovariance μ (fun x => (r x : H)) m
  let U := 1 - featureCovariance μ r m
  have hD : IsUnit D :=
    isUnit_one_sub_of_norm_lt_one ((featureCovariance_norm_le (μ := μ) (fun x => (r x : H)) m).trans_lt hsmall)
  have hU : IsUnit U :=
    isUnit_one_sub_of_norm_lt_one ((featureCovariance_norm_le (μ := μ) r m).trans_lt hsmall)
  let w := U⁻¹ʳ v
  have hw : U w = v :=
    congrArg (fun T : V →L[ℝ] V => T v) (Ring.mul_inverse_cancel U hU)
  have hDw : D (w : H) = (U w : V) := by
    change (w : H) - featureCovariance μ (fun x => (r x : H)) m (w : H) =
      ((w - featureCovariance μ r m w : V) : H)
    rw [featureCovariance_submodule μ V r m hr hm hi w]
    rfl
  change D⁻¹ʳ (v : H) = (w : H)
  rw [← hw, ← hDw]
  exact congrArg (fun T : H →L[ℝ] H => T (w : H)) (Ring.inverse_mul_cancel D hD)

end Submodule

section Coordinates

variable {α : Type*} [MeasurableSpace α]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a continuous operator in finite orthonormal coordinates. -/
def featureOperatorMatrix (b : OrthonormalBasis ι ℝ H) :
    (H →L[ℝ] H) →+* Matrix ι ι ℝ :=
  (LinearMap.toMatrixAlgEquiv b.toBasis).toRingHom.comp ContinuousLinearMap.toLinearMapRingHom

theorem featureOperatorMatrix_apply (b : OrthonormalBasis ι ℝ H) (T : H →L[ℝ] H) (i j : ι) :
    featureOperatorMatrix b T i j = ⟪b i, T (b j)⟫_ℝ := by
  change (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap) i j = _
  rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply]
  exact b.repr_apply_apply _ _

theorem featureOperatorMatrix_ringInverse (b : OrthonormalBasis ι ℝ H)
    (T : H →L[ℝ] H) (hT : IsUnit T) :
    featureOperatorMatrix b T⁻¹ʳ = (featureOperatorMatrix b T)⁻¹ʳ := by
  have hM := hT.map (featureOperatorMatrix b)
  have he : featureOperatorMatrix b T⁻¹ʳ * featureOperatorMatrix b T = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel T hT, map_one]
  simpa only [one_mul] using (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ hM).mpr he

theorem featureOperatorMatrix_mulVec (b : OrthonormalBasis ι ℝ H) (T : H →L[ℝ] H) (x : H) (i : ι) :
    ∑ j, featureOperatorMatrix b T i j * ⟪b j, x⟫_ℝ = ⟪b i, T x⟫_ℝ := by
  have h := congrFun (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T.toLinearMap x) i
  simp only [Matrix.mulVec, dotProduct, b.coe_toBasis_repr_apply, b.repr_apply_apply] at h
  exact h

omit [DecidableEq ι] in
theorem inner_eq_sum_featureCoords (b : OrthonormalBasis ι ℝ H) (x y : H) :
    ⟪x, y⟫_ℝ = ∑ i, ⟪b i, x⟫_ℝ * ⟪b i, y⟫_ℝ := by
  rw [← b.sum_inner_mul_inner x y]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm x (b i)]

omit [DecidableEq ι] in
theorem integrable_featureCoord_sq (μ : Measure α) (b : OrthonormalBasis ι ℝ H)
    (r : α → H) (m : α → ℝ) (hr : StronglyMeasurable r) (hm : Measurable m)
    (hi : Integrable (fun x => |m x| * ‖r x‖ ^ 2) μ) (i : ι) :
    Integrable (fun x => |m x| * ⟪b i, r x⟫_ℝ ^ 2) μ := by
  have hm' : Measurable (fun x => |m x|) := continuous_abs.measurable.comp hm
  have hr' : Measurable (fun x => ⟪b i, r x⟫_ℝ) :=
    ((innerSL ℝ (b i)).continuous.comp_stronglyMeasurable hr).measurable
  refine hi.mono' ((hm'.mul (hr'.pow_const 2)).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs (⟪b i, r x⟫_ℝ)]
    have h := abs_real_inner_le_norm (b i) (r x)
    rw [b.orthonormal.norm_eq_one i, one_mul] at h
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) (abs_nonneg _)

theorem featureOperatorMatrix_covariance [CompleteSpace H] (μ : Measure α)
    (b : OrthonormalBasis ι ℝ H) (r : α → H) (m : α → ℝ)
    (hr : StronglyMeasurable r) (hm : Measurable m)
    (hi : Integrable (fun x => |m x| * ‖r x‖ ^ 2) μ) (i j : ι) :
    featureOperatorMatrix b (featureCovariance μ r m) i j =
      ∫ x, m x * (⟪b i, r x⟫_ℝ * ⟪b j, r x⟫_ℝ) ∂μ := by
  rw [featureOperatorMatrix_apply, real_inner_comm (featureCovariance μ r m (b j)) (b i),
    featureCovariance_inner r m (integrable_featureRankOne r m hr hm hi)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change m x * (⟪r x, b j⟫_ℝ * ⟪r x, b i⟫_ℝ) =
      m x * (⟪b i, r x⟫_ℝ * ⟪b j, r x⟫_ℝ)
    rw [real_inner_comm (b j) (r x), real_inner_comm (b i) (r x), mul_comm (⟪b j, r x⟫_ℝ)]

end Coordinates

end
end JointMoments
