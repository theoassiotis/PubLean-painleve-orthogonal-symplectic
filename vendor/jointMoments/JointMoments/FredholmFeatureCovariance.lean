import JointMoments.ExteriorL2Operator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The operators associated with rank-one row features, including the
exterior compression from Bufetov's formula. The integral here is in the
operator norm Banach space. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace JointMoments
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A signed integral of the rank-one operators built from the kernel rows. -/
def featureCovariance (μ : Measure α) (r : α → H) (m : α → ℝ) : H →L[ℝ] H :=
  ∫ x, m x • rankOne ℝ (r x) (r x) ∂μ

theorem continuous_rankOne_pair : Continuous (fun z : H × H => rankOne ℝ z.1 z.2) :=
  ((rankOne (E := H) (F := H) ℝ).continuous.comp continuous_fst).clm_apply continuous_snd

theorem integrable_featureRankOne (r : α → H) (m : α → ℝ)
    (hr : StronglyMeasurable r) (hm : Measurable m)
    (hi : Integrable (fun x => |m x| * ‖r x‖ ^ 2) μ) :
    Integrable (fun x => m x • rankOne ℝ (r x) (r x)) μ := by
  refine hi.mono' (hm.stronglyMeasurable.smul
    (continuous_rankOne_pair.comp_stronglyMeasurable (hr.prodMk hr))).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [norm_smul, norm_rankOne, Real.norm_eq_abs, pow_two]

omit [CompleteSpace H] in
theorem featureCovariance_norm_le (r : α → H) (m : α → ℝ) :
    ‖featureCovariance μ r m‖ ≤ ∫ x, |m x| * ‖r x‖ ^ 2 ∂μ := by
  unfold featureCovariance
  simpa only [norm_smul, norm_rankOne, Real.norm_eq_abs, pow_two] using
    (norm_integral_le_integral_norm (μ := μ) (fun x => m x • rankOne ℝ (r x) (r x)))

theorem featureCovariance_inner (r : α → H) (m : α → ℝ)
    (hr : Integrable (fun x => m x • rankOne ℝ (r x) (r x)) μ) (f g : H) :
    ⟪featureCovariance μ r m f, g⟫_ℝ =
      ∫ x, m x * (⟪r x, f⟫_ℝ * ⟪r x, g⟫_ℝ) ∂μ := by
  let L := ((innerSL ℝ g).comp (ContinuousLinearMap.apply ℝ H f))
  have h := (L.integral_comp_comm hr).symm
  change ⟪g, featureCovariance μ r m f⟫_ℝ =
    ∫ x, ⟪g, (m x • rankOne ℝ (r x) (r x)) f⟫_ℝ ∂μ at h
  rw [real_inner_comm g (featureCovariance μ r m f), h]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [smul_apply, rankOne_apply, real_inner_smul_right]
    rw [real_inner_comm (r x) g]

/-- The rank-one covariance of the actual reproducing rows on the exterior
is the exterior compression viewed on the original projection range. -/
theorem featureCovariance_exterior_eq_compression {m : Measure α}
    (A : Set α) (hA : MeasurableSet A)
    (P : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) (hP : IsStarProjection P)
    (r : α → Lp ℝ 2 m) (hr : StronglyMeasurable r)
    (hI : Integrable (fun x => (Aᶜ.indicator (fun _ => (1 : ℝ))) x * ‖r x‖ ^ 2) m)
    (hact : ∀ f : Lp ℝ 2 m, P f =ᵐ[m] fun x => ⟪r x, f⟫_ℝ) :
    featureCovariance m r (Aᶜ.indicator (fun _ => (1 : ℝ))) =
      P * (1 - indicatorOnL2 A hA) * P := by
  let Q : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m := indicatorOnL2 A hA
  let G : α → ℝ := Aᶜ.indicator (fun _ => 1)
  have hG : ∀ x, 0 ≤ G x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hi : Integrable (fun x => G x • rankOne ℝ (r x) (r x)) m :=
    integrable_featureRankOne r G (hr) (measurable_const.indicator hA.compl)
      (by simpa only [abs_of_nonneg (hG _)] using hI)
  have hPs : P.adjoint = P := hP.isSelfAdjoint.star_eq
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  rw [featureCovariance_inner r G hi]
  change _ = ⟪P ((1 - Q) (P f)), g⟫_ℝ
  rw [← P.adjoint_inner_right, hPs, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hact f, hact g, one_sub_indicatorOnL2_apply_ae A hA (P f)] with x hx hy hz
  change _ = ⟪((1 - Q) (P f) : Lp ℝ 2 m) x, P g x⟫_ℝ
  rw [RCLike.inner_apply, RCLike.conj_to_real, hz, hy]
  by_cases h : x ∈ Aᶜ
  · simp [G, hx, h, mul_comm]
  · simp [G, h]

end
end JointMoments
