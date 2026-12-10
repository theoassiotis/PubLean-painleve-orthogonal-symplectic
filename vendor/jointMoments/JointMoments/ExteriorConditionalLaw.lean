import JointMoments.ExteriorVoid
import JointMoments.PaperTheorem1_2
import Mathlib.Probability.ConditionalProbability

/-! Conditioning on the exterior void event in (20)–(22) of Lemma 2.14.
The conditional law here is the actual restriction of the Hua–Pickrell law.
Its representation by Bufetov's restricted projection is a separate step. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace JointMoments

noncomputable section

/-- Restrict to the configurations with no exterior point and renormalize. -/
def exteriorConditionalLaw (μ : ProbabilityMeasure Configuration) (R : ℝ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R)) : ProbabilityMeasure Configuration :=
  ⟨cond μ.toMeasure (Configuration.exteriorVoid R), cond_isProbabilityMeasure hpos.ne'⟩

theorem exteriorConditionalLaw_absolutelyContinuous (μ : ProbabilityMeasure Configuration)
    (R : ℝ) (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R)) :
    (exteriorConditionalLaw μ R hpos).toMeasure ≪ μ.toMeasure :=
  cond_absolutelyContinuous

/-- Under the actual conditional law all particles lie in the closed interval. -/
theorem ae_exteriorConditionalLaw_mem_exteriorVoid (μ : ProbabilityMeasure Configuration)
    {R : ℝ} (hR : 0 < R) (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R)) :
    ∀ᵐ C ∂(exteriorConditionalLaw μ R hpos).toMeasure, C ∈ Configuration.exteriorVoid R := by
  change ∀ᵐ _ ∂((μ.toMeasure (Configuration.exteriorVoid R))⁻¹ •
    μ.toMeasure.restrict (Configuration.exteriorVoid R)), _
  have hac : (μ.toMeasure (Configuration.exteriorVoid R))⁻¹ •
      μ.toMeasure.restrict (Configuration.exteriorVoid R) ≪
        μ.toMeasure.restrict (Configuration.exteriorVoid R) := Measure.smul_absolutelyContinuous
  exact hac.ae_le (ae_restrict_mem (Configuration.measurableSet_exteriorVoid hR))

/-- The first correlation measure has no atom at a prescribed nonzero point. -/
theorem ae_not_mem_configuration_points {s r : ℝ} (hs : -(1 / 2 : ℝ) < s)
    (hr : r ≠ 0) (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) :
    ∀ᵐ C ∂μ.toMeasure, r ∉ C.points := by
  let ν := realBoundaryEquilibrium s hs
  have hdet : ISDE.IsHuaPickrellDeterminantal s ν.toMeasure :=
    ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith)
  rw [configurationLawFromISDE_unique ν hdet μ hμ]
  have hcount := Configuration.measurable_annularCount (B := {r}) (measurableSet_singleton _)
    (show 0 < |r| / 2 by exact div_pos (abs_pos.mpr hr) (by norm_num))
    (show {r} ⊆ {x : ℝ | |r| / 2 < |x| ∧ |x| < |r| + 1} by
      intro x hx
      have he : x = r := Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨by linarith [abs_pos.mpr hr], by linarith⟩)
  have hset : {C : Configuration | r ∉ C.points} = {C | (C.points ∩ {r}).ncard = 0} := by
    ext C
    by_cases h : r ∈ C.points
    · simp [h, Set.inter_singleton_of_mem]
    · simp [h, Set.inter_singleton_of_notMem]
  have hm : MeasurableSet {C : Configuration | r ∉ C.points} := by
    rw [hset]
    exact measurableSet_eq_fun hcount measurable_const
  change ∀ᵐ C ∂ν.toMeasure.map configurationFromISDE, r ∉ C.points
  apply (ae_map_iff measurable_configurationFromISDE.aemeasurable hm).mpr
  filter_upwards [hdet.ae_signedPoint_simple, hdet.ae_signedPoint_ne hr] with ω hω hne
  rw [configurationFromISDE_eq_raw hω]
  intro h
  change r ∈ Set.range (ISDE.huaPickrellSignedPoint ω) \ {0} at h
  obtain ⟨i, hi⟩ := h.1
  exact hne i hi

/-- Boundary points have probability zero, so the actual conditional law is
supported on the open interval used in (20)–(23). -/
theorem ae_exteriorConditionalLaw_inside {s R : ℝ} (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R)) :
    ∀ᵐ C ∂(exteriorConditionalLaw μ R hpos).toMeasure, ∀ x ∈ C.points, |x| < R := by
  have hc := exteriorConditionalLaw_absolutelyContinuous μ R hpos
  filter_upwards [ae_exteriorConditionalLaw_mem_exteriorVoid μ hR hpos,
    hc.ae_le (ae_not_mem_configuration_points hs hR.ne' μ hμ),
    hc.ae_le (ae_not_mem_configuration_points hs (neg_ne_zero.mpr hR.ne') μ hμ)] with C hC hpos' hneg
  intro x hx
  apply lt_of_le_of_ne (hC x hx)
  intro h
  rcases (abs_eq hR.le).mp h with he | he
  · exact hpos' (he ▸ hx)
  · exact hneg (he ▸ hx)

/-- The finite cutoff sums still tend almost surely to the same principal
value after restriction. This is the pathwise step of (21). -/
theorem ae_exteriorConditionalLaw_cutoff_tendsto {s R : ℝ} (hs : -(1 / 2 : ℝ) < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R)) :
    ∀ᵐ C ∂(exteriorConditionalLaw μ R hpos).toMeasure,
      Tendsto C.cutoffSum atTop (𝓝 C.principalValue) := by
  obtain ⟨ν, _, hu, _, hlim⟩ := huaPickrellPointLawExists s hs
  obtain rfl := hu μ hμ
  exact (exteriorConditionalLaw_absolutelyContinuous μ R hpos).ae_le hlim

/-- The normalization in (22), for integrals against the restricted law. -/
theorem integral_exteriorConditionalLaw (μ : ProbabilityMeasure Configuration) (R : ℝ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R)) (f : Configuration → ℝ) :
    (μ.toMeasure (Configuration.exteriorVoid R)).toReal *
        (∫ C, f C ∂(exteriorConditionalLaw μ R hpos).toMeasure) =
      ∫ C in Configuration.exteriorVoid R, f C ∂μ.toMeasure := by
  have h : 0 < (μ.toMeasure (Configuration.exteriorVoid R)).toReal :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  change (μ.toMeasure (Configuration.exteriorVoid R)).toReal *
    (∫ C, f C ∂((μ.toMeasure (Configuration.exteriorVoid R))⁻¹ •
      μ.toMeasure.restrict (Configuration.exteriorVoid R))) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ h.ne', one_mul]

/-- A nonnegative statistic under the normalized restriction is bounded by
its original expectation divided by the void probability. -/
theorem lintegral_exteriorConditionalLaw_le (μ : ProbabilityMeasure Configuration) (R : ℝ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R)) (f : Configuration → ℝ≥0∞) :
    (∫⁻ C, f C ∂(exteriorConditionalLaw μ R hpos).toMeasure) ≤
      (μ.toMeasure (Configuration.exteriorVoid R))⁻¹ * ∫⁻ C, f C ∂μ.toMeasure := by
  change (∫⁻ C, f C ∂((μ.toMeasure (Configuration.exteriorVoid R))⁻¹ •
    μ.toMeasure.restrict (Configuration.exteriorVoid R))) ≤ _
  rw [lintegral_smul_measure]
  exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)

/-- Nontriviality of the principal value under the positive-probability
restriction implies nontriviality under the original law. -/
theorem principalValue_ne_ae_zero_of_exteriorConditionalLaw {μ : ProbabilityMeasure Configuration}
    {R : ℝ} {hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R)}
    (h : ¬ Configuration.principalValue =ᵐ[(exteriorConditionalLaw μ R hpos).toMeasure] 0) :
    ¬ Configuration.principalValue =ᵐ[μ.toMeasure] 0 :=
  fun hz => h ((exteriorConditionalLaw_absolutelyContinuous μ R hpos).ae_eq hz)

/-- Lemma 2.14, once supplied, implies the strict inequality in Theorem 1.2
for every positive exponent in the stated domain. -/
theorem limitingMoment_pos_of_principalValue_ne_ae_zero
    {s h : ℝ} {μ : ProbabilityMeasure Configuration} (_hh : 0 < h)
    (hI : Integrable (fun C : Configuration => |C.principalValue| ^ (2 * h)) μ.toMeasure)
    (hne : ¬ Configuration.principalValue =ᵐ[μ.toMeasure] 0) :
    0 < limitingMoment μ s h := by
  have hnonneg : 0 ≤ fun C : Configuration => |C.principalValue| ^ (2 * h) :=
    fun C => Real.rpow_nonneg (abs_nonneg _) _
  have hp : 0 < principalRpowMoment μ h := by
    unfold principalRpowMoment
    by_contra! hz
    have he := (integral_eq_zero_iff_of_nonneg hnonneg hI).mp
      (le_antisymm hz (integral_nonneg hnonneg))
    apply hne
    filter_upwards [he] with C hC
    change |C.principalValue| ^ (2 * h) = 0 at hC
    change C.principalValue = 0
    by_contra hx
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hx) (2 * h)).ne' hC
  exact mul_pos (mul_pos (barnesConstant_pos s) (by positivity)) hp

end
end JointMoments
