module

public import PainleveOrthogonalSymplectic.RHFiniteCircleSegment
public import PainleveOrthogonalSymplectic.CircleFourierRegularity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Bounded splice between normalized Haar circle `L²` and the signed
Lebesgue half-circle charts used by the finite circle–segment kernels. -/
open Complex Filter MeasureTheory Set
open scoped Real Topology ENNReal ComplexConjugate

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

instance rhFiniteCircle_period_pos : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

abbrev FiniteCircleL2 := CircleL2 (2*Real.pi)
abbrev FiniteCircleChartL2 := Lp ℂ 2 rhPositiveRayMeasure

local notation "μC" => (@AddCircle.haarAddCircle (2*Real.pi) rhFiniteCircle_period_pos)

/-- The signed angular half-chart pushes Lebesgue measure to at most `2π`
times normalized Haar measure. Endpoints have been excluded to avoid choosing
a representative of the periodic endpoint. -/
theorem map_signed_halfCircle_le {σ : ℝ} (hσ : |σ| = 1) :
    Measure.map (fun θ : ℝ => ((σ*θ : ℝ) : AddCircle (2*Real.pi)))
      (volume.restrict (Ioo 0 Real.pi)) ≤ ENNReal.ofReal (2*Real.pi) • μC := by
  have hσ0 : σ ≠ 0 := by intro he; simp [he] at hσ
  have hmul : MeasurePreserving (fun θ : ℝ => σ*θ) volume volume := by
    refine ⟨measurable_const_mul σ, ?_⟩
    rw [Real.map_volume_mul_left hσ0]
    simp [abs_inv, hσ]
  have hCover := AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)
  have hEnd : -Real.pi + 2*Real.pi = Real.pi := by ring
  rw [hEnd] at hCover
  have hRestricted := hmul.restrict_preimage (s := Ioc (-Real.pi) Real.pi) measurableSet_Ioc
  have hComp := hCover.comp hRestricted
  have hSub : Ioo (0 : ℝ) Real.pi ⊆
      (fun θ : ℝ => σ*θ) ⁻¹' Ioc (-Real.pi) Real.pi := by
    intro θ hθ
    have hAbs : |σ*θ| < Real.pi := by rw [abs_mul, hσ, one_mul, abs_of_pos hθ.1]; exact hθ.2
    exact ⟨(abs_lt.mp hAbs).1, (abs_lt.mp hAbs).2.le⟩
  calc
    _ ≤ Measure.map (fun θ : ℝ => ((σ*θ : ℝ) : AddCircle (2*Real.pi)))
        (volume.restrict ((fun θ : ℝ => σ*θ) ⁻¹' Ioc (-Real.pi) Real.pi)) :=
      Measure.map_mono (Measure.restrict_mono hSub le_rfl) (by fun_prop)
    _ = (volume : Measure (AddCircle (2*Real.pi))) := hComp.map_eq
    _ = _ := AddCircle.volume_eq_smul_haarAddCircle

private theorem positiveRay_restrict_halfCircle :
    rhPositiveRayMeasure.restrict (Ioo (0 : ℝ) Real.pi) = volume.restrict (Ioo 0 Real.pi) := by
  unfold rhPositiveRayMeasure
  rw [Measure.restrict_restrict measurableSet_Ioo]
  congr 1
  exact inter_eq_left.mpr Ioo_subset_Ioi_self

/-- Pullback to a signed half-circle, extended by zero on the rest of the
positive Lebesgue parameter ray. -/
def signedHalfCirclePullback (σ : ℝ) (f : FiniteCircleL2) (θ : ℝ) : ℂ :=
  (Ioo (0 : ℝ) Real.pi).indicator (fun θ => f ((σ*θ : ℝ) : AddCircle (2*Real.pi))) θ

theorem memLp_signedHalfCirclePullback {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleL2) :
    MemLp (signedHalfCirclePullback σ f) 2 rhPositiveRayMeasure := by
  have hMap := map_signed_halfCircle_le hσ
  have hfMap := (Lp.memLp f).of_measure_le_smul ENNReal.ofReal_ne_top hMap
  have hfComp := hfMap.comp_of_map (show AEMeasurable
    (fun θ : ℝ => ((σ*θ : ℝ) : AddCircle (2*Real.pi))) (volume.restrict (Ioo 0 Real.pi)) by fun_prop)
  unfold signedHalfCirclePullback
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet, positiveRay_restrict_halfCircle]
  exact hfComp

/-- The signed restriction has the exact normalization factor `√(2π)`. -/
theorem eLpNorm_signedHalfCirclePullback_le {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleL2) :
    eLpNorm (signedHalfCirclePullback σ f) 2 rhPositiveRayMeasure ≤
      (ENNReal.ofReal (2*Real.pi))^(1/(2:ℝ)) * eLpNorm f 2 μC := by
  have hMap := map_signed_halfCircle_le hσ
  have hfMap := (Lp.memLp f).of_measure_le_smul ENNReal.ofReal_ne_top hMap
  unfold signedHalfCirclePullback
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
    positiveRay_restrict_halfCircle]
  change eLpNorm ((f : AddCircle (2*Real.pi) → ℂ) ∘
    (fun θ : ℝ => ((σ*θ : ℝ) : AddCircle (2*Real.pi)))) 2 (volume.restrict (Ioo 0 Real.pi)) ≤ _
  rw [← eLpNorm_map_measure hfMap.aestronglyMeasurable (show AEMeasurable
      (fun θ : ℝ => ((σ*θ : ℝ) : AddCircle (2*Real.pi))) (volume.restrict (Ioo 0 Real.pi)) by fun_prop)]
  simpa using (eLpNorm_le_of_measure_le_smul (f := (f : AddCircle (2*Real.pi) → ℂ)) (p := 2) hMap)

private theorem signedHalfCirclePullback_congr {σ : ℝ} (hσ : |σ| = 1)
    {f g : AddCircle (2*Real.pi) → ℂ} (hfg : f =ᵐ[μC] g) :
    (Ioo (0 : ℝ) Real.pi).indicator (fun θ => f ((σ*θ : ℝ) : AddCircle (2*Real.pi))) =ᵐ[rhPositiveRayMeasure]
      (Ioo (0 : ℝ) Real.pi).indicator (fun θ => g ((σ*θ : ℝ) : AddCircle (2*Real.pi))) := by
  have hQ : QuasiMeasurePreserving
      (fun θ : ℝ => ((σ*θ : ℝ) : AddCircle (2*Real.pi))) (volume.restrict (Ioo 0 Real.pi)) μC :=
    ⟨by fun_prop, Measure.absolutelyContinuous_of_le_smul (map_signed_halfCircle_le hσ)⟩
  have hPull := hQ.ae hfg
  rw [← positiveRay_restrict_halfCircle, ae_restrict_iff' measurableSet_Ioo] at hPull
  filter_upwards [hPull] with θ hθ
  by_cases hmem : θ ∈ Ioo (0 : ℝ) Real.pi
  · simp only [indicator_of_mem hmem]
    exact hθ hmem
  · simp only [indicator_of_notMem hmem]

private def signedHalfCircleToLp {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleL2) : FiniteCircleChartL2 :=
  (memLp_signedHalfCirclePullback hσ f).toLp _

private theorem coeFn_signedHalfCircleToLp {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleL2) :
    signedHalfCircleToLp hσ f =ᵐ[rhPositiveRayMeasure] signedHalfCirclePullback σ f :=
  MemLp.coeFn_toLp _

private theorem norm_signedHalfCircleToLp_le {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleL2) :
    ‖signedHalfCircleToLp hσ f‖ ≤ Real.sqrt (2*Real.pi) * ‖f‖ := by
  rw [signedHalfCircleToLp, Lp.norm_toLp, Lp.norm_def]
  have h := ENNReal.toReal_mono
    (show (ENNReal.ofReal (2*Real.pi))^(1/(2:ℝ)) * eLpNorm f 2 μC ≠ ⊤ by finiteness)
    (eLpNorm_signedHalfCirclePullback_le hσ f)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    Real.sqrt_eq_rpow] using h

private def signedHalfCircleRestrictionLinear {σ : ℝ} (hσ : |σ| = 1) :
    FiniteCircleL2 →ₗ[ℂ] FiniteCircleChartL2 where
  toFun := signedHalfCircleToLp hσ
  map_add' f g := by
    apply Lp.ext
    have hRaw := signedHalfCirclePullback_congr hσ (Lp.coeFn_add f g)
    filter_upwards [coeFn_signedHalfCircleToLp hσ (f+g), coeFn_signedHalfCircleToLp hσ f,
      coeFn_signedHalfCircleToLp hσ g,
      Lp.coeFn_add (signedHalfCircleToLp hσ f) (signedHalfCircleToLp hσ g), hRaw] with θ hfg hf hg hAdd hEq
    rw [hfg, hAdd, Pi.add_apply, hf, hg]
    exact hEq.trans (by simp only [signedHalfCirclePullback, Pi.add_apply, indicator_add])
  map_smul' c f := by
    apply Lp.ext
    have hRaw := signedHalfCirclePullback_congr hσ (Lp.coeFn_smul c f)
    filter_upwards [coeFn_signedHalfCircleToLp hσ (c • f), coeFn_signedHalfCircleToLp hσ f,
      Lp.coeFn_smul c (signedHalfCircleToLp hσ f), hRaw] with θ hcf hf hSmul hEq
    rw [RingHom.id_apply, hcf, hSmul, Pi.smul_apply, hf]
    exact hEq.trans (by simp only [signedHalfCirclePullback, Pi.smul_apply, indicator_smul])

/-- Restriction from normalized-Haar circle `L²` to one signed angular
half-chart, with zero extension to the positive Lebesgue parameter ray. -/
@[no_expose] def signedHalfCircleRestrictionCLM {σ : ℝ} (hσ : |σ| = 1) :
    FiniteCircleL2 →L[ℂ] FiniteCircleChartL2 :=
  (signedHalfCircleRestrictionLinear hσ).mkContinuous (Real.sqrt (2*Real.pi)) (norm_signedHalfCircleToLp_le hσ)

theorem coeFn_signedHalfCircleRestrictionCLM {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleL2) :
    signedHalfCircleRestrictionCLM hσ f =ᵐ[rhPositiveRayMeasure] signedHalfCirclePullback σ f :=
  coeFn_signedHalfCircleToLp hσ f

/-- Sharp normalization bound for either signed half-circle restriction. -/
theorem norm_signedHalfCircleRestrictionCLM_le {σ : ℝ} (hσ : |σ| = 1) :
    ‖signedHalfCircleRestrictionCLM hσ‖ ≤ Real.sqrt (2*Real.pi) := by
  unfold signedHalfCircleRestrictionCLM
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

private theorem haarCircle_le_volume : μC ≤ (volume : Measure (AddCircle (2*Real.pi))) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  calc
    μC = (1 : ℝ≥0∞) • μC := (one_smul _ _).symm
    _ ≤ _ := by
      gcongr
      exact ENNReal.one_le_ofReal.mpr (by linarith [Real.two_le_pi])

private theorem measurePreserving_signed_mul {σ : ℝ} (hσ : |σ| = 1) :
    MeasurePreserving (fun θ : ℝ => σ*θ) volume volume := by
  have hσ0 : σ ≠ 0 := by intro he; simp [he] at hσ
  refine ⟨measurable_const_mul σ, ?_⟩
  rw [Real.map_volume_mul_left hσ0]
  simp [abs_inv, hσ]

private def circlePrincipalAngle (x : AddCircle (2*Real.pi)) : ℝ :=
  (AddCircle.equivIoc (2*Real.pi) (-Real.pi) x : ℝ)

private theorem measurePreserving_circlePrincipalAngle :
    MeasurePreserving circlePrincipalAngle (volume : Measure (AddCircle (2*Real.pi)))
      (volume.restrict (Ioc (-Real.pi) (-Real.pi + 2*Real.pi))) :=
  (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc (2*Real.pi))

/-- Actual zero extension from a signed positive angular half-chart to the
normalized Haar circle, using the principal representative in `(-π,π]`. -/
def signedHalfCircleExtension (σ : ℝ) (f : ℝ → ℂ) (x : AddCircle (2*Real.pi)) : ℂ :=
  AddCircle.liftIoc (2*Real.pi) (-Real.pi)
    (fun θ => (Ioo (0 : ℝ) Real.pi).indicator f (σ*θ)) x

private theorem memLp_zeroExtendedChart (f : FiniteCircleChartL2) :
    MemLp ((Ioo (0 : ℝ) Real.pi).indicator f) 2 (volume : Measure ℝ) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
  exact (Lp.memLp f).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)

private theorem eLpNorm_zeroExtendedChart_le (f : FiniteCircleChartL2) :
    eLpNorm ((Ioo (0 : ℝ) Real.pi).indicator f) 2 (volume : Measure ℝ) ≤
      eLpNorm f 2 rhPositiveRayMeasure := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)

theorem memLp_signedHalfCircleExtension {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleChartL2) :
    MemLp (signedHalfCircleExtension σ f) 2 μC := by
  have hRef := (memLp_zeroExtendedChart f).comp_measurePreserving (measurePreserving_signed_mul hσ)
  have hLift := (hRef.restrict (Ioc (-Real.pi) (-Real.pi+2*Real.pi))).memLp_liftIoc (T := 2*Real.pi) (t := -Real.pi)
  exact hLift.mono_measure haarCircle_le_volume

/-- Extension into normalized Haar `L²` is bounded by one. -/
theorem eLpNorm_signedHalfCircleExtension_le {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleChartL2) :
    eLpNorm (signedHalfCircleExtension σ f) 2 μC ≤ eLpNorm f 2 rhPositiveRayMeasure := by
  have hRef := (memLp_zeroExtendedChart f).comp_measurePreserving (measurePreserving_signed_mul hσ)
  calc
    _ ≤ eLpNorm (signedHalfCircleExtension σ f) 2 (volume : Measure (AddCircle (2*Real.pi))) :=
      eLpNorm_mono_measure _ haarCircle_le_volume
    _ = eLpNorm (fun θ => (Ioo (0 : ℝ) Real.pi).indicator f (σ*θ)) 2
        (volume.restrict (Ioc (-Real.pi) (-Real.pi + 2*Real.pi))) := by
      exact eLpNorm_comp_measurePreserving (hRef.restrict (Ioc (-Real.pi) (-Real.pi+2*Real.pi))).aestronglyMeasurable measurePreserving_circlePrincipalAngle
    _ ≤ eLpNorm (fun θ => (Ioo (0 : ℝ) Real.pi).indicator f (σ*θ)) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm ((Ioo (0 : ℝ) Real.pi).indicator f) 2 volume :=
      eLpNorm_comp_measurePreserving (memLp_zeroExtendedChart f).aestronglyMeasurable (measurePreserving_signed_mul hσ)
    _ ≤ _ := eLpNorm_zeroExtendedChart_le f

private theorem zeroExtendedChart_congr {f g : ℝ → ℂ} (hfg : f =ᵐ[rhPositiveRayMeasure] g) :
    (Ioo (0 : ℝ) Real.pi).indicator f =ᵐ[(volume : Measure ℝ)] (Ioo (0 : ℝ) Real.pi).indicator g := by
  unfold rhPositiveRayMeasure at hfg
  change (∀ᵐ θ ∂volume.restrict (Ioi (0 : ℝ)), f θ = g θ) at hfg
  rw [ae_restrict_iff' measurableSet_Ioi] at hfg
  filter_upwards [hfg] with θ hθ
  by_cases hmem : θ ∈ Ioo (0 : ℝ) Real.pi
  · simp only [indicator_of_mem hmem]
    exact hθ hmem.1
  · simp only [indicator_of_notMem hmem]

private theorem signedHalfCircleExtension_congr {σ : ℝ} (hσ : |σ| = 1)
    {f g : ℝ → ℂ} (hfg : f =ᵐ[rhPositiveRayMeasure] g) :
    signedHalfCircleExtension σ f =ᵐ[μC] signedHalfCircleExtension σ g := by
  have hRef := (measurePreserving_signed_mul hσ).quasiMeasurePreserving.ae (zeroExtendedChart_congr hfg)
  have hRes : ∀ᵐ θ ∂volume.restrict (Ioc (-Real.pi) (-Real.pi+2*Real.pi)),
      (Ioo (0 : ℝ) Real.pi).indicator f (σ*θ) = (Ioo (0 : ℝ) Real.pi).indicator g (σ*θ) :=
    hRef.filter_mono (ae_mono Measure.restrict_le_self)
  have hLift := measurePreserving_circlePrincipalAngle.quasiMeasurePreserving.ae hRes
  exact hLift.filter_mono (ae_mono haarCircle_le_volume)

private def signedHalfCircleExtensionToLp {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleChartL2) : FiniteCircleL2 :=
  (memLp_signedHalfCircleExtension hσ f).toLp _

private theorem coeFn_signedHalfCircleExtensionToLp {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleChartL2) :
    signedHalfCircleExtensionToLp hσ f =ᵐ[μC] signedHalfCircleExtension σ f := MemLp.coeFn_toLp _

private theorem norm_signedHalfCircleExtensionToLp_le {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleChartL2) :
    ‖signedHalfCircleExtensionToLp hσ f‖ ≤ ‖f‖ := by
  rw [signedHalfCircleExtensionToLp, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_signedHalfCircleExtension_le hσ f)

private def signedHalfCircleSpliceLinear {σ : ℝ} (hσ : |σ| = 1) :
    FiniteCircleChartL2 →ₗ[ℂ] FiniteCircleL2 where
  toFun := signedHalfCircleExtensionToLp hσ
  map_add' f g := by
    apply Lp.ext
    have hRaw := signedHalfCircleExtension_congr hσ (Lp.coeFn_add f g)
    filter_upwards [coeFn_signedHalfCircleExtensionToLp hσ (f+g), coeFn_signedHalfCircleExtensionToLp hσ f,
      coeFn_signedHalfCircleExtensionToLp hσ g,
      Lp.coeFn_add (signedHalfCircleExtensionToLp hσ f) (signedHalfCircleExtensionToLp hσ g), hRaw] with x hfg hf hg hAdd hEq
    rw [hfg, hAdd, Pi.add_apply, hf, hg]
    exact hEq.trans (by
      simp only [signedHalfCircleExtension, AddCircle.liftIoc, Set.domRestrict_def, Function.comp_def]
      by_cases hm : σ * (AddCircle.equivIoc (2*Real.pi) (-Real.pi) x : ℝ) ∈ Ioo (0 : ℝ) Real.pi
      · simp only [indicator_of_mem hm, Pi.add_apply]
      · simp only [indicator_of_notMem hm, add_zero])
  map_smul' c f := by
    apply Lp.ext
    have hRaw := signedHalfCircleExtension_congr hσ (Lp.coeFn_smul c f)
    filter_upwards [coeFn_signedHalfCircleExtensionToLp hσ (c • f), coeFn_signedHalfCircleExtensionToLp hσ f,
      Lp.coeFn_smul c (signedHalfCircleExtensionToLp hσ f), hRaw] with x hcf hf hSmul hEq
    rw [RingHom.id_apply, hcf, hSmul, Pi.smul_apply, hf]
    exact hEq.trans (by
      simp only [signedHalfCircleExtension, AddCircle.liftIoc, Set.domRestrict_def, Function.comp_def]
      by_cases hm : σ * (AddCircle.equivIoc (2*Real.pi) (-Real.pi) x : ℝ) ∈ Ioo (0 : ℝ) Real.pi
      · simp only [indicator_of_mem hm, Pi.smul_apply]
      · simp only [indicator_of_notMem hm, smul_zero])

/-- Actual bounded zero-extension splice from a signed half-chart to the
normalized Haar circle. -/
@[no_expose] def signedHalfCircleSpliceCLM {σ : ℝ} (hσ : |σ| = 1) :
    FiniteCircleChartL2 →L[ℂ] FiniteCircleL2 :=
  (signedHalfCircleSpliceLinear hσ).mkContinuous 1 (by intro f; change ‖signedHalfCircleExtensionToLp hσ f‖ ≤ 1*‖f‖; simpa only [one_mul] using norm_signedHalfCircleExtensionToLp_le hσ f)

theorem coeFn_signedHalfCircleSpliceCLM {σ : ℝ} (hσ : |σ| = 1) (f : FiniteCircleChartL2) :
    signedHalfCircleSpliceCLM hσ f =ᵐ[μC] signedHalfCircleExtension σ f := coeFn_signedHalfCircleExtensionToLp hσ f

theorem norm_signedHalfCircleSpliceCLM_le {σ : ℝ} (hσ : |σ| = 1) :
    ‖signedHalfCircleSpliceCLM hσ‖ ≤ 1 := by
  unfold signedHalfCircleSpliceCLM
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The two actual signed extensions reconstruct every circle `L²` density. -/
theorem signedHalfCircleSplice_restriction_add (f : FiniteCircleL2) :
    signedHalfCircleSpliceCLM (show |(1:ℝ)|=1 by norm_num)
        (signedHalfCircleRestrictionCLM (show |(1:ℝ)|=1 by norm_num) f) +
      signedHalfCircleSpliceCLM (show |(-1:ℝ)|=1 by norm_num)
        (signedHalfCircleRestrictionCLM (show |(-1:ℝ)|=1 by norm_num) f) = f := by
  let hp : |(1:ℝ)|=1 := by norm_num
  let hm : |(-1:ℝ)|=1 := by norm_num
  have hPos := (coeFn_signedHalfCircleSpliceCLM hp (signedHalfCircleRestrictionCLM hp f)).trans
    (signedHalfCircleExtension_congr hp (coeFn_signedHalfCircleRestrictionCLM hp f))
  have hNeg := (coeFn_signedHalfCircleSpliceCLM hm (signedHalfCircleRestrictionCLM hm f)).trans
    (signedHalfCircleExtension_congr hm (coeFn_signedHalfCircleRestrictionCLM hm f))
  have hAvoidReal : ∀ᵐ θ ∂volume.restrict (Ioc (-Real.pi) (-Real.pi+2*Real.pi)), θ ≠ 0 ∧ θ ≠ Real.pi :=
    (((volume : Measure ℝ).ae_ne (0:ℝ)).and ((volume : Measure ℝ).ae_ne Real.pi)).filter_mono (ae_mono Measure.restrict_le_self)
  have hAvoid := (measurePreserving_circlePrincipalAngle.quasiMeasurePreserving.ae hAvoidReal).filter_mono
    (ae_mono haarCircle_le_volume)
  apply Lp.ext
  filter_upwards [hPos, hNeg, hAvoid,
    Lp.coeFn_add (signedHalfCircleSpliceCLM hp (signedHalfCircleRestrictionCLM hp f))
      (signedHalfCircleSpliceCLM hm (signedHalfCircleRestrictionCLM hm f))] with x hP hN hx hAdd
  rw [hAdd, Pi.add_apply, hP, hN]
  let θ : ℝ := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) x : ℝ)
  have hθlo : -Real.pi < θ := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) x).property.1
  have hθhi : θ ≤ Real.pi := by
    have hh := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) x).property.2
    dsimp [θ]
    linarith
  change θ ≠ 0 ∧ θ ≠ Real.pi at hx
  have hθhi' : θ < Real.pi := lt_of_le_of_ne hθhi hx.2
  have hco : (θ : AddCircle (2*Real.pi)) = x := AddCircle.coe_equivIoc
  simp only [signedHalfCircleExtension, AddCircle.liftIoc, Set.domRestrict_def, Function.comp_def, one_mul, neg_one_mul]
  change (Ioo (0:ℝ) Real.pi).indicator (signedHalfCirclePullback 1 f) θ +
    (Ioo (0:ℝ) Real.pi).indicator (signedHalfCirclePullback (-1) f) (-θ) = f x
  by_cases hθpos : 0 < θ
  · have hMem : θ ∈ Ioo (0:ℝ) Real.pi := ⟨hθpos, hθhi'⟩
    have hNot : -θ ∉ Ioo (0:ℝ) Real.pi := by intro hh; linarith [hh.1]
    simp only [indicator_of_mem hMem, indicator_of_notMem hNot, add_zero,
      signedHalfCirclePullback, one_mul, hco]
  · have hθneg : θ < 0 := lt_of_le_of_ne (le_of_not_gt hθpos) hx.1
    have hMem : -θ ∈ Ioo (0:ℝ) Real.pi := ⟨by linarith, by linarith⟩
    have hNot : θ ∉ Ioo (0:ℝ) Real.pi := by intro hh; linarith [hh.1]
    simp only [indicator_of_mem hMem, indicator_of_notMem hNot, zero_add,
      signedHalfCirclePullback, neg_one_mul, neg_neg, hco]

/-- Rotation places either chart at an arbitrary circle attachment point. -/
def rotatedHalfCircleRestrictionCLM (α : AddCircle (2*Real.pi)) {σ : ℝ} (hσ : |σ|=1) :
    FiniteCircleL2 →L[ℂ] FiniteCircleChartL2 :=
  (signedHalfCircleRestrictionCLM hσ).comp (circleL2Translation (2*Real.pi) α).toContinuousLinearMap

/-- The inverse rotation places the spliced density at the same attachment. -/
def rotatedHalfCircleSpliceCLM (α : AddCircle (2*Real.pi)) {σ : ℝ} (hσ : |σ|=1) :
    FiniteCircleChartL2 →L[ℂ] FiniteCircleL2 :=
  (circleL2Translation (2*Real.pi) (-α)).toContinuousLinearMap.comp (signedHalfCircleSpliceCLM hσ)

/-- Actual signed angular representative at a rotated attachment. -/
theorem coeFn_rotatedHalfCircleRestrictionCLM (α : AddCircle (2*Real.pi)) {σ : ℝ} (hσ : |σ|=1)
    (f : FiniteCircleL2) :
    rotatedHalfCircleRestrictionCLM α hσ f =ᵐ[rhPositiveRayMeasure]
      (Ioo (0:ℝ) Real.pi).indicator (fun θ => f (((σ*θ : ℝ) : AddCircle (2*Real.pi)) + α)) := by
  have h := coeFn_signedHalfCircleRestrictionCLM hσ (circleL2Translation (2*Real.pi) α f)
  have h' := signedHalfCirclePullback_congr hσ (coeFn_circleL2Translation α f)
  exact h.trans h'

/-- Actual zero-extension representative at the rotated attachment. -/
theorem coeFn_rotatedHalfCircleSpliceCLM (α : AddCircle (2*Real.pi)) {σ : ℝ} (hσ : |σ|=1)
    (f : FiniteCircleChartL2) :
    rotatedHalfCircleSpliceCLM α hσ f =ᵐ[μC]
      fun x => signedHalfCircleExtension σ f (x - α) := by
  have h := coeFn_circleL2Translation (-α) (signedHalfCircleSpliceCLM hσ f)
  have h' := (measurePreserving_add_right μC (-α)).quasiMeasurePreserving.ae
    (coeFn_signedHalfCircleSpliceCLM hσ f)
  filter_upwards [h, h'] with x hx hx'
  simpa only [rotatedHalfCircleSpliceCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, sub_eq_add_neg] using hx.trans hx'

/-- Actual normalized-Haar circle-to-segment operator, obtained by summing
the two signed half-circle chart integrals at the attachment angle `α`. -/
def circleToSegmentHaarOperator {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0 < (conj n*u).re)
    (α : AddCircle (2*Real.pi)) (_hα : circleRadialPoint 1 α = n) (L : ℝ) : FiniteCircleL2 →L[ℂ] FiniteCircleChartL2 :=
  (circleToSegmentOperator hR hn hu (show |(1:ℝ)|=1 by norm_num) ha L).comp
    (rotatedHalfCircleRestrictionCLM α (show |(1:ℝ)|=1 by norm_num)) +
  (circleToSegmentOperator hR hn hu (show |(-1:ℝ)|=1 by norm_num) ha L).comp
    (rotatedHalfCircleRestrictionCLM α (show |(-1:ℝ)|=1 by norm_num))

/-- Actual segment-to-normalized-Haar-circle operator, spliced from both
signed target half-charts and rotated to the attachment angle `α`. -/
def segmentToCircleHaarOperator {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0 < (conj n*u).re)
    (α : AddCircle (2*Real.pi)) (_hα : circleRadialPoint 1 α = n) (L : ℝ) : FiniteCircleChartL2 →L[ℂ] FiniteCircleL2 :=
  (rotatedHalfCircleSpliceCLM α (show |(1:ℝ)|=1 by norm_num)).comp
    (segmentToCircleOperator hR hn hu (show |(1:ℝ)|=1 by norm_num) ha L) +
  (rotatedHalfCircleSpliceCLM α (show |(-1:ℝ)|=1 by norm_num)).comp
    (segmentToCircleOperator hR hn hu (show |(-1:ℝ)|=1 by norm_num) ha L)

theorem norm_rotatedHalfCircleRestrictionCLM_le (α : AddCircle (2*Real.pi)) {σ : ℝ} (hσ : |σ|=1) :
    ‖rotatedHalfCircleRestrictionCLM α hσ‖ ≤ Real.sqrt (2*Real.pi) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  change ‖signedHalfCircleRestrictionCLM hσ (circleL2Translation (2*Real.pi) α f)‖ ≤ _
  exact ((signedHalfCircleRestrictionCLM hσ).le_opNorm _).trans
    (by rw [LinearIsometry.norm_map]; exact (mul_le_mul_of_nonneg_right
      (norm_signedHalfCircleRestrictionCLM_le hσ) (norm_nonneg _)))

theorem norm_rotatedHalfCircleSpliceCLM_le (α : AddCircle (2*Real.pi)) {σ : ℝ} (hσ : |σ|=1) :
    ‖rotatedHalfCircleSpliceCLM α hσ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖circleL2Translation (2*Real.pi) (-α) (signedHalfCircleSpliceCLM hσ f)‖ ≤ _
  rw [LinearIsometry.norm_map, one_mul]
  exact ((signedHalfCircleSpliceCLM hσ).le_opNorm _).trans
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (norm_signedHalfCircleSpliceCLM_le hσ) (norm_nonneg _)))

/-- Explicit bound on the actual normalized-Haar circle-source interaction. -/
theorem norm_circleToSegmentHaarOperator_le {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0 < (conj n*u).re)
    (α : AddCircle (2*Real.pi)) (hα : circleRadialPoint 1 α = n) (L : ℝ) :
    ‖circleToSegmentHaarOperator hR hn hu ha α hα L‖ ≤
      8*(R/(2*Real.pi*circleSegmentSeparationConstant R n u))*Real.sqrt (2*Real.pi) := by
  let D := R/(2*Real.pi*circleSegmentSeparationConstant R n u)
  have hD : 0 ≤ D := by have hc := circleSegmentSeparationConstant_pos hR ha; dsimp [D]; positivity
  have hTerm (σ : ℝ) (hσ : |σ|=1) :
      ‖(circleToSegmentOperator hR hn hu hσ ha L).comp (rotatedHalfCircleRestrictionCLM α hσ)‖ ≤
        (4*D)*Real.sqrt (2*Real.pi) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_circleToSegmentOperator_le hR hn hu hσ ha L)
      (norm_rotatedHalfCircleRestrictionCLM_le α hσ) (norm_nonneg _) (by positivity))
  exact (norm_add_le _ _).trans ((add_le_add (hTerm 1 (by norm_num)) (hTerm (-1) (by norm_num))).trans_eq (by dsimp [D]; ring))

/-- Explicit bound on the actual normalized-Haar circle-target interaction. -/
theorem norm_segmentToCircleHaarOperator_le {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0 < (conj n*u).re)
    (α : AddCircle (2*Real.pi)) (hα : circleRadialPoint 1 α = n) (L : ℝ) :
    ‖segmentToCircleHaarOperator hR hn hu ha α hα L‖ ≤
      8*(1/(2*Real.pi*circleSegmentSeparationConstant R n u)) := by
  let D := 1/(2*Real.pi*circleSegmentSeparationConstant R n u)
  have hD : 0 ≤ D := by have hc := circleSegmentSeparationConstant_pos hR ha; dsimp [D]; positivity
  have hTerm (σ : ℝ) (hσ : |σ|=1) :
      ‖(rotatedHalfCircleSpliceCLM α hσ).comp (segmentToCircleOperator hR hn hu hσ ha L)‖ ≤ 4*D := by
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [one_mul] using mul_le_mul (norm_rotatedHalfCircleSpliceCLM_le α hσ)
        (norm_segmentToCircleOperator_le hR hn hu hσ ha L) (norm_nonneg _) zero_le_one)
  exact (norm_add_le _ _).trans ((add_le_add (hTerm 1 (by norm_num)) (hTerm (-1) (by norm_num))).trans_eq (by dsimp [D]; ring))

section Matrix
variable {ι : Type*} [Fintype ι]

/-- Entrywise transfer of a bounded scalar contour interaction. -/
def finiteContourMatrixTransfer {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) :
    (ι → ι → E) →L[ℂ] (ι → ι → F) :=
  ContinuousLinearMap.piMap fun _i => ContinuousLinearMap.piMap fun _j => A

@[simp] theorem finiteContourMatrixTransfer_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E →L[ℂ] F) (f : ι → ι → E) (i j : ι) :
    finiteContourMatrixTransfer (ι := ι) A f i j = A (f i j) := rfl

/-- The entrywise maximum norm preserves every scalar operator bound. -/
theorem norm_finiteContourMatrixTransfer_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E →L[ℂ] F) : ‖finiteContourMatrixTransfer (ι := ι) A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  exact (A.le_opNorm (f i j)).trans (mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) (norm_nonneg _))

/-- Matrix circle-source interaction with the actual normalized-Haar space. -/
def matrixCircleToSegmentHaarOperator {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0 < (conj n*u).re)
    (α : AddCircle (2*Real.pi)) (hα : circleRadialPoint 1 α = n) (L : ℝ) :
    MatrixCircleL2 ι (2*Real.pi) →L[ℂ] (ι → ι → FiniteCircleChartL2) :=
  finiteContourMatrixTransfer (circleToSegmentHaarOperator hR hn hu ha α hα L)

/-- Matrix circle-target interaction with the actual normalized-Haar space. -/
def matrixSegmentToCircleHaarOperator {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0 < (conj n*u).re)
    (α : AddCircle (2*Real.pi)) (hα : circleRadialPoint 1 α = n) (L : ℝ) :
    (ι → ι → FiniteCircleChartL2) →L[ℂ] MatrixCircleL2 ι (2*Real.pi) :=
  finiteContourMatrixTransfer (segmentToCircleHaarOperator hR hn hu ha α hα L)

theorem norm_matrixCircleToSegmentHaarOperator_le {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0 < (conj n*u).re)
    (α : AddCircle (2*Real.pi)) (hα : circleRadialPoint 1 α = n) (L : ℝ) :
    ‖matrixCircleToSegmentHaarOperator (ι := ι) hR hn hu ha α hα L‖ ≤
      8*(R/(2*Real.pi*circleSegmentSeparationConstant R n u))*Real.sqrt (2*Real.pi) :=
  (norm_finiteContourMatrixTransfer_le _).trans (norm_circleToSegmentHaarOperator_le hR hn hu ha α hα L)

theorem norm_matrixSegmentToCircleHaarOperator_le {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0 < (conj n*u).re)
    (α : AddCircle (2*Real.pi)) (hα : circleRadialPoint 1 α = n) (L : ℝ) :
    ‖matrixSegmentToCircleHaarOperator (ι := ι) hR hn hu ha α hα L‖ ≤
      8*(1/(2*Real.pi*circleSegmentSeparationConstant R n u)) :=
  (norm_finiteContourMatrixTransfer_le _).trans (norm_segmentToCircleHaarOperator_le hR hn hu ha α hα L)

end Matrix

/-- A finite collection of actual circle–segment blocks assembles into a
bounded off-diagonal contour operator on the circle and segment density spaces. -/
def finiteCircleSegmentOffDiagonalOperator {κ E F : Type*} [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : κ → E →L[ℂ] F) (B : κ → F →L[ℂ] E) :
    (E × (κ → F)) →L[ℂ] (E × (κ → F)) :=
  let fst := ContinuousLinearMap.fst ℂ E (κ → F)
  let snd := ContinuousLinearMap.snd ℂ E (κ → F)
  (∑ k, (B k).comp ((ContinuousLinearMap.proj k).comp snd)).prod
    (ContinuousLinearMap.pi fun k => (A k).comp fst)

/-- Exact block action: all incoming segments sum on the circle, and the
circle source supplies each outgoing segment component. -/
theorem finiteCircleSegmentOffDiagonalOperator_apply {κ E F : Type*} [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : κ → E →L[ℂ] F) (B : κ → F →L[ℂ] E) (f : E) (g : κ → F) :
    finiteCircleSegmentOffDiagonalOperator A B (f,g) = (∑ k, B k (g k), fun k => A k f) := by
  apply Prod.ext
  · change (∑ k, (B k).comp ((ContinuousLinearMap.proj k).comp
      (ContinuousLinearMap.snd ℂ E (κ → F)))) (f,g) = _
    simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rfl
  · rfl

/-- Explicit finite bound for any collection of actual contour blocks. -/
theorem norm_finiteCircleSegmentOffDiagonalOperator_le {κ E F : Type*} [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : κ → E →L[ℂ] F) (B : κ → F →L[ℂ] E) :
    ‖finiteCircleSegmentOffDiagonalOperator A B‖ ≤ (∑ k, ‖A k‖) + (∑ k, ‖B k‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  rintro ⟨f,g⟩
  rw [finiteCircleSegmentOffDiagonalOperator_apply, Prod.norm_def]
  have hf : ‖f‖ ≤ ‖(f,g)‖ := norm_fst_le (f,g)
  have hg : ‖g‖ ≤ ‖(f,g)‖ := norm_snd_le (f,g)
  have hA0 : 0 ≤ ∑ k, ‖A k‖ := Finset.sum_nonneg (fun k _ => norm_nonneg _)
  have hB0 : 0 ≤ ∑ k, ‖B k‖ := Finset.sum_nonneg (fun k _ => norm_nonneg _)
  apply max_le
  · calc
      _ ≤ ∑ k, ‖B k (g k)‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖B k‖ * ‖(f,g)‖ := by
        apply Finset.sum_le_sum
        intro k _
        exact ((B k).le_opNorm (g k)).trans (mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm g k).trans hg) (norm_nonneg _))
      _ = (∑ k, ‖B k‖) * ‖(f,g)‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA0) (norm_nonneg _)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    have hk : ‖A k‖ ≤ ∑ l, ‖A l‖ := Finset.single_le_sum (fun l _ => norm_nonneg _) (Finset.mem_univ k)
    exact ((A k).le_opNorm f).trans (mul_le_mul (hk.trans (le_add_of_nonneg_right hB0)) hf
      (norm_nonneg _) (by positivity))

end PainleveOrthogonalSymplectic
