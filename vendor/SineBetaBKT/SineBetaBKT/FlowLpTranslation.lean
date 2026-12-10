module

public import SineBetaBKT.CanonicalPhaseFamily
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Quantitative Cameron–Martin pullback and Lp differentiation transport.
No functional is assumed to be an actual phase derivative. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SineBetaBKT.FlowLpTranslation
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

/-- Exact second moment of the standard Gaussian translation density. -/
theorem gaussianTilt_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ) (eta : ℝ) :
    Integrable (fun ω => gaussianTilt eta (Z ω) ^ 2) μ ∧
      (∫ ω, gaussianTilt eta (Z ω) ^ 2 ∂μ) = Real.exp (eta ^ 2) := by
  have hi := hZ.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * eta))
  have he : (fun ω => gaussianTilt eta (Z ω) ^ 2) =
      fun ω => Real.exp (-(eta ^ 2)) * Real.exp ((2 * eta) * Z ω) := by
    funext ω
    rw [gaussianTilt, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  change Real.exp (-(eta ^ 2)) * mgf Z μ (2 * eta) = _
  rw [mgf_gaussianReal hZ]
  simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
  rw [← Real.exp_add]
  congr 1
  ring

private lemma gaussianTilt_lintegral_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ) (eta : ℝ) :
    (∫⁻ ω, (ENNReal.ofReal (gaussianTilt eta (Z ω))) ^ (2 : ℝ) ∂μ) =
      ENNReal.ofReal (Real.exp (eta ^ 2)) := by
  have h := gaussianTilt_integral_sq hZ eta
  rw [← h.2, ofReal_integral_eq_lintegral_ofReal h.1
    (Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1
  funext ω
  simp only [ENNReal.rpow_two, pow_two, ENNReal.ofReal_mul (Real.exp_nonneg _), gaussianTilt]

/-- Quantitative Cameron–Martin pullback at every positive finite exponent.
The endpoint has its genuine standard Gaussian law and the map has its exact
Gaussian tilt law. -/
theorem eLpNorm_pullback_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (tau : Ω → Ω) (hTau : Measurable tau)
    (Z : Ω → ℝ) (hZm : Measurable Z) (hZ : HasLaw Z (gaussianReal 0 1) μ)
    (eta : ℝ)
    (hmap : μ.map tau = μ.withDensity (fun ω => ENNReal.ofReal (gaussianTilt eta (Z ω))))
    (r : ℝ≥0) (hr : 0 < r) (f : Ω → ℝ) (hf : Measurable f) :
    eLpNorm (f ∘ tau) (r : ℝ≥0∞) μ ≤
      ENNReal.ofReal (Real.exp (eta ^ 2 / (2 * (r : ℝ)))) *
        eLpNorm f ((2 * r : ℝ≥0) : ℝ≥0∞) μ := by
  have hrR : (0 : ℝ) < r := hr
  have hdm : Measurable (fun ω => ENNReal.ofReal (gaussianTilt eta (Z ω))) :=
    ((measurable_gaussianTilt eta).comp hZm).ennreal_ofReal
  have hchange : (∫⁻ ω, ‖(f ∘ tau) ω‖ₑ ^ (r : ℝ) ∂μ) =
      ∫⁻ ω, ‖f ω‖ₑ ^ (r : ℝ) * ENNReal.ofReal (gaussianTilt eta (Z ω)) ∂μ := by
    change (∫⁻ ω, ‖f (tau ω)‖ₑ ^ (r : ℝ) ∂μ) = _
    rw [← lintegral_map (hf.enorm.pow_const (r : ℝ)) hTau, hmap,
      lintegral_withDensity_eq_lintegral_mul μ hdm (hf.enorm.pow_const (r : ℝ))]
    apply lintegral_congr
    intro ω
    exact mul_comm _ _
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (show (2 : ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (hf.enorm.pow_const (r : ℝ)).aemeasurable hdm.aemeasurable
  have hpow : (fun ω => (‖f ω‖ₑ ^ (r : ℝ)) ^ (2 : ℝ)) =
      fun ω => ‖f ω‖ₑ ^ ((2 * r : ℝ≥0) : ℝ) := by
    funext ω
    rw [← ENNReal.rpow_mul]
    congr 1
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    ring
  rw [hpow, gaussianTilt_lintegral_sq hZ eta] at hholder
  simp only [Pi.mul_apply] at hholder
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) (by finiteness) (hf.comp hTau).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) (by finiteness) hf.aestronglyMeasurable]
  simp only [ENNReal.coe_toReal] at *
  rw [hchange]
  have hb := ENNReal.rpow_le_rpow hholder (show 0 ≤ 1 / (r : ℝ) by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hb
  have he : (1 / (2 : ℝ)) * (1 / (r : ℝ)) = 1 / ((2 * r : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    field_simp
  rw [he] at hb
  have hExp : ENNReal.ofReal (Real.exp (eta ^ 2)) ^ (1 / ((2 * r : ℝ≥0) : ℝ)) =
      ENNReal.ofReal (Real.exp (eta ^ 2 / (2 * (r : ℝ)))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by positivity)]
    congr 1
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    ring
  rw [hExp] at hb
  exact hb.trans_eq (mul_comm _ _)

/-- The quantitative pullback improves the required input exponent from 2r
to r, and in particular preserves finite Lp membership at the target. -/
theorem memLp_pullback
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (tau : Ω → Ω) (hTau : Measurable tau)
    (Z : Ω → ℝ) (hZm : Measurable Z) (hZ : HasLaw Z (gaussianReal 0 1) μ)
    (eta : ℝ)
    (hmap : μ.map tau = μ.withDensity (fun ω => ENNReal.ofReal (gaussianTilt eta (Z ω))))
    (r : ℝ≥0) (hr : 0 < r) (f : Ω → ℝ) (hfm : Measurable f)
    (hf : MemLp f ((2 * r : ℝ≥0) : ℝ≥0∞) μ) :
    MemLp (f ∘ tau) (r : ℝ≥0∞) μ := by
  exact (eLpNorm_pullback_le tau hTau Z hZm hZ eta hmap r hr f hfm).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-- Real-valued form of the exact Step 3 pullback estimate. -/
theorem lpNorm_pullback_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (tau : Ω → Ω) (hTau : Measurable tau)
    (Z : Ω → ℝ) (hZm : Measurable Z) (hZ : HasLaw Z (gaussianReal 0 1) μ)
    (eta : ℝ)
    (hmap : μ.map tau = μ.withDensity (fun ω => ENNReal.ofReal (gaussianTilt eta (Z ω))))
    (r : ℝ≥0) (hr : 0 < r) (f : Ω → ℝ) (hfm : Measurable f)
    (hf : MemLp f ((2 * r : ℝ≥0) : ℝ≥0∞) μ) :
    lpNorm (f ∘ tau) (r : ℝ≥0∞) μ ≤
      Real.exp (eta ^ 2 / (2 * (r : ℝ))) * lpNorm f ((2 * r : ℝ≥0) : ℝ≥0∞) μ := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    (eLpNorm_pullback_le tau hTau Z hZm hZ eta hmap r hr f hfm)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), toReal_eLpNorm] using h

open CappedBrownianShift CanonicalPhaseFamily

/-- The exact L^(2r)→L^r estimate on the checked canonical continuous
Brownian path space, using its proved Cameron–Martin law. -/
theorem canonical_lpNorm_pullback_le
    (ν : Measure ContinuousPairPath) [IsProbabilityMeasure ν]
    (hB : IsBrownianReal continuousFirstDriver ν)
    (hBC : IndepFun (fun w t => continuousFirstDriver t w)
      (fun w t => continuousSecondDriver t w) ν)
    (eta : ℝ) (r : ℝ≥0) (hr : 0 < r)
    (f : ContinuousPairPath → ℝ) (hfm : Measurable f)
    (hf : MemLp f ((2 * r : ℝ≥0) : ℝ≥0∞) ν) :
    lpNorm (f ∘ continuousTau eta) (r : ℝ≥0∞) ν ≤
      Real.exp (eta ^ 2 / (2 * (r : ℝ))) * lpNorm f ((2 * r : ℝ≥0) : ℝ≥0∞) ν :=
  lpNorm_pullback_le (continuousTau eta) (measurable_continuousTau eta)
    endpoint (measurable_continuousFirstDriver 1) (endpoint_hasLaw hB) eta
    (CanonicalPhaseFamily.map_tau_eq_tilt hB hBC eta) r hr f hfm hf

section LinearPullback
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (tau : Ω → Ω) (hTau : Measurable tau)
    (Z : Ω → ℝ) (hZm : Measurable Z) (hZ : HasLaw Z (gaussianReal 0 1) μ)
    (eta : ℝ)
    (hmap : μ.map tau = μ.withDensity (fun ω => ENNReal.ofReal (gaussianTilt eta (Z ω))))
    (r : ℝ≥0) (hr : 0 < r)

/-- Pullback on actual Lp classes, with the source exponent twice the target. -/
def pullbackLp (f : Lp ℝ ((2 * r : ℝ≥0) : ℝ≥0∞) μ) : Lp ℝ (r : ℝ≥0∞) μ :=
  (memLp_pullback tau hTau Z hZm hZ eta hmap r hr (f : Ω → ℝ)
    (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).toLp ((f : Ω → ℝ) ∘ tau)

lemma coeFn_pullbackLp (f : Lp ℝ ((2 * r : ℝ≥0) : ℝ≥0∞) μ) :
    (pullbackLp tau hTau Z hZm hZ eta hmap r hr f : Ω → ℝ) =ᵐ[μ] (f : Ω → ℝ) ∘ tau :=
  MemLp.coeFn_toLp _

include hTau hmap in
private lemma tau_quasiMeasurePreserving : QuasiMeasurePreserving tau μ μ :=
  ⟨hTau, by rw [hmap]; exact withDensity_absolutelyContinuous _ _⟩

/-- The pullback is genuinely linear on equivalence classes; its null-set
compatibility follows from the exact shifted measure law. -/
def pullbackLinear : Lp ℝ ((2 * r : ℝ≥0) : ℝ≥0∞) μ →ₗ[ℝ] Lp ℝ (r : ℝ≥0∞) μ where
  toFun := pullbackLp tau hTau Z hZm hZ eta hmap r hr
  map_add' f g := by
    apply Lp.ext
    have hq := tau_quasiMeasurePreserving tau hTau Z eta hmap
    filter_upwards [coeFn_pullbackLp tau hTau Z hZm hZ eta hmap r hr (f + g),
      coeFn_pullbackLp tau hTau Z hZm hZ eta hmap r hr f,
      coeFn_pullbackLp tau hTau Z hZm hZ eta hmap r hr g,
      hq.ae_eq_comp (Lp.coeFn_add f g),
      Lp.coeFn_add (pullbackLp tau hTau Z hZm hZ eta hmap r hr f)
        (pullbackLp tau hTau Z hZm hZ eta hmap r hr g)] with ω hfg hf hg hsource htarget
    simp only [Function.comp_apply, Pi.add_apply] at *
    rw [hfg, hsource, htarget, hf, hg]
  map_smul' c f := by
    apply Lp.ext
    have hq := tau_quasiMeasurePreserving tau hTau Z eta hmap
    filter_upwards [coeFn_pullbackLp tau hTau Z hZm hZ eta hmap r hr (c • f),
      coeFn_pullbackLp tau hTau Z hZm hZ eta hmap r hr f,
      hq.ae_eq_comp (Lp.coeFn_smul c f),
      Lp.coeFn_smul c (pullbackLp tau hTau Z hZm hZ eta hmap r hr f)] with ω hcf hf hsource htarget
    simp only [Function.comp_apply, Pi.smul_apply] at *
    simp only [RingHom.id_apply]
    rw [hcf, hsource, htarget, hf]

lemma pullbackLp_norm_le (f : Lp ℝ ((2 * r : ℝ≥0) : ℝ≥0∞) μ) :
    ‖pullbackLp tau hTau Z hZm hZ eta hmap r hr f‖ ≤
      Real.exp (eta ^ 2 / (2 * (r : ℝ))) * ‖f‖ := by
  have he := eLpNorm_congr_ae (p := (r : ℝ≥0∞)) (coeFn_pullbackLp tau hTau Z hZm hZ eta hmap r hr f)
  rw [Lp.norm_def, he]
  exact lpNorm_pullback_le tau hTau Z hZm hZ eta hmap r hr (f : Ω → ℝ)
    (Lp.stronglyMeasurable f).measurable (Lp.memLp f)

end LinearPullback

section BoundedPullback
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (tau : Ω → Ω) (hTau : Measurable tau)
    (Z : Ω → ℝ) (hZm : Measurable Z) (hZ : HasLaw Z (gaussianReal 0 1) μ)
    (eta : ℝ)
    (hmap : μ.map tau = μ.withDensity (fun ω => ENNReal.ofReal (gaussianTilt eta (Z ω))))
    (r : ℝ≥0) [hr : Fact (1 ≤ r)]

lemma exponent_pos : 0 < r := zero_lt_one.trans_le hr.out

local instance : Fact (1 ≤ (r : ℝ≥0∞)) := ⟨by exact_mod_cast hr.out⟩
local instance : Fact (1 ≤ ((2 * r : ℝ≥0) : ℝ≥0∞)) := ⟨by
  have h : (1 : ℝ≥0) ≤ 2 * r := (show (1 : ℝ≥0) ≤ 2 by norm_num).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.out (by norm_num : (0 : ℝ≥0) ≤ 2))
  exact_mod_cast h⟩

/-- The bounded linear Cameron–Martin pullback from L^(2r) to L^r. -/
def pullbackL : Lp ℝ ((2 * r : ℝ≥0) : ℝ≥0∞) μ →L[ℝ] Lp ℝ (r : ℝ≥0∞) μ :=
  (pullbackLinear tau hTau Z hZm hZ eta hmap r (exponent_pos r)).mkContinuous
    (Real.exp (eta ^ 2 / (2 * (r : ℝ))))
    (pullbackLp_norm_le tau hTau Z hZm hZ eta hmap r (exponent_pos r))

lemma norm_pullbackL_le : ‖pullbackL tau hTau Z hZm hZ eta hmap r‖ ≤
    Real.exp (eta ^ 2 / (2 * (r : ℝ))) :=
  (pullbackL tau hTau Z hZm hZ eta hmap r).opNorm_le_bound (Real.exp_nonneg _)
    (pullbackLp_norm_le tau hTau Z hZm hZ eta hmap r (exponent_pos r))

lemma coeFn_pullbackL (f : Lp ℝ ((2 * r : ℝ≥0) : ℝ≥0∞) μ) :
    (pullbackL tau hTau Z hZm hZ eta hmap r f : Ω → ℝ) =ᵐ[μ] (f : Ω → ℝ) ∘ tau :=
  coeFn_pullbackLp tau hTau Z hZm hZ eta hmap r (exponent_pos r) f

/-- A parameter derivative in L^(2r) transports through the actual bounded
linear pullback to a derivative in L^r. -/
theorem hasDerivAt_pullback
    {F : ℝ → Lp ℝ ((2 * r : ℝ≥0) : ℝ≥0∞) μ}
    {F' : Lp ℝ ((2 * r : ℝ≥0) : ℝ≥0∞) μ} {ell : ℝ}
    (hF : HasDerivAt F F' ell) :
    HasDerivAt (fun s => pullbackL tau hTau Z hZm hZ eta hmap r (F s))
      (pullbackL tau hTau Z hZm hZ eta hmap r F') ell :=
  (pullbackL tau hTau Z hZm hZ eta hmap r).hasFDerivAt.comp_hasDerivAt ell hF

end BoundedPullback

/-- Explicit quantitative transport for the real-valued difference-quotient
error used in Step 3. -/
theorem lpNorm_quotient_error_pullback_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (tau : Ω → Ω) (hTau : Measurable tau)
    (Z : Ω → ℝ) (hZm : Measurable Z) (hZ : HasLaw Z (gaussianReal 0 1) μ)
    (eta : ℝ)
    (hmap : μ.map tau = μ.withDensity (fun ω => ENNReal.ofReal (gaussianTilt eta (Z ω))))
    (r : ℝ≥0) (hr : 0 < r) (F : ℝ → Ω → ℝ) (D : Ω → ℝ) (ell h : ℝ)
    (hm : Measurable (fun ω => h⁻¹ * (F (ell + h) ω - F ell ω) - D ω))
    (hLp : MemLp (fun ω => h⁻¹ * (F (ell + h) ω - F ell ω) - D ω)
      ((2 * r : ℝ≥0) : ℝ≥0∞) μ) :
    lpNorm (fun ω => h⁻¹ * (F (ell + h) (tau ω) - F ell (tau ω)) - D (tau ω)) (r : ℝ≥0∞) μ ≤
      Real.exp (eta ^ 2 / (2 * (r : ℝ))) *
        lpNorm (fun ω => h⁻¹ * (F (ell + h) ω - F ell ω) - D ω)
          ((2 * r : ℝ≥0) : ℝ≥0∞) μ :=
  lpNorm_pullback_le tau hTau Z hZm hZ eta hmap r hr _ hm hLp

section CanonicalBoundedPullback
variable (ν : Measure ContinuousPairPath)
    (hB : IsBrownianReal continuousFirstDriver ν)
    (hBC : IndepFun (fun w t => continuousFirstDriver t w)
      (fun w t => continuousSecondDriver t w) ν)
    (eta : ℝ) (r : ℝ≥0) [hr : Fact (1 ≤ r)]

local instance : Fact (1 ≤ (r : ℝ≥0∞)) := ⟨by exact_mod_cast hr.out⟩
local instance : Fact (1 ≤ ((2 * r : ℝ≥0) : ℝ≥0∞)) := ⟨by
  have h : (1 : ℝ≥0) ≤ 2 * r := (show (1 : ℝ≥0) ≤ 2 by norm_num).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.out (by norm_num : (0 : ℝ≥0) ≤ 2))
  exact_mod_cast h⟩

/-- Actual canonical Cameron–Martin pullback as a bounded linear map. -/
def canonicalPullbackL : Lp ℝ ((2 * r : ℝ≥0) : ℝ≥0∞) ν →L[ℝ] Lp ℝ (r : ℝ≥0∞) ν :=
  pullbackL (continuousTau eta) (measurable_continuousTau eta)
    endpoint (measurable_continuousFirstDriver 1) (endpoint_hasLaw hB) eta
    (CanonicalPhaseFamily.map_tau_eq_tilt hB hBC eta) r

/-- The actual canonical map transports an L^(2r) parameter derivative to
L^r, with no assumption identifying this derivative with a phase variation. -/
theorem hasDerivAt_canonicalPullback
    {F : ℝ → Lp ℝ ((2 * r : ℝ≥0) : ℝ≥0∞) ν}
    {F' : Lp ℝ ((2 * r : ℝ≥0) : ℝ≥0∞) ν} {ell : ℝ}
    (hF : HasDerivAt F F' ell) :
    HasDerivAt (fun s => canonicalPullbackL ν hB hBC eta r (F s))
      (canonicalPullbackL ν hB hBC eta r F') ell :=
  (canonicalPullbackL ν hB hBC eta r).hasFDerivAt.comp_hasDerivAt ell hF

end CanonicalBoundedPullback

end SineBetaBKT.FlowLpTranslation
