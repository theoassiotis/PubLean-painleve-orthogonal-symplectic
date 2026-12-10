module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Turn the paper's uniform-in-time moment estimates into genuine
`Lp` derivatives with values in continuous functions on the last unit interval. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace SineBetaBKT.FlowContinuousPathLp

/-- Continuous functions on the elapsed unit interval, with the supremum norm. -/
abbrev UnitPath := C(Icc (0 : ℝ≥0) 1, ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem exists_unitPathVersion (X : ℝ≥0 → Ω → ℝ)
    (hXm : ∀ t, Measurable (X t)) (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w)) :
    ∃ U : Ω → UnitPath, Measurable U ∧ ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) 1, U w t = X t w := by
  obtain ⟨s, hs, hm, hcont⟩ := hXc.exists_measurable_mem
  classical
  let U : Ω → UnitPath := fun w =>
    if hw : w ∈ s then ⟨fun t => X t w, (hcont w hw).comp continuous_subtype_val⟩ else 0
  refine ⟨U, ContinuousMap.measurable_iff_eval.2 (fun t => ?_), ?_⟩
  · have he : (fun w => U w t) = s.piecewise (X t) (fun _ => 0) := by
      funext w
      by_cases hw : w ∈ s <;> simp [U, hw, piecewise]
    rw [he]
    exact (hXm t).piecewise hm measurable_const
  · filter_upwards [hs] with w hw
    intro t
    simp [U, hw]

/-- A measurable continuous-path representative of an a.e. continuous process. -/
def unitPathVersion (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w)) : Ω → UnitPath :=
  (exists_unitPathVersion X hXm hXc).choose

theorem unitPathVersion_measurable (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w)) : Measurable (unitPathVersion X hXm hXc) :=
  (exists_unitPathVersion X hXm hXc).choose_spec.1

theorem unitPathVersion_ae_eq (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w)) :
    ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) 1, unitPathVersion X hXm hXc w t = X t w :=
  (exists_unitPathVersion X hXm hXc).choose_spec.2

/-- An integrable scalar envelope on the whole interval supplies path-valued
`MemLp`. This accepts the continuous martingale maximal estimates directly. -/
theorem unitPathVersion_memLp_of_envelope (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w)) {p : ℝ≥0∞} {S : Ω → ℝ}
    (hS : MemLp S p P) (hcap : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ 1 → ‖X t w‖ ≤ S w) :
    MemLp (unitPathVersion X hXm hXc) p P := by
  apply hS.mono' (unitPathVersion_measurable X hXm hXc).aestronglyMeasurable
  filter_upwards [unitPathVersion_ae_eq X hXm hXc, hcap] with w hw hcw
  have hs := (norm_nonneg _).trans (hcw 0 zero_le_one)
  apply (ContinuousMap.norm_le _ hs).2
  intro t
  rw [hw t]
  exact hcw t t.property.2

private theorem lpNorm_two_eq_sqrt {S : Ω → ℝ} (hm : AEStronglyMeasurable S P) :
    lpNorm S 2 P = Real.sqrt (∫ w, S w ^ 2 ∂P) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm, Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- A quadratic expectation bound for the uniform quotient error proves a
genuine derivative in `L²` of continuous paths. -/
theorem hasDerivAt_of_quadratic_path_error
    (F : ℝ → Ω → UnitPath) (V : Ω → UnitPath)
    (hF : ∀ s, MemLp (F s) 2 P) (hV : MemLp V 2 P) (C : ℝ) (hC : 0 ≤ C)
    (herror : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∃ S : Ω → ℝ, MemLp S 2 P ∧
      (∫ w, S w ^ 2 ∂P) ≤ C * δ ^ 2 ∧
      ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) 1,
        ‖δ⁻¹ * (F δ w t - F 0 w t) - V w t‖ ≤ S w) :
    HasDerivAt (fun s => (hF s).toLp (F s)) (hV.toLp V) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  simp only [zero_add]
  have he : ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
      ‖δ⁻¹ • ((hF δ).toLp (F δ) - (hF 0).toLp (F 0)) - hV.toLp V‖ ≤ Real.sqrt C * |δ| := by
    filter_upwards [herror] with δ hδ
    obtain ⟨S, hS, hSi, hdom⟩ := hδ
    let D := (hF δ).toLp (F δ) - (hF 0).toLp (F 0)
    let E := δ⁻¹ • D - hV.toLp V
    have ha : ∀ᵐ w ∂P, ‖E w‖ ≤ S w := by
      filter_upwards [hdom, Lp.coeFn_sub ((hF δ).toLp (F δ)) ((hF 0).toLp (F 0)), Lp.coeFn_smul δ⁻¹ D,
        Lp.coeFn_sub (δ⁻¹ • D) (hV.toLp V), MemLp.coeFn_toLp (hF δ), MemLp.coeFn_toLp (hF 0),
        MemLp.coeFn_toLp hV] with w hd hD hmul hE hδ' h₀ hV'
      have hs : 0 ≤ S w := (norm_nonneg _).trans (hd ⟨0, by simp⟩)
      apply (ContinuousMap.norm_le _ hs).2
      intro t
      change ‖((δ⁻¹ • D - hV.toLp V : Lp UnitPath 2 P) w) t‖ ≤ S w
      rw [hE]
      change ‖((δ⁻¹ • D : Lp UnitPath 2 P) w) t - ((hV.toLp V) w) t‖ ≤ S w
      rw [hmul, hV']
      change ‖δ⁻¹ * D w t - V w t‖ ≤ S w
      rw [show D w = ((hF δ).toLp (F δ)) w - ((hF 0).toLp (F 0)) w from hD, hδ', h₀]
      exact hd t
    change ‖E‖ ≤ Real.sqrt C * |δ|
    rw [Lp.norm_def]
    have hle := eLpNorm_mono_ae_real (p := (2 : ℝ≥0∞)) (Lp.aestronglyMeasurable E) ha
    calc
      _ ≤ (eLpNorm S 2 P).toReal := ENNReal.toReal_mono hS.eLpNorm_ne_top hle
      _ = Real.sqrt (∫ w, S w ^ 2 ∂P) := by
        rw [toReal_eLpNorm, lpNorm_two_eq_sqrt hS.aestronglyMeasurable]
      _ ≤ Real.sqrt C * |δ| := by
        rw [← Real.sqrt_sq_eq_abs δ, ← Real.sqrt_mul hC]
        exact Real.sqrt_le_sqrt hSi
  have hzero : Tendsto (fun δ : ℝ => Real.sqrt C * |δ|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => Real.sqrt C * |δ|) := continuous_const.mul continuous_abs
    have hfull : Tendsto (fun δ : ℝ => Real.sqrt C * |δ|) (𝓝 0) (𝓝 (Real.sqrt C * |(0 : ℝ)|)) :=
      hc.continuousAt
    rw [abs_zero, mul_zero] at hfull
    exact hfull.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => norm_nonneg _) he

end SineBetaBKT.FlowContinuousPathLp
