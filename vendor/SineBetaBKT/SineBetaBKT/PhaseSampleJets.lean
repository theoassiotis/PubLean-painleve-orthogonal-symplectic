module

public import SineBetaBKT.ItoParameterDifferentiation
public import SineBetaBKT.PhaseHigherVariation
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Adapted versions of the jets of a parameter-smooth sample flow. The
fixed deterministic quotient limits are taken in the original filtration. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators ContDiff
open SineBetaBKT.ItoParameterDifferentiation SineBetaBKT.GaussianIBP

namespace SineBetaBKT.PhaseSampleJets

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The joint samplewise regularity of the smooth phase version. It makes no
moment or stochastic differentiation assertion. -/
def HasSmoothSampleParameters (P : Measure Ω) (α : ℝ → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ w ∂P, (∀ t, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun l => α l t w)) ∧
    ∀ n, Continuous (fun p : ℝ × ℝ≥0 => iteratedDeriv n (fun l => α l p.2 w) p.1)

/-- Adapted representatives obtained by countable difference-quotient limits. -/
def parameterJets (α : ℝ → ℝ≥0 → Ω → ℝ) : ℕ → ℝ → ℝ≥0 → Ω → ℝ
  | 0 => α
  | n+1 => fun l t w => limUnder atTop (fun k => quotient (parameterJets α n) l (differenceStep k) t w)

theorem parameterJets_adapted (α : ℝ → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (ha : ∀ l, StronglyAdapted ℱ (α l)) : ∀ n l, StronglyAdapted ℱ (parameterJets α n l) := by
  intro n
  induction n with
  | zero => exact ha
  | succ n ih =>
    intro l t
    let : MeasurableSpace Ω := ℱ t
    change StronglyMeasurable (fun w => limUnder atTop (fun k => quotient (parameterJets α n) l (differenceStep k) t w))
    exact StronglyMeasurable.limUnder (fun k => ((ih (l+differenceStep k) t).sub (ih l t)).const_mul _)

private theorem hasDerivAt_sample_iterated {f : ℝ → ℝ} (h : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (n : ℕ) (l : ℝ) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f l) l := by
  rw [iteratedDeriv_succ]
  have hn : (n : ℕ∞ω) < ↑(⊤ : ℕ∞) := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)
  exact (h.differentiable_iteratedDeriv n hn l).hasDerivAt

/-- Agreement with every classical samplewise derivative on one event. -/
theorem parameterJets_ae_eq_iterated {α : ℝ → ℝ≥0 → Ω → ℝ} (h : HasSmoothSampleParameters P α) :
    ∀ᵐ w ∂P, ∀ n l t, parameterJets α n l t w = iteratedDeriv n (fun s => α s t w) l := by
  apply h.mono
  intro w hw n
  induction n with
  | zero => intro l t; rfl
  | succ n ih =>
    intro l t
    have hlim := (hasDerivAt_sample_iterated (hw.1 t) n l).tendsto_slope_zero.comp tendsto_differenceStep
    have he : (fun k => quotient (parameterJets α n) l (differenceStep k) t w) =
        fun k => (differenceStep k)⁻¹ •
          (iteratedDeriv n (fun s => α s t w) (l+differenceStep k) - iteratedDeriv n (fun s => α s t w) l) := by
      funext k
      simp only [quotient, ih, smul_eq_mul]
    change limUnder atTop (fun k => quotient (parameterJets α n) l (differenceStep k) t w) = _
    rw [he]
    exact hlim.limUnder_eq

theorem parameterJets_jointContinuous {α : ℝ → ℝ≥0 → Ω → ℝ} (h : HasSmoothSampleParameters P α) :
    ∀ᵐ w ∂P, ∀ n, Continuous (fun p : ℝ × ℝ≥0 => parameterJets α n p.1 p.2 w) := by
  filter_upwards [h, parameterJets_ae_eq_iterated h] with w hw he n
  simpa only [he] using hw.2 n

theorem parameterJets_continuous {α : ℝ → ℝ≥0 → Ω → ℝ} (h : HasSmoothSampleParameters P α) (n : ℕ) (l : ℝ) :
    ∀ᵐ w ∂P, Continuous (fun t => parameterJets α n l t w) :=
  (parameterJets_jointContinuous h).mono fun _ hw => (hw n).comp (continuous_const.prodMk continuous_id)

theorem parameterJets_isParameterDerivative {α : ℝ → ℝ≥0 → Ω → ℝ}
    (h : HasSmoothSampleParameters P α) (n : ℕ) :
    IsParameterDerivative P (parameterJets α n) (parameterJets α (n+1)) := by
  filter_upwards [h, parameterJets_ae_eq_iterated h, parameterJets_jointContinuous h] with w hw he hc
  refine ⟨fun l t => ?_, hc _⟩
  simpa only [he] using hasDerivAt_sample_iterated (hw.1 t) n l

/-- A constant initial state has zero positive-order parameter jets. The
separate initial equalities become simultaneous by sample continuity. -/
theorem parameterJets_ae_initial_succ {α : ℝ → ℝ≥0 → Ω → ℝ}
    (h : HasSmoothSampleParameters P α) (θ : ℝ) (h0 : ∀ l, α l 0 =ᵐ[P] fun _ => θ) :
    ∀ᵐ w ∂P, ∀ n l, parameterJets α (n+1) l 0 w = 0 := by
  let s := TopologicalSpace.denseSeq ℝ
  filter_upwards [h, parameterJets_ae_eq_iterated h, ae_all_iff.mpr (fun n : ℕ => h0 (s n))] with w hw hj hinit
  have hc : Continuous (fun l => α l 0 w) := (hw.1 0).continuous
  have hs : (fun l => α l 0 w) = fun _ => θ := by
    funext l
    exact (TopologicalSpace.denseRange_denseSeq ℝ).induction_on (p := fun l => α l 0 w = θ) l
      (isClosed_eq hc continuous_const) hinit
  intro n l
  rw [hj, hs, iteratedDeriv_const]
  simp

end SineBetaBKT.PhaseSampleJets
