module

public import SineBetaBKT.PhaseSampleJets
public import SineBetaBKT.FlowLpFTC

/-! The sample FTC of Lemma 3.1 in the continuous-path supremum norm.
One common measurable full set gives genuine path-valued functions at all
tilts and all jet orders. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open SineBetaBKT.PhaseSampleJets SineBetaBKT.FlowContinuousPathLp

namespace SineBetaBKT.PhaseJetPathCalculus

/-- A jointly continuous time-coordinate derivative is a derivative in the
supremum norm on the whole compact time interval. -/
theorem hasDerivAt_unitPath (F D : ℝ → UnitPath)
    (hD : Continuous (Function.uncurry fun l t => D l t))
    (hd : ∀ l t, HasDerivAt (fun s => F s t) (D l t) l) (l : ℝ) :
    HasDerivAt F (D l) l := by
  have hDc := ContinuousMap.continuous_of_continuous_uncurry D hD
  have he : F = fun s => F l + ∫ u in l..s, D u := by
    funext s
    ext t
    have hi := (ContinuousMap.evalCLM ℝ t).intervalIntegral_comp_comm
      (hDc.intervalIntegrable (μ := volume) l s)
    change F s t = F l t + (∫ u in l..s, D u) t
    rw [← show (∫ u in l..s, D u t) = (∫ u in l..s, D u) t from hi]
    have hdt : Continuous (fun u => D u t) := (ContinuousMap.evalCLM ℝ t).continuous.comp hDc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u t) (hdt.intervalIntegrable _ _)]
    abel
  refine (HasDerivAt.const_add (F l) (intervalIntegral.integral_hasDerivAt_right
      (hDc.intervalIntegrable l l) hDc.aestronglyMeasurable.stronglyMeasurableAtFilter
      hDc.continuousAt)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun s => congrFun he s

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Package the sample jets using a single measurable full set across the
entire tilt variable. This makes the pointwise parameter identities valid
for the path-valued representatives themselves. -/
theorem exists_smoothUnitPathJets
    (α : ℝ → ℝ≥0 → Ω → ℝ)
    (hM : ∀ n l t, Measurable (parameterJets α n l t))
    (hS : HasSmoothSampleParameters P α) :
    ∃ J : ℕ → ℝ → Ω → UnitPath,
      (∀ n l, Measurable (J n l)) ∧
      (∀ᵐ w ∂P, ∀ n l t, J n l w t = parameterJets α n l t.val w) ∧
      (∀ᵐ w ∂P, ∀ n l, HasDerivAt (fun s => J n s w) (J (n+1) l w) l) ∧
      (∀ᵐ w ∂P, ∀ n, Continuous (fun l => J n l w)) := by
  obtain ⟨S, hSa, hSm, hgood⟩ :=
    ((parameterJets_jointContinuous hS).and (ae_all_iff.mpr (parameterJets_isParameterDerivative hS))).exists_measurable_mem
  classical
  let J : ℕ → ℝ → Ω → UnitPath := fun n l w =>
    if hw : w ∈ S then
      ⟨fun t => parameterJets α n l t.val w,
        (hgood w hw).1 n |>.comp (continuous_const.prodMk continuous_subtype_val)⟩
    else 0
  have heval (n : ℕ) (l : ℝ) (w : Ω) (hw : w ∈ S) (t : Icc (0 : ℝ≥0) 1) :
      J n l w t = parameterJets α n l t.val w := by
    simp [J, hw]
  have hSae : ∀ᵐ w ∂P, w ∈ S := hSa
  refine ⟨J, ?_, hSae.mono fun w hw n l t => heval n l w hw t, ?_, ?_⟩
  · intro n l
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have he : (fun w => J n l w t) = S.piecewise (parameterJets α n l t.val) (fun _ => 0) := by
      funext w
      by_cases hw : w ∈ S <;> simp [J, hw, piecewise]
    rw [he]
    exact (hM n l t.val).piecewise hSm measurable_const
  · filter_upwards [hSa] with w hw
    intro n l
    refine hasDerivAt_unitPath (fun s => J n s w) (fun s => J (n+1) s w) ?_ ?_ l
    · simp only [Function.uncurry_def, heval _ _ _ hw]
      exact ((hgood w hw).1 (n+1)).comp
        (f := fun p : ℝ × Icc (0 : ℝ≥0) 1 => (p.1, p.2.val))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    · intro s t
      simpa only [heval _ _ _ hw] using ((hgood w hw).2 n).1 s t.val
  · filter_upwards [hSa] with w hw
    intro n
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [Function.uncurry_def, heval _ _ _ hw]
    exact ((hgood w hw).1 n).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))

end SineBetaBKT.PhaseJetPathCalculus
