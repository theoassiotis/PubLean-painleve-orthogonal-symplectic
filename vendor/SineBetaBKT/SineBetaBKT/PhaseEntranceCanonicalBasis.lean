module

public import SineBetaBKT.PhaseEntranceComplexBrownian

/-! A fixed supported canonical driver basis for any real restart time. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open MatrixBougerol.RelativeNullAugmentation

namespace SineBetaBKT.PhaseEntranceFuture

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}

/-- The source drivers and past in elapsed time, with the actual entire
canonical future independent of each past-measurable random variable. -/
structure RecenteredFuture (W : ℝ → Ω → ℂ) (s : ℝ) where
  basis : CanonicalFutureBasis (P := P) (μ := μ)
  filtration_eq : ∀ t, basis.filtration t = relativeCompletion μ (incrementPast W (s+(t:ℝ)))
  coords : ∀ᵐ w ∂μ, ∀ t, (recentered W s t w).re = basis.drivers 0 t w ∧
    (recentered W s t w).im = basis.drivers 1 t w
  initial_independent : ∀ {A : Type} [MeasurableSpace A] (Y : Ω → A),
    Measurable[relativeCompletion μ (incrementPast W s)] Y →
    IndepFun Y basis.path μ

omit [IsProbabilityMeasure μ] in
/-- A single future complex increment is a measurable coordinate of the
entire recentered future. -/
theorem indep_increment_of_future (W : ℝ → Ω → ℂ) {u v : ℝ} (huv : u ≤ v)
    (h : Indep (MeasurableSpace.comap (fun w t => recentered W u t w) inferInstance)
      (incrementPast W u) μ) :
    Indep (MeasurableSpace.comap (fun w => W v w-W u w) (borel ℂ)) (incrementPast W u) μ := by
  let T := (v-u).toNNReal
  have ht : u+(T:ℝ) = v := by
    dsimp only [T]
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr huv)]
    ring
  have he : (fun w => W v w-W u w) = (fun w => recentered W u T w) := by
    funext w
    rw [recentered, ht]
  rw [he]
  exact indep_of_indep_of_le_left h ((measurable_pi_apply T).comp
    (comap_measurable (fun w t => recentered W u t w))).comap_le

/-- Recenter a standard complex Brownian source at an arbitrary real time. -/
def canonicalRecenteredFuture
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    (W : ℝ → Ω → ℂ) (hW : ∀ u, Measurable (W u))
    (hWc : ∀ᵐ w ∂μ, Continuous (fun u => W u w))
    (hpair : ∀ u, IsPreBrownianReal (fun t w => (recentered W u t w).re) μ ∧
      IsPreBrownianReal (fun t w => (recentered W u t w).im) μ ∧
      IndepFun (fun w t => (recentered W u t w).re) (fun w t => (recentered W u t w).im) μ)
    (s : ℝ) : RecenteredFuture (P := P) (μ := μ) W s := by
  classical
  let p := (exists_recenteredPairVersion W hW hWc s).choose
  obtain ⟨hm, hp⟩ := (exists_recenteredPairVersion W hW hWc s).choose_spec
  have hmR (t : ℝ≥0) : Measurable (fun w => (recentered W s t w).re) :=
    Complex.continuous_re.measurable.comp ((hW _).sub (hW _))
  have hmI (t : ℝ≥0) : Measurable (fun w => (recentered W s t w).im) :=
    Complex.continuous_im.measurable.comp ((hW _).sub (hW _))
  have hval : (fun w => (p w).val) =ᵐ[μ]
      (fun w => ((fun t => (recentered W s t w).re),(fun t => (recentered W s t w).im))) := by
    filter_upwards [hp] with w hw
    exact Prod.ext (funext fun t => congrArg Prod.fst (hw t))
      (funext fun t => congrArg Prod.snd (hw t))
  obtain ⟨hprob,hB',hC',hBC'⟩ := continuous_pair_law_of_version (hpair s).1
    (hpair s).2.1 hmR hmI (hpair s).2.2 p hm hval
  let _ : IsProbabilityMeasure (μ.map p) := hprob
  have hP : μ.map p = P :=
    canonicalPairLaw_unique _ _ hB'.toIsPreBrownianReal hC'.toIsPreBrownianReal
      hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC' hBC
  have hfuture u := recentered_indep_incrementPast W hW (fun t => (hpair t).1)
    (fun t => (hpair t).2.1) (fun t => (hpair t).2.2) u
  let F := canonicalFutureBasisOfPairVersion W hW s p hm hP hp
    (fun u _ huv => indep_increment_of_future W huv (hfuture u))
  refine ⟨F,fun _ => rfl,?_,?_⟩
  · filter_upwards [hp] with w hw
    intro t
    have h := driver_eq_of_coordinate_eq _ _ _ (hw t)
    exact ⟨h.1.symm,h.2.symm⟩
  · intro A _ Y hY
    exact indepFun_initial_recenteredPairVersion W s p hm hp (hfuture s) Y hY

end SineBetaBKT.PhaseEntranceFuture
