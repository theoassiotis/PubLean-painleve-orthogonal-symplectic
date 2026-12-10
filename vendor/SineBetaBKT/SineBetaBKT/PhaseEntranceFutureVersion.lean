module

public import SineBetaBKT.PhaseEntranceFuture
public import MatrixBougerol.RelativeNullAugmentation

/-! Source Brownian paths that are only almost surely continuous are packed
on a measurable full event. The finite-window filtration is relatively
completed in the original measurable space so the packed paths are adapted. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open MatrixBougerol.RelativeNullAugmentation

namespace SineBetaBKT.PhaseEntranceFuture

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- One measurable supported path agrees at every elapsed time, almost surely. -/
theorem exists_recenteredPairVersion (W : ℝ → Ω → ℂ) (hW : ∀ t, Measurable (W t))
    (hWc : ∀ᵐ w ∂μ, Continuous (fun t => W t w)) (s : ℝ) :
    ∃ p : Ω → ContinuousPairPath, Measurable p ∧
      ∀ᵐ w ∂μ, ∀ t, continuousPairCoordinate t (p w) =
        ((recentered W s t w).re,(recentered W s t w).im) := by
  classical
  obtain ⟨good, hgood, hm, hcont⟩ := hWc.exists_measurable_mem
  let q : Ω → PairPath := fun w => if w ∈ good then
    ((fun t => (recentered W s t w).re),(fun t => (recentered W s t w).im)) else
    ((fun _ => 0), (fun _ => 0))
  have hq : Measurable q := by
    apply Measurable.ite hm
    · exact (Measurable.of_eval fun t : ℝ≥0 =>
        Complex.continuous_re.measurable.comp ((hW _).sub (hW _))).prodMk
        (Measurable.of_eval fun t : ℝ≥0 => Complex.continuous_im.measurable.comp ((hW _).sub (hW _)))
    · exact measurable_const
  have hqc (w : Ω) : Continuous (q w).1 ∧ Continuous (q w).2 := by
    by_cases hw : w ∈ good
    · have hc : Continuous (fun t => recentered W s t w) :=
        ((hcont w hw).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
      simpa only [q, ite_eq_left hw] using
        ⟨Complex.continuous_re.comp hc, Complex.continuous_im.comp hc⟩
    · simp only [q, ite_eq_right hw]
      exact ⟨continuous_const,continuous_const⟩
  refine ⟨fun w => ⟨q w,hqc w⟩, hq.subtype_mk, ?_⟩
  filter_upwards [hgood] with w hw
  intro t
  simp only [continuousPairCoordinate, pairCoordinate, q, ite_eq_left hw]

theorem driver_eq_of_coordinate_eq (p : ContinuousPairPath) (t : ℝ≥0) (z : ℂ)
    (h : continuousPairCoordinate t p = (z.re,z.im)) :
    continuousDrivers 0 t p = z.re ∧ continuousDrivers 1 t p = z.im := by
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The literal scalar and pair increments remain independent on the
relatively completed filtration after packing the path. -/
def canonicalFutureBasisOfPairVersion {P : Measure ContinuousPairPath}
    (W : ℝ → Ω → ℂ) (hW : ∀ t, Measurable (W t)) (s : ℝ)
    (p : Ω → ContinuousPairPath) (hp : Measurable p)
    (hP : μ.map p = P)
    (hpair : ∀ᵐ w ∂μ, ∀ t, continuousPairCoordinate t (p w) =
      ((recentered W s t w).re,(recentered W s t w).im))
    (hind : ∀ u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun w => W v w-W u w) (borel ℂ)) (incrementPast W u) μ) :
    CanonicalFutureBasis (P := P) (μ := μ) := by
  let ℱ := relativeFiltration μ (incrementFiltration W hW s)
  have hfield {u v : ℝ≥0} (huv : u ≤ v) : Indep
      (relativeCompletion μ (MeasurableSpace.comap (fun w => W (s+(v:ℝ)) w-W (s+(u:ℝ)) w)
        (borel ℂ))) (ℱ u) μ :=
    indep_relativeCompletion μ (hind _ _ (add_le_add_right (NNReal.coe_le_coe.2 huv) s))
  have hread (j : Fin 2) (u v : ℝ≥0) : @Measurable Ω ℝ
      (relativeCompletion μ (MeasurableSpace.comap (fun w => W (s+(v:ℝ)) w-W (s+(u:ℝ)) w) (borel ℂ)))
      (borel ℝ) (fun w => continuousDrivers j v (p w)-continuousDrivers j u (p w)) := by
    let Z := fun w : Ω => W (s+(v:ℝ)) w-W (s+(u:ℝ)) w
    have hm : Measurable (fun w => continuousDrivers j v (p w)-continuousDrivers j u (p w)) :=
      (((continuousDrivers_stronglyAdapted j v).mono (continuousPathFiltration.le v)).measurable.comp hp).sub
      (((continuousDrivers_stronglyAdapted j u).mono (continuousPathFiltration.le u)).measurable.comp hp)
    fin_cases j
    · apply measurable_of_ae_eq μ _ hm (Complex.continuous_re.measurable.comp (comap_measurable Z))
      filter_upwards [hpair] with w hw
      change continuousDrivers 0 v (p w)-continuousDrivers 0 u (p w) = (Z w).re
      rw [(driver_eq_of_coordinate_eq _ _ _ (hw v)).1,
        (driver_eq_of_coordinate_eq _ _ _ (hw u)).1, ← Complex.sub_re, recentered_sub]
    · apply measurable_of_ae_eq μ _ hm (Complex.continuous_im.measurable.comp (comap_measurable Z))
      filter_upwards [hpair] with w hw
      change continuousDrivers 1 v (p w)-continuousDrivers 1 u (p w) = (Z w).im
      rw [(driver_eq_of_coordinate_eq _ _ _ (hw v)).2,
        (driver_eq_of_coordinate_eq _ _ _ (hw u)).2, ← Complex.sub_im, recentered_sub]
  refine ⟨p, hp, hP, ℱ, ?_, ?_, ?_⟩
  · intro t
    have he : continuousPathFiltration t = MeasurableSpace.comap (continuousPrefixEval t) inferInstance :=
      Filtration.natural_eq_comap continuousPairCoordinate
        (fun v => (measurable_continuousPairCoordinate v).stronglyMeasurable) t
    rw [he]
    apply measurable_comap_iff.mpr
    let Q (w : Ω) (r : Iic t) := ((recentered W s r.1 w).re,(recentered W s r.1 w).im)
    apply measurable_of_ae_eq μ (incrementPast W (s+(t:ℝ)))
      ((measurable_pi_iff.2 fun r => measurable_continuousPairCoordinate r.1).comp hp)
      (Y := Q)
    · let : MeasurableSpace Ω := incrementPast W (s+(t:ℝ))
      exact measurable_pi_iff.2 fun r =>
        (Complex.continuous_re.measurable.comp (recentered_measurable_past W s r.2)).prodMk
          (Complex.continuous_im.measurable.comp (recentered_measurable_past W s r.2))
    · exact hpair.mono fun w hw => funext fun r => hw r
  · intro j u v huv
    exact indep_of_indep_of_le_left (hfield huv) (hread j u v).comap_le
  · intro i j _ u v huv
    exact indep_of_indep_of_le_left (hfield huv) ((hread i u v).prodMk (hread j u v)).comap_le

/-- Whole-field independence survives the supported path version and
completion of the sigma algebra carrying the initial angle. -/
theorem indepFun_initial_recenteredPairVersion (W : ℝ → Ω → ℂ) (s : ℝ)
    (p : Ω → ContinuousPairPath) (hp : Measurable p)
    (hpair : ∀ᵐ w ∂μ, ∀ t, continuousPairCoordinate t (p w) =
      ((recentered W s t w).re,(recentered W s t w).im))
    (hind : Indep (MeasurableSpace.comap (fun w t => recentered W s t w) inferInstance)
      (incrementPast W s) μ) {A : Type*} [MeasurableSpace A] (Y : Ω → A)
    (hY : Measurable[relativeCompletion μ (incrementPast W s)] Y) : IndepFun Y p μ := by
  let V (w : Ω) (t : ℝ≥0) := recentered W s t w
  let mV := MeasurableSpace.comap V inferInstance
  let g (f : ℝ≥0 → ℂ) : PairPath := ((fun t => (f t).re),(fun t => (f t).im))
  have hg : Measurable g := (Measurable.of_eval fun t =>
    Complex.continuous_re.measurable.comp (measurable_pi_apply t)).prodMk
    (Measurable.of_eval fun t => Complex.continuous_im.measurable.comp (measurable_pi_apply t))
  have hmod : (fun w => (p w).val) =ᵐ[μ] g ∘ V := by
    filter_upwards [hpair] with w hw
    apply Prod.ext
    · exact funext fun t => congrArg Prod.fst (hw t)
    · exact funext fun t => congrArg Prod.snd (hw t)
  have hpm : Measurable[relativeCompletion μ mV] p := measurable_comap_iff.mpr <|
    measurable_of_ae_eq μ mV (measurable_subtype_coe.comp hp) (hg.comp (comap_measurable V)) hmod
  exact (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (indep_relativeCompletion μ hind) hpm.comap_le) hY.comap_le).symm

end SineBetaBKT.PhaseEntranceFuture
