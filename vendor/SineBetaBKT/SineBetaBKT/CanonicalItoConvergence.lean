module

public import SineBetaBKT.PhaseHorizonUniqueness
public import MatrixBougerol.FiniteDriverDifferenceEnergy
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Continuity

/-! Continuity in probability of the actual canonical Itô integral under
convergence of continuous adapted integrands. A common sample-wise bound on
the prefix suffices, by clipping and the proved prefix locality. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite
open MatrixBougerol.ContinuousPredictableL2 MatrixBougerol.FiniteDriverDifferenceEnergy
open MatrixBougerol.ContinuousLocalItoLocality

namespace SineBetaBKT.CanonicalItoConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun w => B t w - B s w) inferInstance) (ℱ s) P)
variable (Kn : ℕ → ℝ≥0 → Ω → ℝ) (K : ℝ≥0 → Ω → ℝ)
    (hNa : ∀ n, StronglyAdapted ℱ (Kn n)) (hKa : StronglyAdapted ℱ K)
    (hNc : ∀ n, ∀ᵐ w ∂P, Continuous (fun t => Kn n t w))
    (hKc : ∀ᵐ w ∂P, Continuous (fun t => K t w))
    (T : ℝ≥0)

/-- Bounded coefficient convergence on the prescribed horizon gives
convergence in probability of the terminal canonical Itô integrals. -/
theorem bounded_continuousLocalIto_tendstoInMeasure (C : ℝ≥0)
    (hNb : ∀ n w t, ‖Kn n t w‖ ≤ (C : ℝ)) (hKb : ∀ w t, ‖K t w‖ ≤ (C : ℝ))
    (hlim : ∀ᵐ w ∂P, ∀ t, t ≤ T → Tendsto (fun n => Kn n t w) atTop (𝓝 (K t w))) :
    TendstoInMeasure P (fun n => continuousLocalIto hB ℱ hBa hind (Kn n) (hNa n) (hNc n) T)
      atTop (continuousLocalIto hB ℱ hBa hind K hKa hKc T) := by
  let D n t w := Kn n t w - K t w
  have hDa n : StronglyAdapted ℱ (D n) := fun t => (hNa n t).sub (hKa t)
  have hDc n : ∀ᵐ w ∂P, Continuous (fun t => D n t w) :=
    ((hNc n).and hKc).mono fun _ h => h.1.sub h.2
  let C' : ℝ≥0 := 2*C
  have hDb n w t : ‖D n t w‖ ≤ (C' : ℝ) := by
    simpa only [C', NNReal.coe_mul, NNReal.coe_ofNat, two_mul, NNReal.coe_add] using
      (norm_sub_le _ _).trans (add_le_add (hNb n w t) (hKb w t))
  have hDh n := (bounded_horizon_energy ℱ (D n) (hDa n) (hDc n) C' T
    (Eventually.of_forall (hDb n))).1
  let E n (z : ℝ × Ω) := horizonIntegrand (D n) T z ^ 2
  let H (z : ℝ × Ω) := horizonIntegrand (fun _ _ => (C' : ℝ)) T z ^ 2
  have hH : Integrable H (volume.prod P) := (bounded_horizon_energy ℱ (fun _ _ => (C' : ℝ))
    (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const) C' T
    (Eventually.of_forall fun _ _ => by rw [Real.norm_of_nonneg C'.coe_nonneg])).1.integrable_sq
  have hDom n : ∀ᵐ z ∂volume.prod P, ‖E n z‖ ≤ H z := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (T : ℝ)
    · have h := pow_le_pow_left₀ (norm_nonneg _) (hDb n z.2 z.1.toNNReal) 2
      have hz' : z ∈ itoTimeWindow T := hz
      simpa only [E, H, horizonIntegrand, indicator_of_mem hz',
        Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs] using h
    · simp [E, H, horizonIntegrand, itoTimeWindow, hz]
  have hY : ∀ᵐ z ∂volume.prod P, Tendsto (fun n => E n z) atTop (𝓝 (0 : ℝ)) := by
    have hl := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae hlim
    filter_upwards [hl] with z hz
    by_cases ht : z.1 ∈ Ioc (0 : ℝ) (T : ℝ)
    · have h := ((hz z.1.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)).sub_const
        (K z.1.toNNReal z.2)).pow 2
      simpa [E, D, horizonIntegrand, itoTimeWindow, ht] using h
    · simp [E, horizonIntegrand, itoTimeWindow, ht]
  have hE : Tendsto (fun n => ∫ z, E n z ∂volume.prod P) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence H
      (fun n => (hDh n).integrable_sq.aestronglyMeasurable) hH hDom hY
  let J n := continuousLocalIto hB ℱ hBa hind (Kn n) (hNa n) (hNc n) T
  let I := continuousLocalIto hB ℱ hBa hind K hKa hKc T
  let W n := continuousLocalIto hB ℱ hBa hind (D n) (hDa n) (hDc n) T
  have hW n : (fun w => J n w - I w) =ᵐ[P] W n :=
    (continuousLocalIto_sub hB ℱ hBa hind (Kn n) K (hNa n) hKa (hNc n) hKc).mono fun _ h => (h T).symm
  have hW2 n := continuousLocalIto_memLp_of_memLp hB ℱ hBa hind (D n) (hDa n) (hDc n) T (hDh n)
  have hWE n : (∫ w, W n w ^ 2 ∂P) = ∫ z, E n z ∂volume.prod P :=
    continuousLocalIto_energy_of_memLp hB ℱ hBa hind (D n) (hDa n) (hDc n) T (hDh n)
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  change Tendsto (fun n => P.real {w | ε ≤ ‖J n w - I w‖}) atTop (𝓝 0)
  have hbound n : P.real {w | ε ≤ ‖J n w - I w‖} ≤ (∫ z, E n z ∂volume.prod P)/ε^2 := by
    have he : {w | ε ≤ ‖J n w - I w‖} ≤ᵐ[P] {w | ε^2 ≤ W n w^2} := by
      filter_upwards [hW n] with w hw
      intro h
      change ε ≤ ‖J n w - I w‖ at h
      rw [hw] at h
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ hε.le h 2
    have hf := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae he)
    refine hf.trans ((le_div_iff₀ (sq_pos_of_pos hε)).mpr ?_)
    rw [mul_comm, ← hWE n]
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (hW2 n).integrable_sq _
  have hh := hE.div_const (ε^2)
  rw [zero_div] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => measureReal_nonneg) hbound

omit [IsProbabilityMeasure P] in
/-- Prefix bounds by a deterministic constant are null measurable for
continuous adapted processes. Countable dense time evaluations suffice. -/
private theorem nullMeasurableSet_prefixNorm {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (T : ℝ≥0) (C : ℝ) : NullMeasurableSet {w | ∀ t ≤ T, ‖X t w‖ ≤ C} P := by
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  let q := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) T)
  let E := ⋂ n, {w | ‖X (q n : ℝ≥0) w‖ ≤ C}
  have hm : MeasurableSet E := MeasurableSet.iInter fun n =>
    measurableSet_le (hXm (q n)).norm measurable_const
  apply hm.nullMeasurableSet.congr
  filter_upwards [hXc] with w hw
  apply propext
  simp only [E, mem_iInter, mem_ofPred_eq]
  refine ⟨fun h t ht => ?_, fun h n => h (q n) (q n).property.2⟩
  apply (TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) T)).induction_on
    (p := fun s : Icc (0 : ℝ≥0) T => ‖X s.val w‖ ≤ C) ⟨t, bot_le, ht⟩
    (isClosed_le ((hw.comp continuous_subtype_val).norm) continuous_const)
  exact h

/-- Convergence of continuous adapted integrands on a prefix gives convergence
in probability of the terminal canonical integral when the whole sequence
has a finite sample-wise bound there. No integrable bound is required. -/
theorem continuousLocalIto_tendstoInMeasure_of_prefix_bound
    (hlim : ∀ᵐ w ∂P, ∀ t, t ≤ T → Tendsto (fun n => Kn n t w) atTop (𝓝 (K t w)))
    (hbound : ∀ᵐ w ∂P, ∃ m : ℕ, (∀ t ≤ T, ‖K t w‖ ≤ (m : ℝ)) ∧
      ∀ n t, t ≤ T → ‖Kn n t w‖ ≤ (m : ℝ)) :
    TendstoInMeasure P (fun n => continuousLocalIto hB ℱ hBa hind (Kn n) (hNa n) (hNc n) T)
      atTop (continuousLocalIto hB ℱ hBa hind K hKa hKc T) := by
  let G (m : ℕ) : Set Ω := {w | (∀ t ≤ T, ‖K t w‖ ≤ (m : ℝ)) ∧ ∀ n t, t ≤ T → ‖Kn n t w‖ ≤ (m : ℝ)}
  have hG (m : ℕ) : NullMeasurableSet (G m) P := by
    have he : G m = {w | ∀ t ≤ T, ‖K t w‖ ≤ (m : ℝ)} ∩ ⋂ n, {w | ∀ t ≤ T, ‖Kn n t w‖ ≤ (m : ℝ)} := by
      ext w
      simp [G]
    rw [he]
    exact (nullMeasurableSet_prefixNorm (fun _ => hKa.stronglyMeasurable.measurable) hKc T _).inter
      (NullMeasurableSet.iInter fun n => nullMeasurableSet_prefixNorm
        (fun _ => (hNa n).stronglyMeasurable.measurable) (hNc n) T _)
  have hGmono : Monotone G := by
    intro i j hij w hw
    have hh : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact ⟨fun t ht => (hw.1 t ht).trans hh, fun n t ht => (hw.2 n t ht).trans hh⟩
  have hGzero : P (⋂ m, (G m)ᶜ) = 0 := by
    have ha : ∀ᵐ w ∂P, w ∉ ⋂ m, (G m)ᶜ := by
      filter_upwards [hbound] with w hw
      obtain ⟨m, hm⟩ := hw
      exact fun h => (mem_iInter.mp h m) hm
    simpa only [ae_iff, not_not, ofPred_mem_eq] using ha
  have hGlim : Tendsto (fun m => P.real (G m)ᶜ) atTop (𝓝 0) := by
    change Tendsto (fun m => (P (G m)ᶜ).toReal) atTop (𝓝 0)
    apply (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top P _).mpr
    simpa only [Function.comp_def, hGzero] using
      (tendsto_measure_iInter_atTop (μ := P) (fun m => (hG m).compl)
        (fun _ _ hij => compl_subset_compl.mpr (hGmono hij)) ⟨0, measure_ne_top P _⟩)
  let J n := continuousLocalIto hB ℱ hBa hind (Kn n) (hNa n) (hNc n) T
  let I := continuousLocalIto hB ℱ hBa hind K hKa hKc T
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  apply Metric.tendsto_atTop.mpr
  intro η hη
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hGlim (η/2) (by positivity)
  have hb : P.real (G m)ᶜ < η/2 := by
    have hh := hm m le_rfl
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hh
  let H t w := realAmplitudeClip m (K t w)
  let Hn n t w := realAmplitudeClip m (Kn n t w)
  have hHa : StronglyAdapted ℱ H := fun t => (realAmplitudeClip_continuous m).comp_stronglyMeasurable (hKa t)
  have hHc : ∀ᵐ w ∂P, Continuous (fun t => H t w) := hKc.mono fun _ h => (realAmplitudeClip_continuous m).comp h
  have hHna n : StronglyAdapted ℱ (Hn n) := fun t =>
    (realAmplitudeClip_continuous m).comp_stronglyMeasurable (hNa n t)
  have hHnc n : ∀ᵐ w ∂P, Continuous (fun t => Hn n t w) :=
    (hNc n).mono fun _ h => (realAmplitudeClip_continuous m).comp h
  let Jc n := continuousLocalIto hB ℱ hBa hind (Hn n) (hHna n) (hHnc n) T
  let Ic := continuousLocalIto hB ℱ hBa hind H hHa hHc T
  have hc : TendstoInMeasure P Jc atTop Ic :=
    bounded_continuousLocalIto_tendstoInMeasure hB ℱ hBa hind Hn H hHna hHa hHnc hHc T m
      (fun n w t => realAmplitudeClip_bound m (Kn n t w)) (fun w t => realAmplitudeClip_bound m (K t w))
      (hlim.mono fun _ h t ht => (realAmplitudeClip_continuous m).continuousAt.tendsto.comp (h t ht))
  have hJ (n : ℕ) : ∀ᵐ w ∂P, w ∈ G m → J n w = Jc n w := by
    filter_upwards [continuousLocalIto_prefix_locality hB ℱ hBa hind (Kn n) (Hn n)
      (hNa n) (hHna n) (hNc n) (hHnc n)] with w hw hg
    exact hw T (fun t ht => (realAmplitudeClip_eq_of_bound m (Kn n t w) (hg.2 n t ht)).symm) T le_rfl
  have hI : ∀ᵐ w ∂P, w ∈ G m → I w = Ic w := by
    filter_upwards [continuousLocalIto_prefix_locality hB ℱ hBa hind K H hKa hHa hKc hHc] with w hw hg
    exact hw T (fun t ht => (realAmplitudeClip_eq_of_bound m (K t w) (hg.1 t ht)).symm) T le_rfl
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendstoInMeasure_iff_measureReal_norm.mp hc ε hε) (η/2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hh : P.real {w | ε ≤ ‖Jc n w - Ic w‖} < η/2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hN n hn
  have hsub : {w | ε ≤ ‖J n w - I w‖} ≤ᵐ[P] ((G m)ᶜ ∪ {w | ε ≤ ‖Jc n w - Ic w‖}) := by
    filter_upwards [hJ n, hI] with w hj hi hh
    by_cases hg : w ∈ G m
    · exact Or.inr (by simpa only [mem_ofPred_eq, ← hj hg, ← hi hg] using hh)
    · exact Or.inl hg
  have hprob := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)).trans
    (measureReal_union_le (G m)ᶜ {w | ε ≤ ‖Jc n w - Ic w‖})
  change P.real {w | ε ≤ ‖J n w - I w‖} ≤ _ at hprob
  change dist (P.real {w | ε ≤ ‖J n w - I w‖}) 0 < η
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith only [hprob, hb, hh]

end SineBetaBKT.CanonicalItoConvergence
