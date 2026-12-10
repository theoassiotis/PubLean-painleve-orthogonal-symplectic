module

public import SineBetaBKT.PhaseEntranceFutureLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-! Standard joint Gaussian complex increments supply the canonical real
Brownian pair at any origin. Raw past independence is sufficient; the
independence of the whole real and imaginary paths is a consequence. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ProbabilityTheory
open SineBetaBKT.CappedBrownianShift

namespace SineBetaBKT.PhaseEntranceFuture

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Innovation independence from the full past gives independent increments
on every increasing time sequence, including repeated times. -/
theorem hasIndepIncrements_of_indep_incrementPast (W : ℝ → Ω → ℂ)
    (hind : ∀ u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun w => W v w-W u w) (borel ℂ)) (incrementPast W u) μ) :
    HasIndepIncrements W μ := by
  rw [hasIndepIncrements_iff_nat]
  intro t ht
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | @insert j S hj ih =>
    intro hA
    have hjs : j ∉ S := fun hjS => (lt_irrefl _ (hj _ hjS))
    let f (i : ℕ) := fun w => W (t (i+1)) w-W (t i) w
    have hNow : MeasurableSet[MeasurableSpace.comap (f j) (borel ℂ)] (f j ⁻¹' A j) :=
      comap_measurable (f j) (hA _ (Finset.mem_insert_self _ _))
    have hBefore : MeasurableSet[incrementPast W (t j)] (⋂ i ∈ S, f i ⁻¹' A i) := by
      let : MeasurableSpace Ω := incrementPast W (t j)
      apply MeasurableSet.biInter S.finite_toSet.countable
      intro i hi
      exact increment_measurable_past W (ht (Nat.le_succ i)) (ht (hj i hi))
        (hA _ (Finset.mem_insert_of_mem hi))
    have hI := hind (t j) (t (j+1)) (ht (Nat.le_succ j))
    rw [Indep_iff] at hI
    change μ (⋂ i ∈ insert j S, f i ⁻¹' A i) = ∏ i ∈ insert j S, μ (f i ⁻¹' A i)
    rw [Finset.set_biInter_insert, Finset.prod_insert hjs,
      hI _ _ hNow hBefore, ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))]

/-- The exact two-real-coordinate law of each complex increment. -/
def HasStandardComplexIncrementLaw (W : ℝ → Ω → ℂ) : Prop :=
  ∀ s t, s ≤ t → HasLaw (fun w => ((W t w-W s w).re,(W t w-W s w).im))
    ((gaussianReal 0 (t-s).toNNReal).prod (gaussianReal 0 (t-s).toNNReal)) μ

omit [IsProbabilityMeasure μ] in
private theorem recentered_hasIndepIncrements (W : ℝ → Ω → ℂ)
    (h : HasIndepIncrements W μ) (s : ℝ) : HasIndepIncrements (recentered W s) μ := by
  intro n t ht
  simp_rw [recentered_sub]
  exact h n (fun i => s+(t i:ℝ)) (fun i j hij => by
    exact add_le_add_right (NNReal.coe_le_coe.2 (ht hij)) s)

omit [IsProbabilityMeasure μ] in
private theorem recentered_hasLaw (W : ℝ → Ω → ℂ) (h : HasStandardComplexIncrementLaw (μ := μ) W)
    (s : ℝ) (t : ℝ≥0) : HasLaw (fun w => ((recentered W s t w).re,(recentered W s t w).im))
      ((gaussianReal 0 t).prod (gaussianReal 0 t)) μ := by
  simpa only [recentered, add_sub_cancel_left, Real.toNNReal_coe] using
    h s (s+(t:ℝ)) (le_add_of_nonneg_right t.coe_nonneg)

omit [IsProbabilityMeasure μ] in
private theorem jointGaussian_of_complexGaussian {Z : ℝ≥0 → Ω → ℂ}
    (hZ : IsGaussianProcess Z μ) :
    IsGaussianProcess (Sum.elim (fun t w => (Z t w).re) (fun t w => (Z t w).im)) μ := by
  classical
  apply hZ.of_isGaussianProcess
  rintro (t | t)
  · refine ⟨{t}, Complex.reCLM.comp (ContinuousLinearMap.proj ⟨t,by simp⟩), ?_⟩
    intro w
    rfl
  · refine ⟨{t}, Complex.imCLM.comp (ContinuousLinearMap.proj ⟨t,by simp⟩), ?_⟩
    intro w
    rfl

/-- Gaussian pair innovations imply the two standard Brownian laws and
independence of the entire two paths under every real recentering. -/
theorem recentered_brownian_pair (W : ℝ → Ω → ℂ)
    (hW : HasIndepIncrements W μ) (hLaw : HasStandardComplexIncrementLaw (μ := μ) W) (s : ℝ) :
    IsPreBrownianReal (fun t w => (recentered W s t w).re) μ ∧
    IsPreBrownianReal (fun t w => (recentered W s t w).im) μ ∧
    IndepFun (fun w t => (recentered W s t w).re) (fun w t => (recentered W s t w).im) μ := by
  let Z := recentered W s
  let R (t : ℝ≥0) (w : Ω) := (Z t w).re
  let I (t : ℝ≥0) (w : Ω) := (Z t w).im
  have hZ := recentered_hasIndepIncrements W hW s
  have h0 : ∀ᵐ w ∂μ, Z 0 w = 0 := ae_of_all _ (recentered_zero W s)
  have hLR (t : ℝ≥0) : HasLaw (R t) (gaussianReal 0 t) μ :=
    (measurePreserving_fst.hasLaw.comp (recentered_hasLaw W hLaw s t))
  have hLI (t : ℝ≥0) : HasLaw (I t) (gaussianReal 0 t) μ :=
    (measurePreserving_snd.hasLaw.comp (recentered_hasLaw W hLaw s t))
  have hInd (t : ℝ≥0) : IndepFun (R t) (I t) μ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (hLR t).aemeasurable (hLI t).aemeasurable).2
    rw [(hLR t).map_eq, (hLI t).map_eq]
    exact (recentered_hasLaw W hLaw s t).map_eq
  have hBR : IsPreBrownianReal R μ :=
    ((hZ.map Complex.reCLM).isPreBrownianReal_of_hasLaw hLR)
  have hBI : IsPreBrownianReal I μ :=
    ((hZ.map Complex.imCLM).isPreBrownianReal_of_hasLaw hLI)
  have hZG : IsGaussianProcess Z μ := by
    apply hZ.isGaussianProcess _ h0
    intro t
    have hG := IndepFun.hasGaussianLaw (hLR t).hasGaussianLaw (hLI t).hasGaussianLaw (hInd t)
    exact hG.map Complex.equivRealProdCLM.symm.toContinuousLinearMap
  refine ⟨hBR,hBI,?_⟩
  apply (jointGaussian_of_complexGaussian hZG).indepFun_of_covariance_eq_zero
    hBR.aemeasurable hBI.aemeasurable
  intro u v
  change cov[R u, I v; μ] = 0
  have hR (t : ℝ≥0) := (hLR t).hasGaussianLaw.memLp_two
  have hI (t : ℝ≥0) := (hLI t).hasGaussianLaw.memLp_two
  have hcov (t : ℝ≥0) : cov[R t, I t; μ] = 0 := (hInd t).covariance_eq_zero (hR t) (hI t)
  by_cases huv : u ≤ v
  · have hRI : IndepFun (R u) (I v-I u) μ := by
      exact ((hZ.indepFun_eval_sub bot_le huv h0).comp
        Complex.continuous_re.measurable Complex.continuous_im.measurable).congr
        (ae_of_all _ fun _ => rfl) (ae_of_all _ fun w => by
          change (Z v w - Z u w).im = (Z v w).im - (Z u w).im
          exact Complex.sub_im ..)
    have he : I v = I u+(I v-I u) := by ext w; simp
    rw [he, covariance_add_right (hR _) (hI _) ((hI v).sub (hI u)), hcov,
      hRI.covariance_eq_zero (hR _) ((hI v).sub (hI u)), zero_add]
  · have hvu : v ≤ u := (not_le.mp huv).le
    have hIR : IndepFun (I v) (R u-R v) μ := by
      exact ((hZ.indepFun_eval_sub bot_le hvu h0).comp
        Complex.continuous_im.measurable Complex.continuous_re.measurable).congr
        (ae_of_all _ fun _ => rfl) (ae_of_all _ fun w => by
          change (Z u w - Z v w).re = (Z u w).re - (Z v w).re
          exact Complex.sub_re ..)
    have he : R u = R v+(R u-R v) := by ext w; simp
    rw [he, covariance_add_left (hR _) ((hR u).sub (hR v)) (hI _), hcov,
      hIR.symm.covariance_eq_zero ((hR u).sub (hR v)) (hI _), zero_add]

/-- A single validated two-sided source supplies a supported canonical law
for both real paths. The same law can be used at every coupling. -/
theorem exists_canonicalPairLaw_of_complex_source (W : ℝ → Ω → ℂ)
    (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ᵐ w ∂μ, Continuous (fun t => W t w))
    (hW : HasIndepIncrements W μ) (hLaw : HasStandardComplexIncrementLaw (μ := μ) W) :
    ∃ P : Measure ContinuousPairPath, IsProbabilityMeasure P ∧
      IsBrownianReal continuousFirstDriver P ∧ IsBrownianReal continuousSecondDriver P ∧
      IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P := by
  obtain ⟨hR,hI,hInd⟩ := recentered_brownian_pair W hW hLaw 0
  have hc : ∀ᵐ w ∂μ, Continuous (fun t => recentered W 0 t w) := by
    filter_upwards [hWc] with w hw
    unfold recentered
    exact (hw.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  refine exists_continuous_pair_law ⟨hR,hc.mono fun _ hw => Complex.continuous_re.comp hw⟩
    ⟨hI,hc.mono fun _ hw => Complex.continuous_im.comp hw⟩ ?_ ?_ hInd
  · intro t
    exact Complex.continuous_re.measurable.comp ((hWm _).sub (hWm _))
  · intro t
    exact Complex.continuous_im.measurable.comp ((hWm _).sub (hWm _))

end SineBetaBKT.PhaseEntranceFuture
