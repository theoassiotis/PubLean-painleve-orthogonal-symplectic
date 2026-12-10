module

public import SineBetaBKT.CircularPalmAnchoredCountLimit

/-! Numeric receiving counts need not first be represented by a random
configuration. Bounded-continuous convergence of their individual laws,
combined with the actual circular compact pair square bound, gives the
untruncated anchored interval means at the retained dilation n. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators BoundedContinuousFunction CompactlySupported ENNReal Topology
open SineBetaBKT.PhasePalmCount
namespace SineBetaBKT.CircularPalm

/-- Numeric count-law convergence for the positive rational intervals used
by the Palm receiver. The finite sequence is the literal retained-rank
configuration count, with dilation n rather than n+1. -/
def HasAnchoredPositiveRationalNumericalCountLawLimit {Ω : Type*} [MeasurableSpace Ω]
    (β : ℝ) (μ : Measure Ω) (K : ℚ → ℚ → Ω → ℝ) : Prop :=
  ∀ x y : ℚ, 0 < x → x < y → ∀ F : ℝ →ᵇ ℝ,
    Tendsto (fun n : ℕ => ∫ θ,
      F (realCount (x : ℝ) (y : ℝ) (anchoredRawConfiguration n θ)) ∂anchoredMeasure n β)
      atTop (𝓝 (∫ w, F (K x y w) ∂μ))

/-- Every finite retained-rank interval count is integrable under its actual
anchored measure; the deterministic n bound uses its checked labelled law. -/
theorem integrable_anchored_realCount {β : ℝ} (hβ : 0 < β) (n : ℕ) (x y : ℝ) :
    Integrable (fun θ => realCount x y (anchoredRawConfiguration n θ)) (anchoredMeasure n β) := by
  let _ := isProbabilityMeasure_anchoredMeasure n hβ
  apply (integrable_const (n : ℝ)).mono'
    ((measurable_realCount x y).comp_aemeasurable
      (aemeasurable_anchoredRawConfiguration n hβ)).aestronglyMeasurable
  filter_upwards [anchoredMeasure_ae_injective n hβ] with θ hθ
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (realCount_nonneg x y _),realCount_anchoredRawConfiguration hθ]
  calc
    _ ≤ ∑ _j : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum (fun _ _ => indicator_le_self' (fun _ _ => zero_le_one) _)
    _ = _ := by simp

/-- The uniform square bound for the actual finite interval counts follows
from the ordinary compact pair square bound, through one compact majorant. -/
theorem anchored_realCount_uniform_square_bound {β : ℝ} (hβ : 0 < β)
    (hSq : HasCircularCompactPairSquareBound β) (x y : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      Integrable (fun θ => (realCount x y (anchoredRawConfiguration n θ))^2) (anchoredMeasure n β) ∧
      (∫ θ, (realCount x y (anchoredRawConfiguration n θ))^2 ∂anchoredMeasure n β) ≤ M := by
  obtain ⟨q,hqOne,_,hqC,hqRange⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc : IsCompact (Icc x y)) (isClosed_empty : IsClosed (∅ : Set ℝ)) (disjoint_empty _)
  let g : ℝ →C_c ℝ := ⟨q,hqC⟩
  have hg (r : ℝ) : 0 ≤ g r := (hqRange r).1
  have hOne (r : ℝ) (hr : r ∈ Ioc x y) : g r=1 := hqOne (Ioc_subset_Icc_self hr)
  obtain ⟨M,hM,hB⟩ := (hasAnchoredCompactPointSquareBound_of_circular hβ hSq) g hg
  refine ⟨M,hM,?_⟩
  filter_upwards [hB] with n hn
  have hKm := (measurable_realCount x y).comp_aemeasurable (aemeasurable_anchoredRawConfiguration n hβ)
  have hdom : ∀ᵐ θ ∂anchoredMeasure n β,
      (realCount x y (anchoredRawConfiguration n θ))^2 ≤ (∑ j : Fin n, g ((n : ℝ)*θ j))^2 := by
    filter_upwards [anchoredMeasure_ae_injective n hβ] with θ hθ
    apply pow_le_pow_left₀ (realCount_nonneg x y _) _ 2
    rw [← pointSum_anchoredRawConfiguration hθ]
    exact realCount_le_pointSum_of_one_on _ _ _ g hg hOne
  have hI : Integrable (fun θ => (realCount x y (anchoredRawConfiguration n θ))^2) (anchoredMeasure n β) := by
    apply hn.1.mono' (hKm.pow_const 2).aestronglyMeasurable
    exact hdom.mono (fun θ h => (Real.norm_of_nonneg (sq_nonneg _)).le.trans h)
  exact ⟨hI,(integral_mono_ae hI hn.1 hdom).trans hn.2⟩

/-- Single-interval receiver: the limiting object is only a measurable
nonnegative number. Actual finite square bounds remove the count truncation. -/
theorem integrable_and_tendsto_anchored_count_mean_of_numerical_law
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 < β) (hSq : HasCircularCompactPairSquareBound β)
    (x y : ℝ) (K : Ω → ℝ) (hK : AEMeasurable K μ) (hKn : ∀ᵐ w ∂μ, 0 ≤ K w)
    (hLaw : ∀ F : ℝ →ᵇ ℝ,
      Tendsto (fun n : ℕ => ∫ θ, F (realCount x y (anchoredRawConfiguration n θ)) ∂anchoredMeasure n β)
        atTop (𝓝 (∫ w, F (K w) ∂μ))) :
    (∀ n : ℕ, Integrable (fun θ => realCount x y (anchoredRawConfiguration n θ)) (anchoredMeasure n β)) ∧
      Integrable K μ ∧
      Tendsto (fun n : ℕ => ∫ θ, realCount x y (anchoredRawConfiguration n θ) ∂anchoredMeasure n β)
        atTop (𝓝 (∫ w, K w ∂μ)) := by
  let Q (n : ℕ) := anchoredMeasure n β
  let _ : ∀ n, IsProbabilityMeasure (Q n) := fun n => isProbabilityMeasure_anchoredMeasure n hβ
  refine ⟨fun n => integrable_anchored_realCount hβ n x y,?_⟩
  obtain ⟨M,hM,hB⟩ := anchored_realCount_uniform_square_bound hβ hSq x y
  apply integrable_and_tendsto_integral_of_nonnegative_square_bound Q
    (fun n θ => realCount x y (anchoredRawConfiguration n θ)) K
    (fun n => (measurable_realCount x y).comp_aemeasurable (aemeasurable_anchoredRawConfiguration n hβ))
    (fun _ => ae_of_all _ (fun _ => realCount_nonneg x y _)) hK hKn M hM hB
  intro b hb
  let F := nonnegativeTruncation (fun t : ℝ => max 0 t) (fun t => le_max_left _ _)
    (continuous_const.max continuous_id) b hb
  have hFfinite (n : ℕ) (θ : Fin n → ℝ) :
      F (realCount x y (anchoredRawConfiguration n θ))=
        min b (realCount x y (anchoredRawConfiguration n θ)) := by
    change min b (max 0 (realCount x y (anchoredRawConfiguration n θ)))=_
    rw [max_eq_right (realCount_nonneg x y _)]
  have hFtarget : (∫ w, F (K w) ∂μ)=∫ w, min b (K w) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hKn] with w hw
    change min b (max 0 (K w))=_
    rw [max_eq_right hw]
  have hh := hLaw F
  rw [hFtarget] at hh
  simpa only [hFfinite,Q] using hh

/-- Family receiver at each positive ordered rational interval. -/
theorem numerical_count_means_of_laws
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 < β) (hSq : HasCircularCompactPairSquareBound β)
    (K : ℚ → ℚ → Ω → ℝ)
    (hK : ∀ x y : ℚ, 0 < x → x < y → AEMeasurable (K x y) μ)
    (hKn : ∀ x y : ℚ, 0 < x → x < y → ∀ᵐ w ∂μ, 0 ≤ K x y w)
    (hLaw : HasAnchoredPositiveRationalNumericalCountLawLimit β μ K) :
    ∀ x y : ℚ, 0 < x → x < y →
      Integrable (K x y) μ ∧
      Tendsto (fun n : ℕ => ∫ θ,
        realCount (x : ℝ) (y : ℝ) (anchoredRawConfiguration n θ) ∂anchoredMeasure n β)
        atTop (𝓝 (∫ w, K x y w ∂μ)) := by
  intro x y hx hxy
  exact (integrable_and_tendsto_anchored_count_mean_of_numerical_law hβ hSq
    (x : ℝ) (y : ℝ) (K x y) (hK x y hx hxy) (hKn x y hx hxy) (hLaw x y hx hxy)).2

/-- An almost-sure coupling of the individual numeric counts gives the
bounded-continuous law premise directly; no configuration-valued limit is needed. -/
theorem hasAnchoredPositiveRationalNumericalCountLawLimit_of_ae_coupled_counts
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 < β) (K : ℚ → ℚ → Ω → ℝ)
    (h : ∀ x y : ℚ, 0 < x → x < y → ∃ U : ℕ → Ω → ℝ,
      (∀ n, AEMeasurable (U n) μ ∧ μ.map (U n)=
        (anchoredMeasure n β).map (fun θ => realCount (x : ℝ) (y : ℝ) (anchoredRawConfiguration n θ))) ∧
      ∀ᵐ w ∂μ, Tendsto (fun n => U n w) atTop (𝓝 (K x y w))) :
    HasAnchoredPositiveRationalNumericalCountLawLimit β μ K := by
  intro x y hx hxy F
  obtain ⟨U,hU,hLim⟩ := h x y hx hxy
  have ht : Tendsto (fun n => ∫ w, F (U n w) ∂μ) atTop (𝓝 (∫ w, F (K x y w) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖)
    · exact Eventually.of_forall (fun n =>
        (F.continuous.measurable.comp_aemeasurable (hU n).1).aestronglyMeasurable)
    · exact Eventually.of_forall (fun n => ae_of_all _ (fun w => F.norm_coe_le_norm (U n w)))
    · exact integrable_const _
    · exact hLim.mono (fun w hw => F.continuous.continuousAt.tendsto.comp hw)
  apply ht.congr
  intro n
  calc
    _ = ∫ z, F z ∂μ.map (U n) := (integral_map (hU n).1 F.continuous.aestronglyMeasurable).symm
    _ = _ := by
      rw [(hU n).2]
      exact integral_map ((measurable_realCount _ _).comp_aemeasurable
        (aemeasurable_anchoredRawConfiguration n hβ)) F.continuous.aestronglyMeasurable

end SineBetaBKT.CircularPalm
