module

public import SineBetaBKT.ConfigurationIntervalLimits
public import SineBetaBKT.CircularPalmAnchoredSquareBound

/-! The anchored source can be received through convergence of rational
interval count laws. Ordinary compact pair square bounds supply the
uniform integrability of these counts. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators BoundedContinuousFunction CompactlySupported ENNReal Topology
open SineBetaBKT.PhasePalmCount

namespace SineBetaBKT.CircularPalm

local notation "L" => (2*Real.pi)

/-- Measurability of the labelled configuration holds almost everywhere
under the anchored circular Jacobi density. -/
theorem aemeasurable_anchoredRawConfiguration (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    AEMeasurable (anchoredRawConfiguration n) (anchoredMeasure n β) := by
  have hscale : Continuous (fun θ : Fin n → ℝ => fun j => L*θ j) :=
    continuous_pi fun j => continuous_const.mul (continuous_apply j)
  have h : ContinuousOn (anchoredRawConfiguration n) (injectiveAngles n) :=
    (continuousOn_circularConfiguration n).comp hscale.continuousOn
      (fun _ hθ _ _ h => hθ (mul_left_cancel₀ Real.two_pi_pos.ne' h))
  have h' := h.aemeasurable (μ := anchoredMeasure n β) (isOpen_injectiveAngles n).measurableSet
  have hmem : ∀ᵐ θ ∂anchoredMeasure n β, θ ∈ injectiveAngles n := anchoredMeasure_ae_injective n hβ
  rwa [Measure.restrict_eq_self_of_ae_mem hmem] at h'

theorem anchoredRawConfiguration_val (n : ℕ) (θ : Fin n → ℝ) :
    (anchoredRawConfiguration n θ).val = range (fun j : Fin n => (n:ℝ)*θ j) := by
  unfold anchoredRawConfiguration circularConfiguration
  funext j
  field_simp [Real.two_pi_pos.ne']

/-- A rational half-open count is literally the sum of its indicators
over the retained labels, on distinct angles. -/
theorem realCount_anchoredRawConfiguration {n : ℕ} {θ : Fin n → ℝ} (hθ : Function.Injective θ)
    (x y : ℝ) :
    realCount x y (anchoredRawConfiguration n θ) =
      ∑ j : Fin n, (Ioc x y).indicator (fun _ => (1:ℝ)) ((n:ℝ)*θ j) := by
  let g (j : Fin n) := (n:ℝ)*θ j
  have hg : Function.Injective g := by
    cases n with
    | zero => exact Function.injective_of_subsingleton _
    | succ n => exact fun _ _ h => hθ (mul_left_cancel₀ (by positivity) h)
  let e : Fin n ≃ range g := Equiv.ofInjective g hg
  have he (j : Fin n) : ((e j):ℝ) = g j := rfl
  have hs (j : Fin n) : (Ioc x y).indicator (fun _ => (1:ℝ≥0∞)) (g j) ≠ ∞ := by
    by_cases h : g j ∈ Ioc x y <;> simp [h]
  rw [realCount,← interval_count_tsum]
  have hm : (∑' p : (anchoredRawConfiguration n θ).val,
      (Ioc x y).indicator (fun _ => (1:ℝ≥0∞)) (p:ℝ)) =
      ∑ j : Fin n, (Ioc x y).indicator (fun _ => (1:ℝ≥0∞)) (g j) := by
    rw [anchoredRawConfiguration_val, ← e.tsum_eq (fun p => (Ioc x y).indicator (fun _ => (1:ℝ≥0∞)) (p:ℝ)),
      tsum_fintype]
    simp only [he]
  rw [hm,ENNReal.toReal_sum (fun j _ => hs j)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : g j ∈ Ioc x y <;> simp [h,g] at *

/-- Individual rational interval count laws converge, tested against
bounded continuous functions of the real count. -/
def HasAnchoredRationalCountLawLimit {Ω : Type*} [MeasurableSpace Ω] (β : ℝ)
    (μ : Measure Ω) (C : Ω → Configuration) : Prop :=
  ∀ x y : ℚ, ∀ F : ℝ →ᵇ ℝ,
    Tendsto (fun n : ℕ => ∫ θ, F (realCount (x:ℝ) (y:ℝ) (anchoredRawConfiguration n θ))
      ∂anchoredMeasure n β) atTop (𝓝 (∫ w, F (realCount (x:ℝ) (y:ℝ) (C w)) ∂μ))

/-- It is enough to supply convergence for strictly ordered endpoints. -/
theorem hasAnchoredRationalCountLawLimit_of_ordered
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β) {C : Ω → Configuration}
    (h : ∀ x y : ℚ, x < y → ∀ F : ℝ →ᵇ ℝ,
      Tendsto (fun n : ℕ => ∫ θ, F (realCount (x:ℝ) (y:ℝ) (anchoredRawConfiguration n θ))
        ∂anchoredMeasure n β) atTop (𝓝 (∫ w, F (realCount (x:ℝ) (y:ℝ) (C w)) ∂μ))) :
    HasAnchoredRationalCountLawLimit β μ C := by
  intro x y F
  by_cases hxy : x < y
  · exact h x y hxy F
  have hyx : (y:ℝ) ≤ (x:ℝ) := by exact_mod_cast (le_of_not_gt hxy)
  have hzero (c : Configuration) : realCount (x:ℝ) (y:ℝ) c = 0 := by
    simp only [realCount, intervalCount, Ioc_eq_empty (not_lt.mpr hyx), inter_empty,
      ncard_empty, Nat.cast_zero, ENNReal.toReal_zero]
  let _ : ∀ n, IsProbabilityMeasure (anchoredMeasure n β) :=
    fun n => isProbabilityMeasure_anchoredMeasure n hβ
  simpa only [hzero,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => F 0) atTop (𝓝 (F 0)))

/-- A common-space coupling of each count is sufficient. It only has to
match the finite marginal laws at the chosen interval and converge almost surely. -/
theorem hasAnchoredRationalCountLawLimit_of_ae_coupled_counts
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β) {C : Ω → Configuration}
    (h : ∀ x y : ℚ, x < y → ∃ U : ℕ → Ω → ℝ,
      (∀ n, AEMeasurable (U n) μ ∧ μ.map (U n) =
        (anchoredMeasure n β).map (fun θ => realCount (x:ℝ) (y:ℝ) (anchoredRawConfiguration n θ))) ∧
      ∀ᵐ w ∂μ, Tendsto (fun n => U n w) atTop (𝓝 (realCount (x:ℝ) (y:ℝ) (C w)))) :
    HasAnchoredRationalCountLawLimit β μ C := by
  apply hasAnchoredRationalCountLawLimit_of_ordered hβ
  intro x y hxy F
  obtain ⟨U,hU,hLim⟩ := h x y hxy
  have ht : Tendsto (fun n => ∫ w, F (U n w) ∂μ) atTop
      (𝓝 (∫ w, F (realCount (x:ℝ) (y:ℝ) (C w)) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖)
    · exact Eventually.of_forall fun n =>
        (F.continuous.measurable.comp_aemeasurable (hU n).1).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun w => F.norm_coe_le_norm (U n w)
    · exact integrable_const _
    · exact hLim.mono fun w hw => F.continuous.continuousAt.tendsto.comp hw
  apply ht.congr
  intro n
  calc
    _ = ∫ z, F z ∂μ.map (U n) :=
      (integral_map (hU n).1 F.continuous.aestronglyMeasurable).symm
    _ = _ := by
      rw [(hU n).2]
      exact integral_map ((measurable_realCount _ _).comp_aemeasurable
        (aemeasurable_anchoredRawConfiguration n hβ)) F.continuous.aestronglyMeasurable

/-- A common bounded-continuous convergence of individual counts,
together with the already required ordinary square bounds, implies the
anchored compact first-moment limits used by the Palm identification. -/
theorem anchoredPointTestLimit_of_rational_count_laws
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 < β) {C : Ω → Configuration} (hC : AEMeasurable C μ)
    (hLim : HasAnchoredRationalCountLawLimit β μ C) (hSq : HasCircularCompactPairSquareBound β) :
    HasAnchoredPointTestLimit β μ C := by
  let Q (n : ℕ) := anchoredMeasure n β
  let A (n : ℕ) := anchoredRawConfiguration n
  let _ : ∀ n, IsProbabilityMeasure (Q n) := fun n => isProbabilityMeasure_anchoredMeasure n hβ
  have hA (n : ℕ) : AEMeasurable (A n) (Q n) := aemeasurable_anchoredRawConfiguration n hβ
  have hCount (x y : ℚ) :
      (∀ n, Integrable (fun θ => realCount (x:ℝ) (y:ℝ) (A n θ)) (Q n)) ∧
      Integrable (fun w => realCount (x:ℝ) (y:ℝ) (C w)) μ ∧
      Tendsto (fun n => ∫ θ, realCount (x:ℝ) (y:ℝ) (A n θ) ∂Q n) atTop
        (𝓝 (∫ w, realCount (x:ℝ) (y:ℝ) (C w) ∂μ)) := by
    let K := realCount (x:ℝ) (y:ℝ)
    have hKm := measurable_realCount (x:ℝ) (y:ℝ)
    have hKn := realCount_nonneg (x:ℝ) (y:ℝ)
    have hN (n : ℕ) : ∀ᵐ θ ∂Q n, ‖K (A n θ)‖ ≤ (n:ℝ) := by
      filter_upwards [anchoredMeasure_ae_injective n hβ] with θ hθ
      rw [Real.norm_of_nonneg (hKn _)]
      change realCount (x:ℝ) (y:ℝ) (anchoredRawConfiguration n θ) ≤ _
      rw [realCount_anchoredRawConfiguration hθ]
      calc
        _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum fun _ _ => indicator_le_self' (fun _ _ => zero_le_one) _
        _ = _ := by simp
    refine ⟨fun n => (integrable_const (n:ℝ)).mono'
      (hKm.comp_aemeasurable (hA n)).aestronglyMeasurable (hN n), ?_⟩
    obtain ⟨q,hqOne,_,hqC,hqRange⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_Icc : IsCompact (Icc (x:ℝ) (y:ℝ)))
      (isClosed_empty : IsClosed (∅ : Set ℝ)) (disjoint_empty _)
    let g : ℝ →C_c ℝ := ⟨q,hqC⟩
    have hg (r : ℝ) : 0 ≤ g r := (hqRange r).1
    have hOne (r : ℝ) (hr : r ∈ Ioc (x:ℝ) (y:ℝ)) : g r = 1 := hqOne (Ioc_subset_Icc_self hr)
    obtain ⟨M,hM,hB⟩ := (hasAnchoredCompactPointSquareBound_of_circular hβ hSq) g hg
    apply integrable_and_tendsto_integral_of_nonnegative_square_bound Q
      (fun n θ => K (A n θ)) (K ∘ C) (fun n => hKm.comp_aemeasurable (hA n))
      (fun _ => ae_of_all _ fun _ => hKn _) (hKm.comp_aemeasurable hC)
      (ae_of_all _ fun _ => hKn _) M hM
    · filter_upwards [hB] with n hn
      have hdom : ∀ᵐ θ ∂Q n, (K (A n θ))^2 ≤ (∑ j : Fin n, g ((n:ℝ)*θ j))^2 := by
        filter_upwards [anchoredMeasure_ae_injective n hβ] with θ hθ
        apply pow_le_pow_left₀ (hKn _) _ 2
        rw [← pointSum_anchoredRawConfiguration hθ]
        exact realCount_le_pointSum_of_one_on _ _ _ g hg hOne
      have hI : Integrable (fun θ => (K (A n θ))^2) (Q n) := by
        apply hn.1.mono' ((hKm.comp_aemeasurable (hA n)).pow_const 2).aestronglyMeasurable
        exact hdom.mono fun θ h => (Real.norm_of_nonneg (sq_nonneg (K (A n θ)))).le.trans h
      exact ⟨hI,(integral_mono_ae hI hn.1 hdom).trans hn.2⟩
    · intro b hb
      let F := nonnegativeTruncation (fun t : ℝ => max 0 t) (fun t => le_max_left _ _)
        (continuous_const.max continuous_id) b hb
      have hF (c : Configuration) : F (K c) = min b (K c) := by
        change min b (max 0 (K c)) = _
        rw [max_eq_right (hKn c)]
      simpa only [K,A,Q,hF,Function.comp_apply] using hLim x y F
  apply anchoredPointTestLimit_of_retained_rank hβ C
  intro f _
  obtain ⟨hI,hT⟩ := integrable_and_tendsto_pointSum_of_rational_interval_means Q A C hA hC hCount f
  refine ⟨hI,hT.congr fun n => ?_⟩
  exact integral_congr_ae ((anchoredMeasure_ae_injective n hβ).mono fun _ hθ =>
    pointSum_anchoredRawConfiguration hθ f)

end SineBetaBKT.CircularPalm
