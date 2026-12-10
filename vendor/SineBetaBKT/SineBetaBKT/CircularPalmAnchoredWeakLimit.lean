module

public import SineBetaBKT.CircularPalmScaling
public import SineBetaBKT.CircularFactorialTestLimit

/-! A vague anchored limit and local square bounds imply the compact
first factorial tests consumed by the Palm identification. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction CompactlySupported ENNReal Topology

namespace SineBetaBKT.CircularPalm

local notation "L" => (2*Real.pi)

theorem isProbabilityMeasure_anchoredMeasure (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (anchoredMeasure n β) := by
  let _ : IsFiniteMeasure (anchoredMeasure n β) := anchoredMeasure_isFinite n hβ
  let _ : IsProbabilityMeasure (circularAngleMeasure (n+1) β) :=
    isProbabilityMeasure_circularAngleMeasure (n+1) hβ
  have h := (measurePreserving_taggedCircular n hβ).map_eq
  have hm := congrArg (fun μ : Measure (ℝ × (Fin n → ℝ)) => μ univ) h
  rw [Measure.map_apply (measurePreserving_taggedCircular n hβ).measurable MeasurableSet.univ,
    preimage_univ, measure_univ, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at hm
  exact ⟨hm.symm⟩

theorem anchoredMeasure_ae_injective (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ θ ∂anchoredMeasure n β, Function.Injective θ := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (continuous_anchoredWeight n hβ).measurable.ennreal_ofReal).mpr
  exact ae_of_all _ fun θ hθ => circularWeight_ne_zero_injective hβ (fun hz => hθ (by
    rw [anchoredWeight_eq, hz, mul_zero, ENNReal.ofReal_zero]))

/-- The raw anchored configuration at retained rank, with its points
at the positions `n θⱼ` on the principal angle interval. -/
def anchoredRawConfiguration (n : ℕ) (θ : Fin n → ℝ) : Configuration :=
  circularConfiguration n (fun j => L*θ j)

theorem pointSum_anchoredRawConfiguration {n : ℕ} {θ : Fin n → ℝ} (hθ : Function.Injective θ)
    (f : ℝ →C_c ℝ) :
    pointSum f (anchoredRawConfiguration n θ) = ∑ j : Fin n, f ((n:ℝ)*θ j) := by
  unfold anchoredRawConfiguration
  rw [pointSum_circularConfiguration_of_injective (fun j k h => hθ (mul_left_cancel₀ Real.two_pi_pos.ne' h))]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  field_simp [Real.two_pi_pos.ne']

/-- Bounded continuous tests of the raw configurations at the
published retained-rank scale. -/
def HasAnchoredVagueLimit {Ω : Type*} [MeasurableSpace Ω] (β : ℝ)
    (μ : Measure Ω) (C : Ω → Configuration) : Prop :=
  ∀ F : Configuration →ᵇ ℝ,
    Tendsto (fun n : ℕ => ∫ θ, F (anchoredRawConfiguration n θ) ∂anchoredMeasure n β)
      atTop (𝓝 (∫ w, F (C w) ∂μ))

/-- A square bound for a compact first test at the retained-rank
dilation, expressed directly on the finite labelled angles. -/
def HasAnchoredCompactPointSquareBound (β : ℝ) : Prop :=
  ∀ f : ℝ →C_c ℝ, (∀ r, 0 ≤ f r) →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      Integrable (fun θ => (∑ j : Fin n, f ((n:ℝ)*θ j))^2) (anchoredMeasure n β) ∧
      (∫ θ, (∑ j : Fin n, f ((n:ℝ)*θ j))^2 ∂anchoredMeasure n β) ≤ M

theorem anchoredPointTestLimit_of_vague_and_squareBounds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 < β) {C : Ω → Configuration} (hC : AEMeasurable C μ)
    (hLim : HasAnchoredVagueLimit β μ C) (hSq : HasAnchoredCompactPointSquareBound β) :
    HasAnchoredPointTestLimit β μ C := by
  apply anchoredPointTestLimit_of_retained_rank hβ C
  intro f hf
  let X (n : ℕ) (θ : Fin n → ℝ) := ∑ j : Fin n, f ((n:ℝ)*θ j)
  let Y := pointSum f
  let μn (n : ℕ) := anchoredMeasure n β
  let _ : ∀ n, IsProbabilityMeasure (μn n) := fun n => isProbabilityMeasure_anchoredMeasure n hβ
  have hY (c : Configuration) : 0 ≤ Y c := tsum_nonneg (fun r => hf r)
  have hYm : Continuous Y := continuous_pointSum f
  have hXm (n : ℕ) : Continuous (X n) := by
    apply continuous_finsetSum
    intro j _
    exact f.continuous.comp (continuous_const.mul (continuous_apply j))
  obtain ⟨M,hM,hbound⟩ := hSq f hf
  apply integrable_and_tendsto_integral_of_nonnegative_square_bound μn X (Y ∘ C)
    (fun n => (hXm n).measurable.aemeasurable) (fun n => ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => hf _)
    (hYm.measurable.comp_aemeasurable hC) (ae_of_all _ fun w => hY (C w)) M hM hbound
  intro b hb
  apply (hLim (nonnegativeTruncation Y hY hYm b hb)).congr
  intro n
  apply integral_congr_ae
  filter_upwards [anchoredMeasure_ae_injective n hβ] with θ hθ
  change min b (pointSum f (anchoredRawConfiguration n θ)) = min b (X n θ)
  rw [pointSum_anchoredRawConfiguration hθ]

end SineBetaBKT.CircularPalm
