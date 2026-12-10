module

public import SineBetaBKT.PhaseEntranceInputs

/-! Recenter a two-sided complex driving process on a real time window.
Use the sigma algebra of past increments, which does not include the
future information in Brownian levels anchored at time zero. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SineBetaBKT.PhaseEntranceFuture

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- All increments whose right endpoints lie in the past of `t`. -/
abbrev incrementPast (W : ℝ → Ω → ℂ) (t : ℝ) : MeasurableSpace Ω :=
  ⨆ p : {p : ℝ × ℝ // p.1 ≤ p.2 ∧ p.2 ≤ t},
    MeasurableSpace.comap (fun w => W p.val.2 w - W p.val.1 w) (borel ℂ)

omit mΩ in
theorem incrementPast_mono (W : ℝ → Ω → ℂ) : Monotone (incrementPast W) := by
  intro t s hts
  apply iSup_le
  intro p
  exact le_iSup (fun q : {q : ℝ × ℝ // q.1 ≤ q.2 ∧ q.2 ≤ s} =>
    MeasurableSpace.comap (fun w => W q.val.2 w - W q.val.1 w) (borel ℂ))
    ⟨p.val, p.2.1, p.2.2.trans hts⟩

theorem incrementPast_le (W : ℝ → Ω → ℂ) (hW : ∀ t, Measurable (W t)) (t : ℝ) :
    incrementPast W t ≤ mΩ := by
  apply iSup_le
  intro p
  exact ((hW p.val.2).sub (hW p.val.1)).comap_le

omit mΩ in
theorem increment_measurable_past (W : ℝ → Ω → ℂ) {u v t : ℝ} (huv : u ≤ v) (hvt : v ≤ t) :
    Measurable[incrementPast W t] (fun w => W v w - W u w) := by
  exact (comap_measurable (fun w => W v w - W u w)).mono
    (le_iSup (fun q : {q : ℝ × ℝ // q.1 ≤ q.2 ∧ q.2 ≤ t} =>
      MeasurableSpace.comap (fun w => W q.val.2 w - W q.val.1 w) (borel ℂ)) ⟨(u,v),huv,hvt⟩) le_rfl

omit mΩ in
/-- It is enough to generate the past by increments ending at the
observation time. This also applies at negative observation times. -/
theorem incrementPast_eq_endpoint (W : ℝ → Ω → ℂ) (t : ℝ) :
    incrementPast W t = ⨆ u : {u : ℝ // u ≤ t},
      MeasurableSpace.comap (fun w => W t w - W u.val w) (borel ℂ) := by
  let m : MeasurableSpace Ω := ⨆ u : {u : ℝ // u ≤ t},
    MeasurableSpace.comap (fun w => W t w - W u.val w) (borel ℂ)
  have hEnd (u : ℝ) (hu : u ≤ t) : Measurable[m] (fun w => W t w - W u w) :=
    (comap_measurable (fun w => W t w - W u w)).mono
      (le_iSup (fun r : {r : ℝ // r ≤ t} =>
        MeasurableSpace.comap (fun w => W t w - W r.val w) (borel ℂ)) ⟨u,hu⟩) le_rfl
  change incrementPast W t = m
  apply le_antisymm
  · apply iSup_le
    intro p
    apply Measurable.comap_le
    convert (hEnd p.val.1 (p.property.1.trans p.property.2)).sub
      (hEnd p.val.2 p.property.2) using 1
    funext w
    simp only [Pi.sub_apply]
    ring
  · apply iSup_le
    intro u
    exact (increment_measurable_past W u.property le_rfl).comap_le

/-- The raw past filtration on nonnegative elapsed time after `s`. -/
def incrementFiltration (W : ℝ → Ω → ℂ) (hW : ∀ t, Measurable (W t)) (s : ℝ) :
    Filtration ℝ≥0 mΩ where
  seq t := incrementPast W (s+(t:ℝ))
  mono' _ _ h := incrementPast_mono W (add_le_add_right (NNReal.coe_le_coe.2 h) s)
  le' t := incrementPast_le W hW (s+(t:ℝ))

/-- Complex increments starting at `s`, evaluated in elapsed time. -/
def recentered (W : ℝ → Ω → ℂ) (s : ℝ) (t : ℝ≥0) (w : Ω) : ℂ :=
  W (s + (t:ℝ)) w - W s w

omit mΩ in
theorem recentered_zero (W : ℝ → Ω → ℂ) (s : ℝ) (w : Ω) : recentered W s 0 w = 0 := by
  simp [recentered]

omit mΩ in
theorem recentered_sub (W : ℝ → Ω → ℂ) (s : ℝ) (u v : ℝ≥0) (w : Ω) :
    recentered W s v w - recentered W s u w = W (s+(v:ℝ)) w-W (s+(u:ℝ)) w := by
  unfold recentered
  ring

omit mΩ in
theorem recentered_measurable_past (W : ℝ → Ω → ℂ) (s : ℝ) {t u : ℝ≥0} (h : u ≤ t) :
    Measurable[incrementPast W (s+(t:ℝ))] (recentered W s u) :=
  increment_measurable_past W (le_add_of_nonneg_right u.coe_nonneg)
    (add_le_add_right (NNReal.coe_le_coe.2 h) s)

end SineBetaBKT.PhaseEntranceFuture
