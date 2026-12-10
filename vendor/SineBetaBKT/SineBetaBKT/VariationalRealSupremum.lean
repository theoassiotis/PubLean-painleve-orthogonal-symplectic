module

public import SineBetaBKT.VariationalSupremumMoments

/-! Passage from the produced continuous supremum moments to arbitrary
finite nonnegative real orders. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators

namespace SineBetaBKT.VariationalRealSupremum
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A higher natural moment controls any smaller nonnegative real moment. -/
lemma integrable_rpow_of_natpower (R : Ω → ℝ) (hRm : Measurable R)
    (hR0 : ∀ ω, 0 ≤ R ω) (n : ℕ) (hRi : Integrable (fun ω => R ω^n) P)
    (r : ℝ) (hr : 0 ≤ r) (hrn : r ≤ (n : ℝ)) :
    Integrable (fun ω => R ω^r) P ∧
      (∫ ω, R ω^r ∂P) ≤ 1+(∫ ω, R ω^n ∂P) := by
  have hb (ω) : R ω^r ≤ 1+R ω^n := by
    by_cases hR1 : R ω ≤ 1
    · exact (Real.rpow_le_one (hR0 ω) hR1 hr).trans
        (le_add_of_nonneg_right (pow_nonneg (hR0 ω) n))
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hR1) hrn
      rw [Real.rpow_natCast] at hh
      exact hh.trans (le_add_of_nonneg_left zero_le_one)
  have hi : Integrable (fun ω => R ω^r) P := by
    apply ((integrable_const (1 : ℝ)).add hRi).mono' (hRm.pow_const r).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hR0 ω) r)]
      exact hb ω
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ ω, 1+R ω^n ∂P := integral_mono hi ((integrable_const (1 : ℝ)).add hRi) hb
    _ = _ := by rw [integral_add (integrable_const (1 : ℝ)) hRi]; simp

/-- The all-even continuous supremum estimates supply every finite real
order, keeping one a.e. event for the full continuum of times. -/
theorem exists_maximum_real_moment (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hmax : ∀ m : ℕ, 1 ≤ m → ∃ R : Ω → ℝ, Measurable R ∧ (∀ ω, 0 ≤ R ω) ∧
      Integrable (fun ω => R ω^(2*m)) P ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖Z t ω‖ ≤ R ω)) (r : ℝ) (hr : 0 ≤ r) :
    ∃ R : Ω → ℝ, Measurable R ∧ (∀ ω, 0 ≤ R ω) ∧
      Integrable (fun ω => R ω^r) P ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖Z t ω‖ ≤ R ω) := by
  let m := ⌈r⌉₊+1
  have hm : 1 ≤ m := by dsimp only [m]; omega
  obtain ⟨R,hRm,hR0,hRi,hbound⟩ := hmax m hm
  have hrm : r ≤ ((2*m : ℕ) : ℝ) := by
    have hc := Nat.le_ceil r
    dsimp only [m]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (⌈r⌉₊ : ℝ) by positivity]
  exact ⟨R,hRm,hR0,(integrable_rpow_of_natpower R hRm hR0 (2*m) hRi r hr hrm).1,hbound⟩

end SineBetaBKT.VariationalRealSupremum
