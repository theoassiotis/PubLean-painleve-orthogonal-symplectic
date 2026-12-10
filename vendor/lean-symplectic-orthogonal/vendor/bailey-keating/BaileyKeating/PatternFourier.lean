import BaileyKeating.Counting
import BaileyKeating.SymplecticMoments

/-!
# Angular projection of the symplectic pattern generating function

This proves the count-extraction half of Proposition 4.1 directly. The separate
Haar/character identity is still needed to identify this finite generating
function with the average of actual characteristic polynomials.
-/

noncomputable section

namespace BaileyKeating.Analytic

open MeasureTheory Finset
open scoped Real

local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev RectSp (N k β : ℕ) := {x : Grid // RectPattern (2 * (k * β)) N x}

noncomputable instance rectSp_fintype (N k β : ℕ) : Fintype (RectSp N k β) :=
  Fintype.ofFinite _

def frequency {N k β : ℕ} (p : RectSp N k β) (i : Fin k) : ℤ :=
  block p.val ((2 * i.val + 1) * β) β - block p.val (2 * i.val * β) β

def patternPhase {N k β : ℕ} (p : RectSp N k β) (θ : Fin k → Angle) : ℂ :=
  ∏ i, fourier (frequency p i) (θ i)

/-- The paper's finite GT weight sum after the repeated-phase substitution. -/
def patternGenerating (N k β : ℕ) (θ : Fin k → Angle) : ℂ :=
  ∑ p : RectSp N k β, patternPhase p θ

theorem integral_fourier (n : ℤ) :
    (∫ θ : Angle, fourier n θ ∂angleHaar) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [angleHaar]
  · rw [if_neg hn]
    exact integral_eq_zero_of_add_right_eq_neg (μ := angleHaar)
      (fourier_add_half_inv_index hn (show 0 < (2 * π : ℝ) by positivity))

theorem balanced_iff_frequency_zero {N k β : ℕ} (p : RectSp N k β) :
    Balanced k β p.val ↔ ∀ i : Fin k, frequency p i = 0 := by
  constructor
  · intro h i
    exact sub_eq_zero.mpr (h i.val i.isLt).symm
  · intro h i hi
    exact (sub_eq_zero.mp (h ⟨i, hi⟩)).symm

theorem continuous_patternPhase {N k β : ℕ} (p : RectSp N k β) :
    Continuous (patternPhase p) :=
  continuous_finset_prod _ fun i _ => (fourier (frequency p i)).continuous.comp (continuous_apply i)

theorem integral_patternPhase {N k β : ℕ} (p : RectSp N k β) :
    (∫ θ, patternPhase p θ ∂torusHaar k) = if Balanced k β p.val then 1 else 0 := by
  classical
  change (∫ θ : Fin k → Angle, ∏ i, fourier (frequency p i) (θ i)
    ∂Measure.pi fun _ => angleHaar) = _
  rw [integral_fintype_prod_eq_prod]
  simp_rw [integral_fourier]
  by_cases hb : Balanced k β p.val
  · simp only [if_pos hb]
    have hz := (balanced_iff_frequency_zero p).mp hb
    simp only [hz, if_true, prod_const_one]
  · rw [if_neg hb]
    have hn : ¬ ∀ i : Fin k, frequency p i = 0 :=
      fun h => hb ((balanced_iff_frequency_zero p).mpr h)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Exact Fourier projection onto the constrained patterns. -/
theorem integral_patternGenerating (N k β : ℕ) :
    (∫ θ, patternGenerating N k β θ ∂torusHaar k) = (Nat.card (GTSp N k β) : ℂ) := by
  classical
  unfold patternGenerating
  rw [integral_finset_sum]
  · simp_rw [integral_patternPhase]
    rw [Nat.card_eq_fintype_card]
    change (∑ p : RectSp N k β, if Balanced k β p.val then (1 : ℂ) else 0) =
      (Fintype.card {p : RectSp N k β // Balanced k β p.val} : ℂ)
    rw [Fintype.card_subtype]
    exact sum_boole _ _
  · intro p _
    exact (continuous_patternPhase p).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem integral_patternGenerating_arrays (N k β : ℕ) :
    (∫ θ, patternGenerating N k β θ ∂torusHaar k) = (Nat.card (PrintedISp N k β) : ℂ) := by
  rw [integral_patternGenerating, printed_count_eq]

/-- An individual Fourier character is exactly the corresponding Laurent power. -/
theorem phase_zpow (n : ℤ) (θ : Angle) : phase θ ^ n = fourier n θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    rw [phase_coe, fourier_coe_apply, ← Complex.exp_int_mul]
    congr 1
    have hp : (((2 * Real.pi : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    apply (eq_div_iff hp).mpr
    push_cast
    ring

theorem fourier_sum (s : Finset ℕ) (f : ℕ → ℤ) (θ : Angle) :
    fourier (∑ t ∈ s, f t) θ = ∏ t ∈ s, fourier (f t) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, fourier_add, ih]

/-- Expanded weight product used in the paper's angular integration argument. -/
theorem patternPhase_eq_weightProduct {N k β : ℕ} (p : RectSp N k β)
    (θ : Fin k → Angle) :
    patternPhase p θ = ∏ i : Fin k,
      (∏ t ∈ range β, fourier (-weight p.val (2 * i.val * β + t + 1)) (θ i)) *
      (∏ t ∈ range β, fourier (weight p.val ((2 * i.val + 1) * β + t + 1)) (θ i)) := by
  apply prod_congr rfl
  intro i _
  rw [← fourier_sum, ← fourier_sum, ← fourier_add]
  unfold frequency block
  rw [sum_neg_distrib]
  exact congrArg (fun n : ℤ => fourier n (θ i)) (by ring)

end BaileyKeating.Analytic
