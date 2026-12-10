import BaileyKeating.OrthogonalWeights
import BaileyKeating.PatternFourier

/-! # Exact angular projection of the finite orthogonal pattern sum

This is the count-extraction part of Proposition 5.1. The orthogonal
Haar/character identity is a separate, still required theorem.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open MeasureTheory Finset BaileyKeating.Analytic
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def patternPhase {N k β : ℕ} (p : RectangularPatterns (2*(k*β)) N) (θ : Fin k → Angle) : ℂ :=
  ∏ i, fourier (frequency p i) (θ i)

def patternGenerating (N k β : ℕ) (θ : Fin k → Angle) : ℂ :=
  ∑ p : RectangularPatterns (2*(k*β)) N, patternPhase p θ

theorem continuous_patternPhase {N k β : ℕ} (p : RectangularPatterns (2*(k*β)) N) :
    Continuous (patternPhase p) :=
  continuous_finset_prod _ (fun i _ => (fourier (frequency p i)).continuous.comp (continuous_apply i))

theorem integral_patternPhase {N k β : ℕ} (p : RectangularPatterns (2*(k*β)) N) :
    (∫ θ, patternPhase p θ ∂torusHaar k)=if Balanced k β p.val then 1 else 0 := by
  classical
  change (∫ θ : Fin k → Angle, ∏ i, fourier (frequency p i) (θ i)
    ∂Measure.pi fun _ => angleHaar)=_
  rw [integral_fintype_prod_eq_prod]
  simp_rw [integral_fourier]
  by_cases hb : Balanced k β p.val
  · simp only [if_pos hb]
    have hz := (balanced_iff_frequency_zero p).mp hb
    simp only [hz,if_true,prod_const_one]
  · rw [if_neg hb]
    have hn : ¬ ∀ i : Fin k, frequency p i=0 := fun h => hb ((balanced_iff_frequency_zero p).mpr h)
    obtain ⟨i,hi⟩ := not_forall.mp hn
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem integral_patternGenerating (N k β : ℕ) :
    (∫ θ, patternGenerating N k β θ ∂torusHaar k)=(Nat.card (GT N k β) : ℂ) := by
  classical
  unfold patternGenerating
  rw [integral_finset_sum]
  · simp_rw [integral_patternPhase]
    rw [Nat.card_eq_fintype_card]
    change (∑ p : RectangularPatterns (2*(k*β)) N, if Balanced k β p.val then (1 : ℂ) else 0)=
      (Fintype.card {p : RectangularPatterns (2*(k*β)) N // Balanced k β p.val} : ℂ)
    rw [Fintype.card_subtype]
    exact sum_boole _ _
  · intro p _
    exact (continuous_patternPhase p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def rectangularOrthogonalSchur (N M : ℕ) (x : Fin M → ℂˣ) : ℂ :=
  ∑ p : RectangularPatterns M N, ∏ j : Fin M, (x j : ℂ)^weight p.val (j.val+1)

end BaileyKeating.Orthogonal
