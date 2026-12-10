import BaileyKeating.SymplecticBlocks
import BaileyKeating.UnitaryVectorExtension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Normalizing each symplectic coordinate pair -/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix

def pairRadius (a b : ℂ) : ℝ := Real.sqrt (Complex.normSq a + Complex.normSq b)

theorem pairRadius_nonneg (a b : ℂ) : 0 ≤ pairRadius a b := Real.sqrt_nonneg _

theorem pairRadius_sq (a b : ℂ) : pairRadius a b ^ 2 = Complex.normSq a + Complex.normSq b :=
  Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b))

theorem pairRadius_zero (a b : ℂ) (h : pairRadius a b = 0) : a = 0 ∧ b = 0 := by
  have hs := pairRadius_sq a b
  rw [h] at hs
  have ha : Complex.normSq a = 0 := by nlinarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
  have hb : Complex.normSq b = 0 := by nlinarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
  exact ⟨Complex.normSq_eq_zero.mp ha, Complex.normSq_eq_zero.mp hb⟩

def pairUnitA (a b : ℂ) : ℂ := if pairRadius a b = 0 then 1 else a / (pairRadius a b : ℂ)
def pairUnitB (a b : ℂ) : ℂ := if pairRadius a b = 0 then 0 else b / (pairRadius a b : ℂ)

theorem pairUnit_norm (a b : ℂ) :
    star (pairUnitA a b) * pairUnitA a b + star (pairUnitB a b) * pairUnitB a b = 1 := by
  by_cases h : pairRadius a b = 0
  · simp [pairUnitA, pairUnitB, h]
  · have hr : (pairRadius a b : ℂ) ≠ 0 := by exact_mod_cast h
    have hn : star a * a + star b * b = (pairRadius a b : ℂ) ^ 2 := by
      change (starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b = _
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
        ← Complex.ofReal_add, ← Complex.ofReal_pow, pairRadius_sq]
    simp only [pairUnitA, pairUnitB, if_neg h, star_div₀]
    have hs : star (pairRadius a b : ℂ) = (pairRadius a b : ℂ) := by simp
    rw [hs]
    field_simp
    linear_combination hn

theorem pairUnitA_mul_radius (a b : ℂ) : pairUnitA a b * (pairRadius a b : ℂ) = a := by
  by_cases h : pairRadius a b = 0
  · simp [pairUnitA, (pairRadius_zero a b h).1]
  · simp only [pairUnitA, if_neg h]
    exact div_mul_cancel₀ a (by exact_mod_cast h)

theorem pairUnitB_mul_radius (a b : ℂ) : pairUnitB a b * (pairRadius a b : ℂ) = b := by
  by_cases h : pairRadius a b = 0
  · simp [pairUnitB, (pairRadius_zero a b h).2]
  · simp only [pairUnitB, if_neg h]
    exact div_mul_cancel₀ b (by exact_mod_cast h)

/-- Independent two-coordinate rotations reconstruct every vector from real upper radii. -/
theorem spPairBlock_reconstruct {N : ℕ} (v : SpVector N) :
    let a := fun i => pairUnitA (v (Sum.inl i)) (v (Sum.inr i))
    let b := fun i => pairUnitB (v (Sum.inl i)) (v (Sum.inr i))
    let r := fun i => (pairRadius (v (Sum.inl i)) (v (Sum.inr i)) : ℂ)
    spMatrix (spPairBlock a b (fun _ => pairUnit_norm _ _)) *ᵥ Sum.elim r 0 = v := by
  dsimp only
  rw [spPairBlock_mulVec]
  ext i
  rcases i with i | i <;>
    simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero, Sum.elim_inl, Sum.elim_inr]
  · exact pairUnitA_mul_radius _ _
  · exact pairUnitB_mul_radius _ _

end BaileyKeating.Analytic
