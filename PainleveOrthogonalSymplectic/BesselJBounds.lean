module

public import CauchyMoments.BesselInfinityBound
public import CauchyMoments.BesselZeroBound
public import InverseWishart.Kernels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real Bessel bounds for Lemma 5.1, in the kernel's normalization. -/

@[expose] public section

namespace PainleveOrthogonalSymplectic

open InverseWishart

theorem exists_besselJ_bound_zero (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → |besselJ a x| ≤ C * x ^ a :=
  CauchyMoments.exists_realBesselJ_bound_zero a

private theorem besselJ_recurrence (a x : ℝ) (ha : -1 < a) (hx : 0 < x) :
    besselJ a x = 2 * (a + 1) / x * besselJ (a + 1) x - besselJ (a + 2) x := by
  change CauchyMoments.realBesselJ a x =
    2 * (a + 1) / x * CauchyMoments.realBesselJ (a + 1) x -
      CauchyMoments.realBesselJ (a + 2) x
  apply Complex.ofReal_injective
  push_cast
  rw [CauchyMoments.realBesselJ_coe _ _ hx, CauchyMoments.realBesselJ_coe _ _ hx,
    CauchyMoments.realBesselJ_coe _ _ hx]
  push_cast
  exact CauchyMoments.besselJ_recurrence _ _ (by simp; linarith)
    (Complex.ofReal_ne_zero.mpr hx.ne')

/-- The large-argument bound extends to every Jacobi shape by the adjacent-order recurrence. -/
theorem exists_besselJ_sq_bound_infty (a : ℝ) (ha : -1 < a) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧
      ∀ x : ℝ, R ≤ x → x * (besselJ a x) ^ 2 ≤ C := by
  obtain ⟨R₁, C₁, hR₁, hC₁, h₁⟩ :=
    CauchyMoments.exists_realBesselJ_sq_bound_infty (a + 1) (by linarith)
  obtain ⟨R₂, C₂, hR₂, hC₂, h₂⟩ :=
    CauchyMoments.exists_realBesselJ_sq_bound_infty (a + 2) (by linarith)
  let A : ℝ := 2 * (a + 1)
  refine ⟨max R₁ R₂, 2 * (A ^ 2 * C₁ + C₂), hR₁.trans (le_max_left _ _),
    by positivity, ?_⟩
  intro x hx
  have hx₁ := (le_max_left R₁ R₂).trans hx
  have hx₂ := (le_max_right R₁ R₂).trans hx
  have hxone := hR₁.trans hx₁
  have hxpos := zero_lt_one.trans_le hxone
  have hcoef : (A / x) ^ 2 ≤ A ^ 2 := by
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg (x - 1)])
  have hb₁ : x * (besselJ (a + 1) x) ^ 2 ≤ C₁ := h₁ x hx₁
  have hb₂ : x * (besselJ (a + 2) x) ^ 2 ≤ C₂ := h₂ x hx₂
  have hfirst : (A / x) ^ 2 * (x * (besselJ (a + 1) x) ^ 2) ≤ A ^ 2 * C₁ :=
    mul_le_mul hcoef hb₁ (by positivity) (sq_nonneg _)
  rw [besselJ_recurrence a x ha hxpos]
  change x * (A / x * besselJ (a + 1) x - besselJ (a + 2) x) ^ 2 ≤ _
  calc
    _ ≤ x * (2 * ((A / x * besselJ (a + 1) x) ^ 2 + (besselJ (a + 2) x) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hxpos.le
      nlinarith [sq_nonneg (A / x * besselJ (a + 1) x + besselJ (a + 2) x)]
    _ = 2 * ((A / x) ^ 2 * (x * (besselJ (a + 1) x) ^ 2) +
        x * (besselJ (a + 2) x) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hfirst hb₂) (by norm_num)

end PainleveOrthogonalSymplectic
