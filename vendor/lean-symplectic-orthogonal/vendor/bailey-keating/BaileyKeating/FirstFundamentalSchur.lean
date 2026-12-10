import BaileyKeating.WeylRegularDensity
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The first fundamental symplectic GT character

Multiplication of the Weyl denominator by the sum of the spectral coordinates
raises its first degree. All other raised or lowered rows have zero determinant.
Density then gives the GT identity at all complex unit parameters.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Matrix Finset

variable {K : Type*} [Field K]

/-- The partition `(1,0,...,0)` in positive rank. -/
def firstFundamentalSignature (m : ℕ) : RectanglePartition (m + 1) 1 :=
  ⟨fun i => if i.val = 0 then 1 else 0, by
    intro i j hij
    by_cases hj : j.val = 0
    · have hi : i.val = 0 := by have := Fin.le_iff_val_le_val.mp hij; omega
      simp only [hi, hj, ite_true, le_refl]
    · simp only [hj, ite_false]
      exact Fin.zero_le _⟩

/-- A cofactor identity with an arbitrary weight on each column. -/
theorem sum_det_updateRow_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (s : ι → K) :
    (∑ i, (A.updateRow i (fun j => s j * A i j)).det) = (∑ j, s j) * A.det := by
  simp only [← cramer_transpose_apply, cramer_eq_adjugate_mulVec,
    Matrix.mulVec, dotProduct, ← adjugate_transpose, transpose_apply]
  rw [sum_comm]
  calc
    (∑ j, ∑ i, A.adjugate j i * (s j * A i j)) =
        ∑ j, s j * (∑ i, A i j * A.adjugate j i) := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = (∑ j, s j) * A.det := by
      simp_rw [← det_eq_sum_mul_adjugate_col]
      rw [sum_mul]

theorem weylDenominator_lower_row_det {m : ℕ} (x : Fin (m + 1) → Kˣ)
    (i : Fin (m + 1)) :
    ((weylDenominator x).updateRow i
      (fun j => powerDifference (m + 1 - i.val - 1) (x j))).det = 0 := by
  by_cases hi : i.val < m
  · let t : Fin (m + 1) := ⟨i.val + 1, by omega⟩
    have ht : t ≠ i := by intro h; have := congrArg Fin.val h; dsimp [t] at this; omega
    have he : (fun j => powerDifference (m + 1 - i.val - 1) (x j)) =
        weylDenominator x t := by
      funext j
      unfold weylDenominator powerDifference
      dsimp [t]
      congr 2
    rw [he]
    exact det_updateRow_eq_zero ht
  · have he : (fun j => powerDifference (m + 1 - i.val - 1) (x j)) = 0 := by
      have hi' : m + 1 - i.val - 1 = 0 := by have := i.isLt; omega
      funext j
      simp only [hi', powerDifference_zero, Pi.zero_apply]
    rw [he]
    exact det_eq_zero_of_row_eq_zero i (by simp)

theorem weylDenominator_raise_row_det {m : ℕ} (x : Fin (m + 1) → Kˣ)
    (i : Fin (m + 1)) (hi : i ≠ 0) :
    ((weylDenominator x).updateRow i
      (fun j => powerDifference (m + 1 - i.val + 1) (x j))).det = 0 := by
  have hip : 0 < i.val := by
    have hn : i.val ≠ 0 := by intro h; exact hi (Fin.ext h)
    omega
  let t : Fin (m + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
  have ht : t ≠ i := by intro h; have := congrArg Fin.val h; dsimp [t] at this; omega
  have he : (fun j => powerDifference (m + 1 - i.val + 1) (x j)) =
      weylDenominator x t := by
    funext j
    unfold weylDenominator powerDifference
    dsimp [t]
    congr 2 <;> have := i.isLt <;> omega
  rw [he]
  exact det_updateRow_eq_zero ht

theorem firstFundamental_alternant {m : ℕ} (x : Fin (m + 1) → Kˣ) :
    (characterAlternant (firstFundamentalSignature m) x).det =
      (∑ j, spectralCoordinate x j) * (weylDenominator x).det := by
  have hrow (i : Fin (m + 1)) :
      (fun j => spectralCoordinate x j * weylDenominator x i j) =
        (fun j => powerDifference (m + 1 - i.val + 1) (x j)) +
        (fun j => powerDifference (m + 1 - i.val - 1) (x j)) := by
    funext j
    have ha : m + 1 - i.val - 1 + 1 = m + 1 - i.val := by have := i.isLt; omega
    have hb : m + 1 - i.val - 1 + 2 = m + 1 - i.val + 1 := by have := i.isLt; omega
    simpa only [ha, hb, spectralCoordinate, weylDenominator, Matrix.of_apply,
      powerDifference, Pi.add_apply] using powerDifference_spectral (m + 1 - i.val - 1) (x j)
  have hmat : characterAlternant (firstFundamentalSignature m) x =
      (weylDenominator x).updateRow 0 (fun j => powerDifference (m + 2) (x j)) := by
    ext i j
    by_cases hi : i = 0
    · subst i
      simp [characterAlternant, firstFundamentalSignature, powerDifference]
      rw [show 1 + (m + 1) = m + 2 by omega]
    · simp [characterAlternant, firstFundamentalSignature, powerDifference,
        weylDenominator, hi]
  rw [← sum_det_updateRow_mul]
  simp_rw [hrow, det_updateRow_add, weylDenominator_lower_row_det, add_zero]
  rw [sum_eq_single (0 : Fin (m + 1))]
  · rw [hmat]
    simp only [Fin.val_zero, Nat.sub_zero]
  · intro i _ hi
    exact weylDenominator_raise_row_det x i hi
  · simp

/-- The first fundamental GT sum is the defining torus character, on all units. -/
theorem gtSymplecticSchur_firstFundamental (m : ℕ) (x : Fin (m + 1) → ℂˣ) :
    gtSymplecticSchur (firstFundamentalSignature m) x = ∑ j, spectralCoordinate x j := by
  have he : gtSymplecticSchur (firstFundamentalSignature m) =
      (fun y : Fin (m + 1) → ℂˣ => ∑ j, spectralCoordinate y j) := by
    have hc : Continuous (fun y : Fin (m + 1) → ℂˣ => ∑ j, spectralCoordinate y j) := by
      apply continuous_finset_sum
      intro j _
      have hv : Continuous (fun y : Fin (m + 1) → ℂˣ => (y j : ℂ)) :=
        Units.continuous_val.comp (continuous_apply j)
      exact hv.add (hv.inv₀ (fun y => Units.ne_zero (y j)))
    apply weyl_regular_ext (continuous_gtSymplecticSchur _) hc
    intro y hy
    apply mul_left_cancel₀ hy
    rw [gtSymplecticSchur_alternant, firstFundamental_alternant, mul_comm]
  exact congrFun he x

end BaileyKeating.TypeC
