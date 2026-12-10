import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic

/-!
# Laplace expansion along a block of columns

The row indices assigned to the first column block are summed over explicitly.
This is the determinant expansion used in Bump–Gamburd (47).
-/

noncomputable section

namespace BaileyKeating.Laplace

open Matrix Finset Equiv

variable {R : Type*} [CommRing R] {k n : ℕ}

/-- Keep the first `k` columns on rows in `s`, and the last `n` on the other rows. -/
def selectRows (A : Matrix (Fin (k + n)) (Fin (k + n)) R)
    (s : Finset (Fin (k + n))) : Matrix (Fin (k + n)) (Fin (k + n)) R :=
  fun i j => if i ∈ s then (if j.val < k then A i j else 0)
    else (if j.val < k then 0 else A i j)

theorem det_eq_sum_selectRows (A : Matrix (Fin (k + n)) (Fin (k + n)) R) :
    A.det = ∑ s : Finset (Fin (k + n)), (selectRows A s).det := by
  let a : Matrix (Fin (k + n)) (Fin (k + n)) R :=
    fun i j => if j.val < k then A i j else 0
  let b : Matrix (Fin (k + n)) (Fin (k + n)) R :=
    fun i j => if j.val < k then 0 else A i j
  have hab : a + b = A := by
    ext i j
    change (if j.val < k then A i j else 0) +
      (if j.val < k then 0 else A i j) = A i j
    by_cases h : j.val < k <;> simp [h]
  have h := Matrix.detRowAlternating.toMultilinearMap.map_add_univ a b
  change (a + b).det = ∑ s : Finset (Fin (k + n)), Matrix.det (s.piecewise a b) at h
  rw [hab] at h
  convert h using 1
  apply sum_congr rfl
  intro s _
  congr 1
  ext i j
  change (if i ∈ s then (if j.val < k then A i j else 0)
      else (if j.val < k then 0 else A i j)) = (s.piecewise a b) i j
  by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, a, b]

theorem selectRows_det_eq_zero (A : Matrix (Fin (k + n)) (Fin (k + n)) R)
    (s : Finset (Fin (k + n))) (hs : s.card ≠ k) : (selectRows A s).det = 0 := by
  rw [Matrix.det_apply']
  apply sum_eq_zero
  intro σ _
  suffices h : (∏ j, selectRows A s (σ j) j) = 0 by rw [h, mul_zero]
  by_contra hp
  have hentry (j : Fin (k + n)) : selectRows A s (σ j) j ≠ 0 := by
    intro hz
    exact hp (prod_eq_zero (mem_univ j) hz)
  have hmem (j : Fin (k + n)) : σ j ∈ s ↔ j.val < k := by
    have hj := hentry j
    unfold selectRows at hj
    by_cases hm : σ j ∈ s <;> by_cases hl : j.val < k <;> simp_all
  have heq : s = univ.image (fun j : Fin k => σ (j.castAdd n)) := by
    ext i
    constructor
    · intro hi
      have hlt : (σ.symm i).val < k := (hmem (σ.symm i)).mp (by simpa using hi)
      refine mem_image.mpr ⟨⟨(σ.symm i).val, hlt⟩, mem_univ _, ?_⟩
      have he : (⟨(σ.symm i).val, hlt⟩ : Fin k).castAdd n = σ.symm i := by rfl
      rw [he, σ.apply_symm_apply]
    · rintro hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact (hmem (j.castAdd n)).mpr j.isLt
  apply hs
  rw [heq, card_image_of_injective]
  · exact card_fin k
  · intro i j h
    exact Fin.ext (congrArg (fun a : Fin (k + n) => a.val) (σ.injective h))

/-- A `k`-element selection of degree indices. -/
abbrev Selection (k n : ℕ) := {s : Finset (Fin (k + n)) // s.card = k}

namespace Selection

variable (s : Selection k n)

theorem card_compl : s.valᶜ.card = n := by
  rw [Finset.card_compl, Fintype.card_fin, s.property]
  omega

/-- The selected degree indices first, then their complement; each block is sorted. -/
def shuffle : Perm (Fin (k + n)) :=
  finSumFinEquiv.symm.trans (finSumEquivOfFinset s.property s.card_compl)

@[simp] theorem shuffle_castAdd (i : Fin k) :
    s.shuffle (i.castAdd n) = s.val.orderEmbOfFin s.property i := by
  simp only [shuffle, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumEquivOfFinset_inl]

@[simp] theorem shuffle_natAdd (i : Fin n) :
    s.shuffle (i.natAdd k) = s.valᶜ.orderEmbOfFin s.card_compl i := by
  simp only [shuffle, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumEquivOfFinset_inr]

/-- The minor using the selected rows and the first column block. -/
def firstMinor (A : Matrix (Fin (k + n)) (Fin (k + n)) R) : Matrix (Fin k) (Fin k) R :=
  A.submatrix (s.val.orderEmbOfFin s.property) (Fin.castAdd n)

/-- The minor using the complementary rows and the last column block. -/
def secondMinor (A : Matrix (Fin (k + n)) (Fin (k + n)) R) : Matrix (Fin n) (Fin n) R :=
  A.submatrix (s.valᶜ.orderEmbOfFin s.card_compl) (Fin.natAdd k)

theorem selectRows_det (A : Matrix (Fin (k + n)) (Fin (k + n)) R) :
    (selectRows A s.val).det =
      (Equiv.Perm.sign s.shuffle : ℤ) * (s.firstMinor A).det * (s.secondMinor A).det := by
  have hn (i : Fin n) : s.valᶜ.orderEmbOfFin s.card_compl i ∉ s.val :=
    mem_compl.mp (orderEmbOfFin_mem _ _ i)
  have hcol (j : Fin n) : ¬k + j.val < k := by omega
  have hm : ((selectRows A s.val).submatrix s.shuffle id).submatrix
      finSumFinEquiv finSumFinEquiv =
      fromBlocks (s.firstMinor A) 0 0 (s.secondMinor A) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [submatrix_apply, finSumFinEquiv_apply_left, id_eq, shuffle_castAdd,
          selectRows, orderEmbOfFin_mem, Fin.castAdd_lt, if_true, fromBlocks_apply₁₁, firstMinor]
      | inr j =>
        simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          id_eq, shuffle_castAdd, selectRows, orderEmbOfFin_mem, if_true, Fin.coe_natAdd,
          hcol, if_false, fromBlocks_apply₁₂, Matrix.zero_apply]
    | inr i =>
      cases j with
      | inl j =>
        simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          id_eq, shuffle_natAdd, selectRows, hn, if_false, Fin.castAdd_lt, if_true,
          fromBlocks_apply₂₁, Matrix.zero_apply]
      | inr j =>
        simp only [submatrix_apply, finSumFinEquiv_apply_right, id_eq, shuffle_natAdd,
          selectRows, hn, if_false, Fin.coe_natAdd, hcol,
          fromBlocks_apply₂₂, secondMinor, submatrix_apply]
  have hd := congrArg Matrix.det hm
  rw [det_submatrix_equiv_self, det_permute, det_fromBlocks_zero₂₁] at hd
  have hsign : ((Equiv.Perm.sign s.shuffle : ℤ) : R) *
      ((Equiv.Perm.sign s.shuffle : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  calc
    (selectRows A s.val).det =
        (Equiv.Perm.sign s.shuffle : ℤ) *
          ((Equiv.Perm.sign s.shuffle : ℤ) * (selectRows A s.val).det) := by
      rw [← mul_assoc, hsign, one_mul]
    _ = (Equiv.Perm.sign s.shuffle : ℤ) *
        ((s.firstMinor A).det * (s.secondMinor A).det) := congrArg _ hd
    _ = _ := (mul_assoc _ _ _).symm

end Selection

/-- Laplace expansion with each sorted row selection occurring exactly once. -/
theorem det_eq_sum_minors (A : Matrix (Fin (k + n)) (Fin (k + n)) R) :
    A.det = ∑ s : Selection k n,
      (Equiv.Perm.sign s.shuffle : ℤ) * (s.firstMinor A).det * (s.secondMinor A).det := by
  rw [det_eq_sum_selectRows]
  calc
    (∑ s : Finset (Fin (k + n)), (selectRows A s).det) =
        ∑ s ∈ univ.filter (fun s : Finset (Fin (k + n)) => s.card = k),
          (selectRows A s).det := by
      symm
      apply sum_subset (filter_subset _ _)
      intro s _ hs
      apply selectRows_det_eq_zero A s
      simpa only [mem_filter, mem_univ, true_and] using hs
    _ = ∑ s : Selection k n, (selectRows A s.val).det :=
      sum_subtype _ (by intro s; simp) _
    _ = _ := by
      apply sum_congr rfl
      intro s _
      exact s.selectRows_det A

end BaileyKeating.Laplace
