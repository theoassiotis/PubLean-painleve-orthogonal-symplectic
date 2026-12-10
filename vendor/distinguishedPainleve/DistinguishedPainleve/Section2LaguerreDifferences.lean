import DistinguishedPainleve.Section2ClassicalLaguerre
import Mathlib.LinearAlgebra.Matrix.Block

/-! The determinant-preserving differences of the Laguerre rows and columns
in (61) of arXiv:2009.04760v3. -/

open Finset Function Polynomial
open scoped BigOperators

namespace DistinguishedPainleve

noncomputable section

private def forwardDifference : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ where
  toFun f k := f (k + 1) - f k
  map_add' f g := by ext k; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext k; simp [mul_sub]

private theorem forwardDifference_succ (r : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    (forwardDifference ^ (r + 1)) f a =
      (forwardDifference ^ r) f (a + 1) - (forwardDifference ^ r) f a := by
  rw [pow_succ']
  rfl

private theorem apply_differences_congr (r a : ℕ) {f g : ℕ → ℝ}
    (h : ∀ k, a ≤ k → k ≤ a + r → f k = g k) :
    (forwardDifference ^ r) f a = (forwardDifference ^ r) g a := by
  induction r generalizing a with
  | zero => simpa using h a le_rfl (by omega)
  | succ r ih =>
    rw [forwardDifference_succ, forwardDifference_succ,
      ih (a + 1) (fun k hk hk' => h k (by omega) (by omega)),
      ih a (fun k hk hk' => h k hk (by omega))]

private def unitSample (j : ℕ) (k : ℕ) : ℝ := if k = j then 1 else 0

private theorem apply_differences_unitSample_of_lt (r a j : ℕ) (hj : a + r < j) :
    (forwardDifference ^ r) (unitSample j) a = 0 := by
  have h := apply_differences_congr r a (f := unitSample j) (g := 0)
    (fun k _ hk => by simp [unitSample, show k ≠ j by omega])
  simpa using h

private theorem apply_differences_unitSample_last (r a : ℕ) :
    (forwardDifference ^ r) (unitSample (a + r)) a = 1 := by
  induction r generalizing a with
  | zero => simp [unitSample]
  | succ r ih =>
    rw [forwardDifference_succ, apply_differences_unitSample_of_lt r a _ (by omega), sub_zero]
    simpa only [show a + (r + 1) = (a + 1) + r by omega] using ih (a + 1)

private theorem det_forwardDifference_rows {s : ℕ} (f : ℕ → Fin s → ℝ) :
    (Matrix.of (fun i j : Fin s => (forwardDifference ^ i.val) (fun k => f k j) 0)).det =
      (Matrix.of (fun i j : Fin s => f i.val j)).det := by
  let C : Matrix (Fin s) (Fin s) ℝ := Matrix.of (fun i j =>
    (forwardDifference ^ i.val) (unitSample j.val) 0)
  let M : Matrix (Fin s) (Fin s) ℝ := Matrix.of (fun i j => f i.val j)
  have hCM : Matrix.of (fun i j : Fin s => (forwardDifference ^ i.val) (fun k => f k j) 0) = C * M := by
    ext i j
    have he : (forwardDifference ^ i.val) (fun k => f k j) 0 =
        (forwardDifference ^ i.val) (∑ k : Fin s, f k.val j • unitSample k.val) 0 := by
      apply apply_differences_congr
      intro k _ hk
      have hks : k < s := lt_of_le_of_lt (by simpa using hk) i.isLt
      let a : Fin s := ⟨k, hks⟩
      rw [Finset.sum_apply, Finset.sum_eq_single a]
      · simp [unitSample, a]
      · intro b _ hba
        have hne : k ≠ b.val := fun h => hba (Fin.ext h.symm)
        simp [unitSample, hne]
      · simp
    rw [Matrix.of_apply, he, map_sum, Finset.sum_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, C, M, Matrix.of_apply]
      exact mul_comm _ _
  have hTri : C.IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    exact apply_differences_unitSample_of_lt _ _ _ (by simpa using hij')
  have hC : C.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hTri]
    have hdiag (i : Fin s) : C i i = 1 := by
      simpa [C] using apply_differences_unitSample_last i.val 0
    simp [hdiag]
  rw [hCM, Matrix.det_mul, hC, one_mul]

private theorem laguerreDifferences_increasing (r a m : ℕ) (hr : r ≤ m) (x : ℝ) (k : ℕ) :
    (forwardDifference ^ r) (fun l => (classicalLaguerre m (a + l)).eval x) k =
      (classicalLaguerre (m - r) (a + k + r)).eval x := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ m := by omega
    have harg : m - r = m - (r + 1) + 1 := by omega
    rw [forwardDifference_succ, ih hr', ih hr', harg,
      show a + (k + 1) + r = a + k + r + 1 by omega, classicalLaguerre_succ,
      Polynomial.eval_add, add_sub_cancel_right, show a + k + (r + 1) = a + k + r + 1 by omega]

private theorem laguerreDifferences_decreasing (r a m : ℕ) (hr : r ≤ m) (x : ℝ) (k : ℕ)
    (hk : k + r ≤ a) :
    (forwardDifference ^ r) (fun l => (classicalLaguerre m (a - l)).eval x) k =
      (-1 : ℝ) ^ r * (classicalLaguerre (m - r) (a - k)).eval x := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ m := by omega
    have harg : m - r = m - (r + 1) + 1 := by omega
    rw [forwardDifference_succ, ih hr' (k + 1) (by omega), ih hr' k (by omega), harg,
      show a - k = a - (k + 1) + 1 by omega, classicalLaguerre_succ,
      Polynomial.eval_add, pow_succ]
    ring

/-- The finite determinant printed in equation (61). -/
def laguerrePaperMatrix (N s : ℕ) (u : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of (fun i j => (classicalLaguerre (2 * s - 1) (N + s - 1 - i.val - j.val)).eval (-u))

/-- The same determinant with constant polynomial degree after row and column differences. -/
def laguerreDifferenceMatrix (N s : ℕ) (u : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of (fun i j => (classicalLaguerre (i.val + j.val + 1) (N + s - 1)).eval (-u))


/-- The confluent Taylor rows with factorials and signs removed. -/
def laguerreClassicalConfluentMatrix (N s : ℕ) (u : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of (fun i j => (classicalLaguerre (s + i.val) (N + j.val - i.val)).eval (-u))

/-- Consecutive degree differences convert the confluent determinant to (61). -/
theorem det_laguerreClassicalConfluentMatrix {N s : ℕ} (hN : s - 1 ≤ N) (u : ℝ) :
    (laguerreClassicalConfluentMatrix N s u).det =
      (Equiv.Perm.sign (Fin.revPerm (n := s)) : ℝ) * (laguerrePaperMatrix N s u).det := by
  let C := laguerreClassicalConfluentMatrix N s u
  let P := laguerrePaperMatrix N s u
  let rev := Fin.revPerm (n := s)
  let base := N - (s - 1)
  let f (k : ℕ) (j : Fin s) := (classicalLaguerre (2 * s - 1) (base + j.val + k)).eval (-u)
  have hp : Matrix.of (fun i j : Fin s => f i.val j) = P.submatrix rev rev := by
    ext i j
    change (classicalLaguerre (2 * s - 1) (base + j.val + i.val)).eval (-u) =
      (classicalLaguerre (2 * s - 1) (N + s - 1 - i.rev.val - j.rev.val)).eval (-u)
    congr 2
    simp only [base, Fin.val_rev]
    omega
  have hc : Matrix.of (fun i j : Fin s => (forwardDifference ^ i.val) (fun k => f k j) 0) =
      C.submatrix rev id := by
    ext i j
    change (forwardDifference ^ i.val)
      (fun k => (classicalLaguerre (2 * s - 1) (base + j.val + k)).eval (-u)) 0 =
      (classicalLaguerre (s + i.rev.val) (N + j.val - i.rev.val)).eval (-u)
    rw [laguerreDifferences_increasing _ _ _ (by omega)]
    simp only [add_zero, base, Fin.val_rev]
    congr 2 <;> omega
  have h : (C.submatrix rev id).det = P.det := by
    rw [← hc, det_forwardDifference_rows, hp, Matrix.det_submatrix_equiv_self]
  have hrev : (C.submatrix rev id).submatrix rev id = C := by
    ext i j
    simp [rev]
  calc
    C.det = ((C.submatrix rev id).submatrix rev id).det := congrArg Matrix.det hrev.symm
    _ = _ := by rw [Matrix.det_permute, h]

/-- Applying the degree differences to rows and columns of (61) leaves
its determinant unchanged and gives the fixed-degree matrix. -/
theorem det_laguerrePaperMatrix_eq_difference {N s : ℕ} (hN : s - 1 ≤ N) (u : ℝ) :
    (laguerrePaperMatrix N s u).det = (laguerreDifferenceMatrix N s u).det := by
  let d := N + s - 1
  let P := laguerrePaperMatrix N s u
  let A : Matrix (Fin s) (Fin s) ℝ := Matrix.of (fun i j =>
    (classicalLaguerre (2 * s - 1 - i.val) (d - j.val)).eval (-u))
  let B : Matrix (Fin s) (Fin s) ℝ := Matrix.of (fun i j =>
    (classicalLaguerre (2 * s - 1 - i.val - j.val) d).eval (-u))
  let signs : ℝ := ∏ i : Fin s, (-1 : ℝ) ^ i.val
  have ha : P.det = signs * A.det := by
    let f (k : ℕ) (j : Fin s) := (classicalLaguerre (2 * s - 1) (d - j.val - k)).eval (-u)
    have h₁ : Matrix.of (fun i j : Fin s => f i.val j) = P := by
      ext i j
      change (classicalLaguerre _ (d - j.val - i.val)).eval (-u) =
        (classicalLaguerre _ (d - i.val - j.val)).eval (-u)
      rw [Nat.sub_right_comm]
    have h₂ : Matrix.of (fun i j : Fin s => (forwardDifference ^ i.val) (fun k => f k j) 0) =
        Matrix.of (fun i j => (-1 : ℝ) ^ i.val * A i j) := by
      ext i j
      change (forwardDifference ^ i.val)
        (fun k => (classicalLaguerre (2 * s - 1) (d - j.val - k)).eval (-u)) 0 = _
      rw [laguerreDifferences_decreasing _ _ _ (by omega) _ _ (by dsimp [d]; omega)]
      simp [A]
    rw [← h₁, ← det_forwardDifference_rows, h₂, Matrix.det_mul_column]
  have hb : A.det = signs * B.det := by
    let f (k : ℕ) (i : Fin s) := (classicalLaguerre (2 * s - 1 - i.val) (d - k)).eval (-u)
    have h₁ : Matrix.of (fun j i : Fin s => f j.val i) = A.transpose := by
      ext
      rfl
    have h₂ : Matrix.of (fun j i : Fin s => (forwardDifference ^ j.val) (fun k => f k i) 0) =
        Matrix.of (fun j i => (-1 : ℝ) ^ j.val * B.transpose j i) := by
      ext j i
      change (forwardDifference ^ j.val)
        (fun k => (classicalLaguerre (2 * s - 1 - i.val) (d - k)).eval (-u)) 0 = _
      rw [laguerreDifferences_decreasing _ _ _ (by omega) _ _ (by dsimp [d]; omega)]
      simp [B]
    calc
      A.det = A.transpose.det := (Matrix.det_transpose A).symm
      _ = _ := by rw [← h₁, ← det_forwardDifference_rows, h₂, Matrix.det_mul_column, Matrix.det_transpose]
  have hh : signs * signs = 1 := by
    dsimp [signs]
    rw [← Finset.prod_mul_distrib]
    simp only [← mul_pow, neg_mul_neg, one_mul, one_pow, Finset.prod_const_one]
  let rev := Fin.revPerm (n := s)
  have hB : B.submatrix rev rev = laguerreDifferenceMatrix N s u := by
    ext i j
    change (classicalLaguerre (2 * s - 1 - i.rev.val - j.rev.val) d).eval (-u) =
      (classicalLaguerre (i.val + j.val + 1) d).eval (-u)
    simp only [Fin.val_rev]
    congr 2
    omega
  rw [ha, hb, ← mul_assoc, hh, one_mul, ← hB, Matrix.det_submatrix_equiv_self]

end

end DistinguishedPainleve
