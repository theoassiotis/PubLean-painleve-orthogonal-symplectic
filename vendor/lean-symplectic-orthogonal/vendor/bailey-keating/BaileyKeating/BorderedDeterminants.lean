import BaileyKeating.AlternantKernels

/-!
# Bordered determinants used in the alternant branching calculation
-/

noncomputable section

namespace BaileyKeating.TypeC

open Matrix Finset

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Add an arbitrary last column to a rectangular matrix. -/
def bordered (A : Fin (m + 1) → Fin m → R) (v : Fin (m + 1) → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R := fun i => Fin.snoc (A i) (v i)

omit [CommRing R] in
@[simp] theorem bordered_castSucc (A : Fin (m + 1) → Fin m → R)
    (v : Fin (m + 1) → R) (i : Fin (m + 1)) (j : Fin m) :
    bordered A v i j.castSucc = A i j := Fin.snoc_castSucc _ _ _

omit [CommRing R] in
@[simp] theorem bordered_last (A : Fin (m + 1) → Fin m → R)
    (v : Fin (m + 1) → R) (i : Fin (m + 1)) :
    bordered A v i (Fin.last m) = v i := Fin.snoc_last _ _

theorem det_eq_of_row_add_succ {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hlast : ∀ j, A (Fin.last m) j = B (Fin.last m) j)
    (hstep : ∀ i : Fin m, ∀ j, A i.castSucc j = B i.castSucc j + A i.succ j) :
    A.det = B.det := by
  rw [← det_submatrix_equiv_self Fin.revPerm A, ← det_submatrix_equiv_self Fin.revPerm B]
  apply det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
  · intro j
    simp only [submatrix_apply, Fin.revPerm_apply, Fin.rev_zero]
    exact hlast j.rev
  · intro i j
    simp only [submatrix_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc, one_mul]
    exact hstep i.rev j.rev

theorem det_eq_of_column_add_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι R} (c : ι → R) (k : ι) (hk : c k = 0)
    (h : ∀ i j, A i j = B i j + c j * B i k) : A.det = B.det := by
  rw [← det_transpose A, ← det_transpose B]
  exact det_eq_of_forall_row_eq_smul_add_const c k hk (fun i j => h j i)

/-- Consecutive row differences turn the final column of ones into a last pivot. -/
theorem bordered_ones_det (A : Fin (m + 1) → Fin m → R) :
    (bordered A (fun _ => 1)).det =
      (Matrix.of (fun i j : Fin m => A i.castSucc j - A i.succ j)).det := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R := fun i j =>
    Fin.lastCases (bordered A (fun _ => 1) (Fin.last m) j)
      (fun i => bordered A (fun _ => 1) i.castSucc j -
        bordered A (fun _ => 1) i.succ j) i
  have hdet : (bordered A (fun _ => 1)).det = B.det := by
    apply det_eq_of_row_add_succ
    · intro j
      simp only [B, Fin.lastCases_last]
    · intro i j
      simp only [B, Fin.lastCases_castSucc]
      ring
  rw [hdet, det_succ_column B (Fin.last m), sum_eq_single (Fin.last m)]
  · have hsign : (-1 : R) ^ (m + m) = 1 := by
      rw [pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow]
    simp only [B, Fin.lastCases_last, bordered_last, Fin.val_last, hsign,
      one_mul, Fin.succAbove_last]
    congr 1
    ext i j
    change Fin.lastCases (bordered A (fun _ => 1) (Fin.last m) j.castSucc)
      (fun q => bordered A (fun _ => 1) q.castSucc j.castSucc -
        bordered A (fun _ => 1) q.succ j.castSucc) i.castSucc =
      A i.castSucc j - A i.succ j
    simp only [Fin.lastCases_castSucc, bordered_castSucc]
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    simp only [B, Fin.lastCases_castSucc, bordered_last, sub_self, mul_zero, zero_mul]
  · exact fun hn => (hn (mem_univ _)).elim

variable {K : Type*} [Field K]

/-- A determinant of cumulative finite kernels, before the interval differences. -/
def kernelMatrix (a : Fin (m + 1) → ℕ) (z : Kˣ) (x : Fin m → Kˣ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  bordered (fun i j => outerKernel (a i) z (x j)) (fun i => geometricKernel (a i) z)

/-- Normalising the finite kernels gives precisely the Laurent alternant. -/
theorem kernelMatrix_det (a : Fin (m + 1) → ℕ) (z : Kˣ) (x : Fin m → Kˣ) :
    ((z : K) - (z : K)⁻¹) *
        (∏ j, ((x j : K) + (x j : K)⁻¹ - ((z : K) + (z : K)⁻¹))) *
        (∏ i, (z : K) ^ ((a i : ℤ) - 1)) * (kernelMatrix a z x).det =
      (bordered (fun i j => powerDifference (a i) (x j))
        (fun i => powerDifference (a i) z)).det := by
  let rowFactor (i : Fin (m + 1)) : K := (z : K) ^ ((a i : ℤ) - 1)
  let colFactor : Fin (m + 1) → K :=
    Fin.snoc (fun j => (x j : K) + (x j : K)⁻¹ - ((z : K) + (z : K)⁻¹)) 1
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of (fun i j => rowFactor i * kernelMatrix a z x i j)
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of (fun i j => colFactor j * B i j)
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    bordered (fun i j => powerDifference (a i) (x j))
      (fun i => rowFactor i * geometricKernel (a i) z)
  let c : Fin (m + 1) → K := Fin.snoc (fun j => powerDifference 1 (x j)) 0
  have hDC : D.det = C.det := by
    apply det_eq_of_column_add_const c (Fin.last m)
    · exact Fin.snoc_last _ _
    · intro i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [D, C, B, c, colFactor, Matrix.of_apply, bordered_last, Fin.snoc_last,
          kernelMatrix, zero_mul, one_mul, add_zero]
      · simp only [D, C, B, c, colFactor, Matrix.of_apply, bordered_castSucc,
          Fin.snoc_castSucc, kernelMatrix, bordered_last, Fin.snoc_last, one_mul]
        dsimp [rowFactor]
        rw [outerKernel_normalized]
        ring
  have hfinal : (bordered (fun i j => powerDifference (a i) (x j))
      (fun i => powerDifference (a i) z)).det = ((z : K) - (z : K)⁻¹) * D.det := by
    let v : Fin (m + 1) → K := Fin.snoc (fun _ => 1) ((z : K) - (z : K)⁻¹)
    have hm : bordered (fun i j => powerDifference (a i) (x j))
        (fun i => powerDifference (a i) z) = Matrix.of (fun i j => v j * D i j) := by
      ext i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [bordered_last, Matrix.of_apply, v, Fin.snoc_last, D]
        simpa only [rowFactor, mul_assoc] using (geometricKernel_difference (a i) z).symm
      · simp only [bordered_castSucc, Matrix.of_apply, v, Fin.snoc_castSucc, D, one_mul]
    rw [hm, Matrix.det_mul_row]
    congr 1
    simp only [v, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, prod_const_one,
      one_mul]
  rw [hfinal, hDC]
  have hC : C.det = (∏ j, colFactor j) * B.det := Matrix.det_mul_row _ _
  have hB : B.det = (∏ i, rowFactor i) * (kernelMatrix a z x).det := Matrix.det_mul_column _ _
  rw [hC, hB]
  simp only [colFactor, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
  dsimp [rowFactor]
  ring

end BaileyKeating.TypeC
