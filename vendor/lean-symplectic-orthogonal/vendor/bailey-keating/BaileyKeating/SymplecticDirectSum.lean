import BaileyKeating.SymplecticEigenpair

/-! # Direct sums in the actual compact symplectic group -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix

/-- Regroup coordinate halves into two symplectic spaces. -/
def spIndexSumEquiv (n m : ℕ) : SpIndex (n + m) ≃ SpIndex n ⊕ SpIndex m :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    (Equiv.sumSumSumComm (Fin n) (Fin m) (Fin n) (Fin m))

@[simp] theorem spIndexSumEquiv_symm_inl_left (n m : ℕ) (i : Fin n) :
    (spIndexSumEquiv n m).symm (Sum.inl (Sum.inl i)) = Sum.inl (Fin.castAdd m i) := rfl
@[simp] theorem spIndexSumEquiv_symm_inl_right (n m : ℕ) (i : Fin n) :
    (spIndexSumEquiv n m).symm (Sum.inl (Sum.inr i)) = Sum.inr (Fin.castAdd m i) := rfl
@[simp] theorem spIndexSumEquiv_symm_inr_left (n m : ℕ) (i : Fin m) :
    (spIndexSumEquiv n m).symm (Sum.inr (Sum.inl i)) = Sum.inl (Fin.natAdd n i) := rfl
@[simp] theorem spIndexSumEquiv_symm_inr_right (n m : ℕ) (i : Fin m) :
    (spIndexSumEquiv n m).symm (Sum.inr (Sum.inr i)) = Sum.inr (Fin.natAdd n i) := rfl

theorem spIndexSumEquiv_form (n m : ℕ) :
    (Matrix.J (Fin (n + m)) ℂ).submatrix (spIndexSumEquiv n m).symm
      (spIndexSumEquiv n m).symm =
      Matrix.fromBlocks (Matrix.J (Fin n) ℂ) 0 0 (Matrix.J (Fin m) ℂ) := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [Matrix.submatrix_apply, Matrix.J, Matrix.one_apply]
  all_goals intro h; have hv := congrArg Fin.val h; dsimp [Fin.castAdd, Fin.natAdd] at hv; omega

def spSumMatrix {n m : ℕ} (A : SpMatrix n) (B : SpMatrix m) : SpMatrix (n + m) :=
  (Matrix.fromBlocks A 0 0 B).submatrix (spIndexSumEquiv n m) (spIndexSumEquiv n m)

theorem spSumMatrix_mul {n m : ℕ} (A C : SpMatrix n) (B D : SpMatrix m) :
    spSumMatrix A B * spSumMatrix C D = spSumMatrix (A * C) (B * D) := by
  simp only [spSumMatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

@[simp] theorem spSumMatrix_one (n m : ℕ) :
    spSumMatrix (1 : SpMatrix n) (1 : SpMatrix m) = 1 := by
  rw [spSumMatrix, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

theorem spSumMatrix_star {n m : ℕ} (A : SpMatrix n) (B : SpMatrix m) :
    (spSumMatrix A B)ᴴ = spSumMatrix Aᴴ Bᴴ := by
  simp only [spSumMatrix, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero]

theorem spSumMatrix_transpose {n m : ℕ} (A : SpMatrix n) (B : SpMatrix m) :
    (spSumMatrix A B).transpose = spSumMatrix A.transpose B.transpose := by
  simp only [spSumMatrix, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero]

theorem spSumMatrix_form (n m : ℕ) :
    spSumMatrix (Matrix.J (Fin n) ℂ) (Matrix.J (Fin m) ℂ) = Matrix.J (Fin (n + m)) ℂ := by
  rw [spSumMatrix, ← spIndexSumEquiv_form]
  ext i j
  simp [Matrix.submatrix_apply]

def spDirectSum {n m : ℕ} (g : Sp n) (h : Sp m) : Sp (n + m) := by
  refine ⟨⟨spSumMatrix (spMatrix g) (spMatrix h), ?_⟩, ?_⟩
  · constructor <;> change _ = 1
    · rw [Matrix.star_eq_conjTranspose, spSumMatrix_star, spSumMatrix_mul]
      rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
        (spMatrix_unitary g).1, (spMatrix_unitary h).1, spSumMatrix_one]
    · rw [Matrix.star_eq_conjTranspose, spSumMatrix_star, spSumMatrix_mul]
      rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
        (spMatrix_unitary g).2, (spMatrix_unitary h).2, spSumMatrix_one]
  · change _ * Matrix.J (Fin (n + m)) ℂ * _ = Matrix.J (Fin (n + m)) ℂ
    rw [← spSumMatrix_form, spSumMatrix_transpose, spSumMatrix_mul, spSumMatrix_mul,
      spMatrix_symplectic, spMatrix_symplectic, spSumMatrix_form]

@[simp] theorem spMatrix_directSum {n m : ℕ} (g : Sp n) (h : Sp m) :
    spMatrix (spDirectSum g h) = spSumMatrix (spMatrix g) (spMatrix h) := rfl


theorem spSumMatrix_inj {n m : ℕ} {A C : SpMatrix n} {B D : SpMatrix m} :
    spSumMatrix A B = spSumMatrix C D ↔ A = C ∧ B = D := by
  constructor
  · intro h
    constructor
    · ext i j
      have he := congrArg (fun M => M ((spIndexSumEquiv n m).symm (Sum.inl i))
        ((spIndexSumEquiv n m).symm (Sum.inl j))) h
      simpa only [spSumMatrix, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Matrix.fromBlocks_apply₁₁] using he
    · ext i j
      have he := congrArg (fun M => M ((spIndexSumEquiv n m).symm (Sum.inr i))
        ((spIndexSumEquiv n m).symm (Sum.inr j))) h
      simpa only [spSumMatrix, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Matrix.fromBlocks_apply₂₂] using he
  · rintro ⟨rfl, rfl⟩
    rfl

theorem spSumMatrix_unitary_left {n m : ℕ} {A : SpMatrix n} {B : SpMatrix m}
    (h : spSumMatrix A B ∈ Matrix.unitaryGroup (SpIndex (n + m)) ℂ) :
    A ∈ Matrix.unitaryGroup (SpIndex n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have he : spSumMatrix (Aᴴ * A) (Bᴴ * B) = spSumMatrix 1 1 := by
    rw [← spSumMatrix_mul, ← spSumMatrix_star, spSumMatrix_one]
    exact h.1
  exact (spSumMatrix_inj.mp he).1

theorem spSumMatrix_symplectic_left {n m : ℕ} {A : SpMatrix n} {B : SpMatrix m}
    (h : spSumMatrix A B * Matrix.J (Fin (n + m)) ℂ * (spSumMatrix A B).transpose =
      Matrix.J (Fin (n + m)) ℂ) :
    A * Matrix.J (Fin n) ℂ * A.transpose = Matrix.J (Fin n) ℂ := by
  have he : spSumMatrix (A * Matrix.J (Fin n) ℂ * A.transpose)
      (B * Matrix.J (Fin m) ℂ * B.transpose) =
      spSumMatrix (Matrix.J (Fin n) ℂ) (Matrix.J (Fin m) ℂ) := by
    rw [← spSumMatrix_mul, ← spSumMatrix_mul, spSumMatrix_form,
      ← spSumMatrix_transpose]
    exact h
  exact (spSumMatrix_inj.mp he).1


@[simp] theorem spDirectSum_mul {n m : ℕ} (g g' : Sp n) (h h' : Sp m) :
    spDirectSum (g * g') (h * h') = spDirectSum g h * spDirectSum g' h' := by
  apply Subtype.ext
  apply Subtype.ext
  exact (spSumMatrix_mul (spMatrix g) (spMatrix g') (spMatrix h) (spMatrix h')).symm

@[simp] theorem spDirectSum_one (n m : ℕ) :
    spDirectSum (1 : Sp n) (1 : Sp m) = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  exact spSumMatrix_one n m

@[simp] theorem spDirectSum_inv {n m : ℕ} (g : Sp n) (h : Sp m) :
    spDirectSum g⁻¹ h⁻¹ = (spDirectSum g h)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← spDirectSum_mul, inv_mul_cancel, inv_mul_cancel, spDirectSum_one]

theorem spSumMatrix_torus {n m : ℕ} (z : Fin n → Circle) (w : Fin m → Circle) :
    spSumMatrix (spTorusMatrix z) (spTorusMatrix w) = spTorusMatrix (Fin.append z w) := by
  ext i j
  obtain ⟨i, rfl⟩ := (spIndexSumEquiv n m).symm.surjective i
  obtain ⟨j, rfl⟩ := (spIndexSumEquiv n m).symm.surjective j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [spSumMatrix, spTorusMatrix, Matrix.submatrix_apply, Matrix.diagonal_apply,
      Fin.append, spIndexSumEquiv, Equiv.sumSumSumComm]
  all_goals intro hij; have hv := congrArg Fin.val hij; dsimp [Fin.castAdd, Fin.natAdd] at hv; omega

@[simp] theorem spDirectSum_torus {n m : ℕ} (z : Fin n → Circle) (w : Fin m → Circle) :
    spDirectSum (spTorus z) (spTorus w) = spTorus (Fin.append z w) := by
  apply Subtype.ext
  apply Subtype.ext
  exact spSumMatrix_torus z w

end BaileyKeating.Analytic
