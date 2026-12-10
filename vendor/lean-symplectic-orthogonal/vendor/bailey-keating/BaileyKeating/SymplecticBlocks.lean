import BaileyKeating.SymplecticGenerators

/-! # Unitary block embeddings and independent symplectic two-coordinate rotations -/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix

theorem conjugate_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
  constructor <;> ext i j
  · have h := congrArg (fun M : Matrix ι ι ℂ => star (M i j)) hU.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, star_sum, StarMul.star_mul, Matrix.one_apply, mul_comm] using h
  · have h := congrArg (fun M : Matrix ι ι ℂ => star (M i j)) hU.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, star_sum, StarMul.star_mul, Matrix.one_apply, mul_comm] using h

def spUnitaryBlockMatrix {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : SpMatrix N :=
  Matrix.fromBlocks U 0 0 (U.map (starRingEnd ℂ))

theorem spUnitaryBlockMatrix_unitary {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    spUnitaryBlockMatrix U ∈ Matrix.unitaryGroup (SpIndex N) ℂ := by
  have hC := conjugate_unitary hU
  constructor <;>
    simp only [Matrix.star_eq_conjTranspose, spUnitaryBlockMatrix, fromBlocks_conjTranspose,
      conjTranspose_zero, fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add]
  · rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, hU.1, hC.1]
    exact Matrix.fromBlocks_one
  · rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, hU.2, hC.2]
    exact Matrix.fromBlocks_one

theorem spUnitaryBlockMatrix_symplectic {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    spUnitaryBlockMatrix U * Matrix.J (Fin N) ℂ * (spUnitaryBlockMatrix U).transpose =
      Matrix.J (Fin N) ℂ := by
  have hC := conjugate_unitary hU
  have ht : (U.map (starRingEnd ℂ)).transpose = star U := by
    ext i j
    rfl
  have ht' : U.transpose = star (U.map (starRingEnd ℂ)) := by
    ext i j
    simp [Matrix.star_apply]
  simp only [spUnitaryBlockMatrix, Matrix.J, fromBlocks_multiply, fromBlocks_transpose,
    transpose_zero, mul_zero, zero_mul, mul_one, mul_neg, neg_mul, neg_zero, zero_add, add_zero,
    ht, ht', hU.2, hC.2]

def spUnitaryBlock {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) : Sp N :=
  ⟨⟨spUnitaryBlockMatrix U.val, spUnitaryBlockMatrix_unitary U.property⟩,
    spUnitaryBlockMatrix_symplectic U.property⟩

theorem spUnitaryBlock_mulVec {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (a b : Fin N → ℂ) :
    spMatrix (spUnitaryBlock U) *ᵥ Sum.elim a b =
      Sum.elim (U.val *ᵥ a) ((U.val.map (starRingEnd ℂ)) *ᵥ b) := by
  change spUnitaryBlockMatrix U.val *ᵥ Sum.elim a b = _
  simp [spUnitaryBlockMatrix, Matrix.fromBlocks_mulVec]

def spPairBlockMatrix {N : ℕ} (a b : Fin N → ℂ) : SpMatrix N :=
  Matrix.fromBlocks (Matrix.diagonal a) (-Matrix.diagonal (fun i => star (b i)))
    (Matrix.diagonal b) (Matrix.diagonal (fun i => star (a i)))

theorem spPairBlockMatrix_unitary {N : ℕ} (a b : Fin N → ℂ)
    (hab : ∀ i, star (a i) * a i + star (b i) * b i = 1) :
    spPairBlockMatrix a b ∈ Matrix.unitaryGroup (SpIndex N) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (spPairBlockMatrix a b)ᴴ * spPairBlockMatrix a b = 1
  simp only [spPairBlockMatrix, fromBlocks_conjTranspose, diagonal_conjTranspose,
    conjTranspose_neg, fromBlocks_multiply, diagonal_mul_diagonal, neg_mul, mul_neg,
    neg_neg]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases hij : i = j
  all_goals simp [Matrix.one_apply, hij]
  all_goals subst j
  all_goals try simp only [starRingEnd_apply] at hab ⊢
  all_goals first | (solve | ring) | linear_combination hab i

theorem spPairBlockMatrix_symplectic {N : ℕ} (a b : Fin N → ℂ)
    (hab : ∀ i, star (a i) * a i + star (b i) * b i = 1) :
    spPairBlockMatrix a b * Matrix.J (Fin N) ℂ * (spPairBlockMatrix a b).transpose =
      Matrix.J (Fin N) ℂ := by
  simp only [spPairBlockMatrix, Matrix.J, fromBlocks_multiply, fromBlocks_transpose,
    diagonal_transpose, transpose_neg, mul_zero, mul_one,
    neg_mul, mul_neg, neg_neg, zero_add, add_zero, diagonal_mul_diagonal]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases hij : i = j
  all_goals simp [hij]
  all_goals subst j
  all_goals try simp only [starRingEnd_apply] at hab ⊢
  all_goals first | (solve | ring) | linear_combination hab i | linear_combination -hab i

def spPairBlock {N : ℕ} (a b : Fin N → ℂ)
    (hab : ∀ i, star (a i) * a i + star (b i) * b i = 1) : Sp N :=
  ⟨⟨spPairBlockMatrix a b, spPairBlockMatrix_unitary a b hab⟩,
    spPairBlockMatrix_symplectic a b hab⟩

theorem spPairBlock_mulVec {N : ℕ} (a b : Fin N → ℂ)
    (hab : ∀ i, star (a i) * a i + star (b i) * b i = 1) (u v : Fin N → ℂ) :
    spMatrix (spPairBlock a b hab) *ᵥ Sum.elim u v =
      Sum.elim (fun i => a i * u i - star (b i) * v i)
        (fun i => b i * u i + star (a i) * v i) := by
  change spPairBlockMatrix a b *ᵥ Sum.elim u v = _
  ext i
  rcases i with i | i <;>
    simp [spPairBlockMatrix, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal, sub_eq_add_neg]

end BaileyKeating.Analytic
