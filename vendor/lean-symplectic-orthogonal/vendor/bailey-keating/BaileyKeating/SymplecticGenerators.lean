import BaileyKeating.StandardSymplecticRepresentation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.Complex.Circle

/-!
# Explicit compact symplectic group elements

The diagonal torus, simultaneous coordinate permutations, and the canonical
quarter-turn are actual elements of the established compact symplectic group.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix

/-- The standard diagonal torus matrix in the source's `2N` coordinates. -/
def spTorusMatrix {N : ℕ} (z : Fin N → Circle) : SpMatrix N :=
  Matrix.fromBlocks (Matrix.diagonal (fun i => (z i : ℂ))) 0 0
    (Matrix.diagonal (fun i => star (z i : ℂ)))

theorem spTorusMatrix_unitary {N : ℕ} (z : Fin N → Circle) :
    spTorusMatrix z ∈ Matrix.unitaryGroup (SpIndex N) ℂ := by
  have hz (i : Fin N) : star (z i : ℂ) = (z i : ℂ)⁻¹ := by
    exact (Circle.coe_inv_eq_conj (z i)).symm
  let d : SpIndex N → ℂ := Sum.elim (fun i => (z i : ℂ)) (fun i => star (z i : ℂ))
  have hd (i : SpIndex N) : star (d i) * d i = 1 := by
    cases i with
    | inl i => exact (hz i) ▸ inv_mul_cancel₀ (Circle.coe_ne_zero (z i))
    | inr i =>
      change star (star (z i : ℂ)) * star (z i : ℂ) = 1
      rw [star_star, hz, mul_inv_cancel₀ (Circle.coe_ne_zero (z i))]
  constructor
  · change (spTorusMatrix z)ᴴ * spTorusMatrix z = 1
    simp only [spTorusMatrix, fromBlocks_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal]
    change Matrix.diagonal (fun i => star (d i) * d i) = 1
    simp only [hd, Matrix.diagonal_one]
  · change spTorusMatrix z * (spTorusMatrix z)ᴴ = 1
    simp only [spTorusMatrix, fromBlocks_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal]
    change Matrix.diagonal (fun i => d i * star (d i)) = 1
    simp only [mul_comm (d _) (star (d _)), hd, Matrix.diagonal_one]

theorem spTorusMatrix_symplectic {N : ℕ} (z : Fin N → Circle) :
    spTorusMatrix z * Matrix.J (Fin N) ℂ * (spTorusMatrix z).transpose = Matrix.J (Fin N) ℂ := by
  have hz (i : Fin N) : star (z i : ℂ) = (z i : ℂ)⁻¹ :=
    (Circle.coe_inv_eq_conj (z i)).symm
  simp only [spTorusMatrix, fromBlocks_diagonal, diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases i <;> cases j <;>
    simp [Matrix.J, Matrix.one_apply, hz] <;> split_ifs <;> simp_all

def spTorus {N : ℕ} (z : Fin N → Circle) : Sp N :=
  ⟨⟨spTorusMatrix z, spTorusMatrix_unitary z⟩, spTorusMatrix_symplectic z⟩

@[simp] theorem spMatrix_torus {N : ℕ} (z : Fin N → Circle) :
    spMatrix (spTorus z) = spTorusMatrix z := rfl

@[simp] theorem standardSpAction_torus_left {N : ℕ} (z : Fin N → Circle)
    (v : SpVector N) (j : Fin N) :
    standardSpAction N (spTorus z) v (Sum.inl j) = (z j : ℂ) * v (Sum.inl j) := by
  change (spTorusMatrix z *ᵥ v) (Sum.inl j) = _
  simp [spTorusMatrix, mulVec_diagonal]

@[simp] theorem standardSpAction_torus_right {N : ℕ} (z : Fin N → Circle)
    (v : SpVector N) (j : Fin N) :
    standardSpAction N (spTorus z) v (Sum.inr j) = star (z j : ℂ) * v (Sum.inr j) := by
  change (spTorusMatrix z *ᵥ v) (Sum.inr j) = _
  simp [spTorusMatrix, mulVec_diagonal]

theorem continuous_spTorus (N : ℕ) : Continuous (spTorus : (Fin N → Circle) → Sp N) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  unfold spTorusMatrix
  fun_prop

/-- Permutation of the `N` coordinate pairs. -/
def spPairPermutationMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) : SpMatrix N :=
  (Equiv.Perm.sumCongr σ σ).permMatrix ℂ

theorem permMatrix_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : σ.permMatrix ℂ ∈ Matrix.unitaryGroup ι ℂ := by
  have hm (τ : Equiv.Perm ι) : (τ⁻¹).permMatrix ℂ * τ.permMatrix ℂ = 1 := by
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply, Matrix.one_apply]
  constructor
  · change (σ.permMatrix ℂ)ᴴ * σ.permMatrix ℂ = 1
    rw [Matrix.conjTranspose_permMatrix]
    exact hm σ
  · change σ.permMatrix ℂ * (σ.permMatrix ℂ)ᴴ = 1
    rw [Matrix.conjTranspose_permMatrix]
    simpa only [inv_inv] using hm σ⁻¹

theorem spPairPermutationMatrix_symplectic {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    spPairPermutationMatrix σ * Matrix.J (Fin N) ℂ * (spPairPermutationMatrix σ).transpose =
      Matrix.J (Fin N) ℂ := by
  unfold spPairPermutationMatrix
  rw [Matrix.transpose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.submatrix_apply, Matrix.J, Matrix.one_apply, ← Equiv.Perm.inv_def,
      σ.injective.eq_iff]

def spPairPermutation {N : ℕ} (σ : Equiv.Perm (Fin N)) : Sp N :=
  ⟨⟨spPairPermutationMatrix σ, permMatrix_unitary _⟩, spPairPermutationMatrix_symplectic σ⟩

theorem standardSpAction_pairPermutation {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : SpVector N) :
    standardSpAction N (spPairPermutation σ) v = v ∘ Equiv.Perm.sumCongr σ σ := by
  change (Equiv.Perm.sumCongr σ σ).permMatrix ℂ *ᵥ v = _
  exact Matrix.permMatrix_mulVec _

/-- The canonical real symplectic quarter-turn, as an actual compact group element. -/
def spQuarterTurn (N : ℕ) : Sp N := by
  refine ⟨⟨Matrix.J (Fin N) ℂ, ?_⟩, SymplecticGroup.J_mem _ _⟩
  have hs : star (Matrix.J (Fin N) ℂ) = -Matrix.J (Fin N) ℂ := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.J, Matrix.star_apply, Matrix.one_apply, eq_comm]
  constructor <;> rw [hs] <;> simp [Matrix.J_squared]

@[simp] theorem standardSpAction_quarterTurn_left {N : ℕ} (v : SpVector N) (j : Fin N) :
    standardSpAction N (spQuarterTurn N) v (Sum.inl j) = -v (Sum.inr j) := by
  change (Matrix.J (Fin N) ℂ *ᵥ v) (Sum.inl j) = _
  simp [Matrix.J, fromBlocks_mulVec, Matrix.neg_mulVec]

@[simp] theorem standardSpAction_quarterTurn_right {N : ℕ} (v : SpVector N) (j : Fin N) :
    standardSpAction N (spQuarterTurn N) v (Sum.inr j) = v (Sum.inl j) := by
  change (Matrix.J (Fin N) ℂ *ᵥ v) (Sum.inr j) = _
  simp [Matrix.J, fromBlocks_mulVec, Matrix.neg_mulVec]

end BaileyKeating.Analytic
