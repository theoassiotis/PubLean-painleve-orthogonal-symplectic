import BaileyKeating.SymplecticUnitVectors
import BaileyKeating.SymplecticConjugation

/-!
# The conjugate symplectic partner of a vector

The canonical partner is `J conjugate(v)`. It squares to minus the identity,
is orthogonal to the original vector, and commutes with the actual group.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix Finset
open scoped ComplexConjugate

def symplecticPartner {N : ℕ} (v : SpVector N) : SpVector N :=
  Matrix.J (Fin N) ℂ *ᵥ (fun i => star (v i))

@[simp] theorem symplecticPartner_left {N : ℕ} (v : SpVector N) (i : Fin N) :
    symplecticPartner v (Sum.inl i) = -star (v (Sum.inr i)) := by
  simp [symplecticPartner, Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]

@[simp] theorem symplecticPartner_right {N : ℕ} (v : SpVector N) (i : Fin N) :
    symplecticPartner v (Sum.inr i) = star (v (Sum.inl i)) := by
  simp [symplecticPartner, Matrix.J, Matrix.fromBlocks_mulVec]

theorem symplecticPartner_smul {N : ℕ} (c : ℂ) (v : SpVector N) :
    symplecticPartner (c • v) = star c • symplecticPartner v := by
  ext i
  rcases i with i | i <;>
    simp [Pi.smul_apply, smul_eq_mul, StarMul.star_mul, mul_comm]

theorem symplecticPartner_twice {N : ℕ} (v : SpVector N) :
    symplecticPartner (symplecticPartner v) = -v := by
  ext i
  rcases i with i | i <;> simp

theorem symplecticPartner_normSq {N : ℕ} (v : SpVector N) :
    (∑ i, Complex.normSq (symplecticPartner v i)) = ∑ i, Complex.normSq (v i) := by
  simp only [Fintype.sum_sum_type, symplecticPartner_left, symplecticPartner_right,
    Complex.normSq_neg, Complex.star_def, Complex.normSq_conj]
  exact add_comm _ _

theorem symplecticPartner_orthogonal {N : ℕ} (v : SpVector N) :
    (∑ i, star (v i) * symplecticPartner v i) = 0 := by
  rw [Fintype.sum_sum_type, ← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  rw [symplecticPartner_left, symplecticPartner_right]
  ring

theorem symplecticPartner_commutes {N : ℕ} (g : Sp N) (v : SpVector N) :
    spMatrix g *ᵥ symplecticPartner v = symplecticPartner (spMatrix g *ᵥ v) := by
  have hc : (fun i => star ((spMatrix g *ᵥ v) i)) =
      conjugateMatrix (spMatrix g) *ᵥ (fun i => star (v i)) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, conjugateMatrix, Matrix.map_apply,
      star_sum, StarMul.star_mul, Complex.star_def]
    apply sum_congr rfl
    intro j _
    ring
  unfold symplecticPartner
  rw [Matrix.mulVec_mulVec, symplectic_intertwines_conjugate,
    ← Matrix.mulVec_mulVec, ← hc]

theorem symplecticPartner_eigenvector {N : ℕ} (g : Sp N) (v : SpVector N) (z : ℂ)
    (hv : spMatrix g *ᵥ v = z • v) :
    spMatrix g *ᵥ symplecticPartner v = star z • symplecticPartner v := by
  rw [symplecticPartner_commutes, hv, symplecticPartner_smul]

@[simp] theorem symplecticPartner_single_left (N : ℕ) [NeZero N] :
    symplecticPartner (Pi.single (Sum.inl (0 : Fin N)) (1 : ℂ)) =
      Pi.single (Sum.inr 0) 1 := by
  ext i
  rcases i with i | i <;> simp [Pi.single_apply, eq_comm]

end BaileyKeating.Analytic
