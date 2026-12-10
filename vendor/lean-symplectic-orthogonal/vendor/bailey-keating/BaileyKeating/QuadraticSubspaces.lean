import BaileyKeating.CompactRestriction
import BaileyKeating.SymplecticPairAverage

/-! # Symmetric and primitive alternating defining tensors -/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

def symmetricMatrices (N : ℕ) : Submodule ℂ (SpMatrix N) where
  carrier := {B | B.transpose = B}
  zero_mem' := Matrix.transpose_zero
  add_mem' := by
    intro B C hB hC
    change B.transpose = B at hB
    change C.transpose = C at hC
    change (B + C).transpose = B + C
    rw [Matrix.transpose_add, hB, hC]
  smul_mem' c B hB := by
    change B.transpose = B at hB
    change (c • B).transpose = c • B
    rw [Matrix.transpose_smul, hB]

def alternatingMatrices (N : ℕ) : Submodule ℂ (SpMatrix N) where
  carrier := {B | B.transpose = -B}
  zero_mem' := by
    change (0 : SpMatrix N).transpose = -0
    rw [Matrix.transpose_zero, neg_zero]
  add_mem' := by
    intro B C hB hC
    change B.transpose = -B at hB
    change C.transpose = -C at hC
    change (B + C).transpose = -(B + C)
    rw [Matrix.transpose_add, hB, hC, neg_add]
  smul_mem' c B hB := by
    change B.transpose = -B at hB
    change (c • B).transpose = -(c • B)
    rw [Matrix.transpose_smul, hB, smul_neg]

def primitiveAlternatingMatrices (N : ℕ) : Submodule ℂ (SpMatrix N) :=
  alternatingMatrices N ⊓ LinearMap.ker (formContraction N)

theorem tensorSquare_transpose (N : ℕ) (g : Sp N) (B : SpMatrix N) :
    (tensorSquareAction N g B).transpose = tensorSquareAction N g B.transpose := by
  change (spMatrix g * B * (spMatrix g).transpose).transpose =
    spMatrix g * B.transpose * (spMatrix g).transpose
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem symmetricMatrices_invariant (N : ℕ) (g : Sp N) (B : SpMatrix N)
    (hB : B ∈ symmetricMatrices N) : tensorSquareAction N g B ∈ symmetricMatrices N := by
  change (tensorSquareAction N g B).transpose = tensorSquareAction N g B
  rw [tensorSquare_transpose, hB]

theorem alternatingMatrices_invariant (N : ℕ) (g : Sp N) (B : SpMatrix N)
    (hB : B ∈ alternatingMatrices N) : tensorSquareAction N g B ∈ alternatingMatrices N := by
  change (tensorSquareAction N g B).transpose = -tensorSquareAction N g B
  rw [tensorSquare_transpose, hB, map_neg]

theorem primitiveAlternatingMatrices_invariant (N : ℕ) (g : Sp N) (B : SpMatrix N)
    (hB : B ∈ primitiveAlternatingMatrices N) :
    tensorSquareAction N g B ∈ primitiveAlternatingMatrices N :=
  ⟨alternatingMatrices_invariant N g B hB.1, (formContraction_action N g B).trans hB.2⟩

def symmetricSquareRepresentation (N : ℕ) :
    CompactRepresentation (Sp N) (symmetricMatrices N) :=
  (tensorSquareRepresentation N).restrict (symmetricMatrices N) (symmetricMatrices_invariant N)

def primitiveExteriorSquareRepresentation (N : ℕ) :
    CompactRepresentation (Sp N) (primitiveAlternatingMatrices N) :=
  (tensorSquareRepresentation N).restrict (primitiveAlternatingMatrices N)
    (primitiveAlternatingMatrices_invariant N)

theorem symmetricSquare_invariants_eq_bot (N : ℕ) [NeZero N] :
    (symmetricSquareRepresentation N).toRepresentation.invariants = ⊥ := by
  apply CompactRepresentation.restrict_invariants_eq_bot
  intro B hB hv
  obtain ⟨c, hc⟩ := tensorSquare_invariant_scalar N B hv
  have ht : B.transpose = -B := by rw [hc, transpose_smul, Matrix.J_transpose, smul_neg]
  have hn : B = -B := hB.symm.trans ht
  have hs : (2 : ℂ) • B = 0 := by
    rw [two_smul]
    exact (congrArg (fun C => C + B) hn).trans (neg_add_cancel B)
  exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

theorem primitiveExteriorSquare_invariants_eq_bot (N : ℕ) [NeZero N] :
    (primitiveExteriorSquareRepresentation N).toRepresentation.invariants = ⊥ := by
  apply CompactRepresentation.restrict_invariants_eq_bot
  intro B hB hv
  obtain ⟨c, hc⟩ := tensorSquare_invariant_scalar N B hv
  have he : c * -(2 * N : ℂ) = 0 := by
    rw [← formContraction_smul_form, ← hc]
    exact hB.2
  have hn : -(2 * N : ℂ) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (by norm_num) (by exact_mod_cast NeZero.ne N))
  rw [hc, (mul_eq_zero.mp he).resolve_right hn, zero_smul]

theorem integral_symmetricSquare_character (N : ℕ) [NeZero N] :
    (∫ g : Sp N, (symmetricSquareRepresentation N).character g ∂spHaar N) = 0 :=
  (symmetricSquareRepresentation N).integral_character_eq_zero_of_invariants_eq_bot
    (spHaar N) (symmetricSquare_invariants_eq_bot N)

theorem integral_primitiveExteriorSquare_character (N : ℕ) [NeZero N] :
    (∫ g : Sp N, (primitiveExteriorSquareRepresentation N).character g ∂spHaar N) = 0 :=
  (primitiveExteriorSquareRepresentation N).integral_character_eq_zero_of_invariants_eq_bot
    (spHaar N) (primitiveExteriorSquare_invariants_eq_bot N)

end BaileyKeating.Analytic
