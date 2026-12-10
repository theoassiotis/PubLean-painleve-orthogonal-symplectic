import BaileyKeating.TensorSquareCoordinates
import BaileyKeating.StandardCommutant

/-!
# The invariant line in the defining symplectic tensor square

Multiplication by the symplectic form identifies invariant two-tensors with
commuting operators. The defining commutant is scalar, so this invariant space
is exactly the line spanned by the form. This is the first contraction case.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

theorem tensorSquare_invariant_scalar (N : ℕ) [NeZero N] (B : SpMatrix N)
    (hB : B ∈ (tensorSquareAction N).invariants) :
    ∃ c : ℂ, B = c • Matrix.J (Fin N) ℂ := by
  have hC : ∀ g : Sp N, Commute (B * Matrix.J (Fin N) ℂ) (spMatrix g) := by
    intro g
    have hb : spMatrix g * B * (spMatrix g).transpose = B := hB g
    have ht : (spMatrix g).transpose * Matrix.J (Fin N) ℂ * spMatrix g =
        Matrix.J (Fin N) ℂ := SymplecticGroup.mem_iff'.mp (spMatrix_symplectic g)
    show (B * Matrix.J (Fin N) ℂ) * spMatrix g = spMatrix g * (B * Matrix.J (Fin N) ℂ)
    calc
      _ = ((spMatrix g * B * (spMatrix g).transpose) * Matrix.J (Fin N) ℂ) * spMatrix g := by rw [hb]
      _ = (spMatrix g * B) * ((spMatrix g).transpose * Matrix.J (Fin N) ℂ * spMatrix g) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [ht, Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := spMatrix_commutant_scalar N (B * Matrix.J (Fin N) ℂ) hC
  have hr := congrArg (fun A : SpMatrix N => A * Matrix.J (Fin N) ℂ) hc
  simp only [Matrix.mul_assoc, Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one,
    smul_mul_assoc, Matrix.one_mul] at hr
  refine ⟨-c, ?_⟩
  calc B = -(-B) := (neg_neg B).symm
       _ = (-c) • Matrix.J (Fin N) ℂ := by rw [hr, neg_smul]

theorem tensorSquare_form_invariant (N : ℕ) :
    Matrix.J (Fin N) ℂ ∈ (tensorSquareAction N).invariants := by
  intro g
  exact spMatrix_symplectic g

/-- Exactly the symplectic form spans the invariant two-tensors. -/
theorem tensorSquare_invariants_eq_span (N : ℕ) [NeZero N] :
    (tensorSquareAction N).invariants = ℂ ∙ Matrix.J (Fin N) ℂ := by
  apply le_antisymm
  · intro B hB
    obtain ⟨c, hc⟩ := tensorSquare_invariant_scalar N B hB
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (tensorSquare_form_invariant N))

theorem symplecticForm_ne_zero (N : ℕ) [NeZero N] : Matrix.J (Fin N) ℂ ≠ 0 := by
  intro h
  have he := congrArg (fun A : SpMatrix N => A (Sum.inl 0) (Sum.inr 0)) h
  norm_num [Matrix.J] at he

theorem tensorSquare_invariants_finrank (N : ℕ) [NeZero N] :
    Module.finrank ℂ (tensorSquareAction N).invariants = 1 := by
  rw [tensorSquare_invariants_eq_span]
  exact finrank_span_singleton (symplecticForm_ne_zero N)

/-- The first nontrivial even defining trace moment, for every positive rank. -/
theorem integral_sp_trace_sq (N : ℕ) [NeZero N] :
    (∫ g : Sp N, (spMatrix g).trace ^ 2 ∂spHaar N) = 1 := by
  simp_rw [← tensorSquare_character N]
  rw [(tensorSquareRepresentation N).integral_character_eq_finrank_invariants (spHaar N)]
  change (Module.finrank ℂ (tensorSquareAction N).invariants : ℂ) = 1
  rw [tensorSquare_invariants_finrank, Nat.cast_one]

end BaileyKeating.Analytic
