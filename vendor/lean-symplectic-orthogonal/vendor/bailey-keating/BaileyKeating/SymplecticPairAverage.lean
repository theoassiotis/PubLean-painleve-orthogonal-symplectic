import BaileyKeating.TensorSquareInvariants

/-!
# The exact symplectic two-entry Haar average

The tensor-square Haar projection is obtained from its proved invariant line
and the invariant symplectic contraction. No averaging coefficient is assumed.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

def formContraction (N : ℕ) : SpMatrix N →ₗ[ℂ] ℂ where
  toFun B := (B * Matrix.J (Fin N) ℂ).trace
  map_add' B C := by rw [add_mul, trace_add]
  map_smul' c B := by rw [smul_mul_assoc, trace_smul, RingHom.id_apply]

theorem formContraction_action (N : ℕ) (g : Sp N) (B : SpMatrix N) :
    formContraction N (tensorSquareAction N g B) = formContraction N B := by
  have ht : (spMatrix g).transpose * Matrix.J (Fin N) ℂ * spMatrix g =
      Matrix.J (Fin N) ℂ := SymplecticGroup.mem_iff'.mp (spMatrix_symplectic g)
  change ((spMatrix g * B * (spMatrix g).transpose) * Matrix.J (Fin N) ℂ).trace = _
  calc
    _ = ((spMatrix g * B) * ((spMatrix g).transpose * Matrix.J (Fin N) ℂ)).trace := by
      rw [Matrix.mul_assoc]
    _ = (((spMatrix g).transpose * Matrix.J (Fin N) ℂ) * (spMatrix g * B)).trace :=
      Matrix.trace_mul_comm _ _
    _ = (((spMatrix g).transpose * Matrix.J (Fin N) ℂ * spMatrix g) * B).trace := by
      simp only [Matrix.mul_assoc]
    _ = (B * Matrix.J (Fin N) ℂ).trace := by rw [ht, Matrix.trace_mul_comm]

theorem formContraction_smul_form (N : ℕ) (c : ℂ) :
    formContraction N (c • Matrix.J (Fin N) ℂ) = c * -(2 * N : ℂ) := by
  change ((c • Matrix.J (Fin N) ℂ) * Matrix.J (Fin N) ℂ).trace = _
  rw [smul_mul_assoc, Matrix.J_squared, trace_smul, trace_neg, trace_one, card_spIndex]
  push_cast
  rfl

theorem formContraction_average (N : ℕ) (B : SpMatrix N) :
    formContraction N ((tensorSquareRepresentation N).average (spHaar N) B) =
      formContraction N B := by
  let L := (formContraction N).toContinuousLinearMap
  change L ((tensorSquareRepresentation N).average (spHaar N) B) = _
  rw [CompactRepresentation.average_apply]
  refine (L.integral_comp_comm ((tensorSquareRepresentation N).orbit_integrable (spHaar N) B)).symm.trans ?_
  change (∫ g : Sp N, formContraction N (tensorSquareAction N g B) ∂spHaar N) = _
  simp only [formContraction_action, integral_const, probReal_univ, one_smul]

/-- The actual tensor-square Haar projection, with its exact coefficient. -/
theorem tensorSquare_average (N : ℕ) [NeZero N] (B : SpMatrix N) :
    (tensorSquareRepresentation N).average (spHaar N) B =
      (-(formContraction N B) / (2 * N : ℂ)) • Matrix.J (Fin N) ℂ := by
  have hv := (tensorSquareRepresentation N).average_invariant (spHaar N) B
  obtain ⟨c, hc⟩ := tensorSquare_invariant_scalar N _ hv
  have hk : c * -(2 * N : ℂ) = formContraction N B := by
    rw [← formContraction_smul_form, ← hc, formContraction_average]
  have hn : (2 * N : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast NeZero.ne N)
  have he : c = -(formContraction N B) / (2 * N : ℂ) := by
    apply (eq_div_iff hn).mpr
    linear_combination -hk
  rw [hc, he]

theorem formContraction_single (N : ℕ) (a b : SpIndex N) :
    formContraction N (Matrix.single a b (1 : ℂ)) = Matrix.J (Fin N) ℂ b a := by
  change (Matrix.single a b (1 : ℂ) * Matrix.J (Fin N) ℂ).trace = _
  rw [Matrix.trace_single_mul, one_smul]

/-- Haar covariance of any two defining entries, with no conjugation. -/
theorem integral_sp_entry_mul (N : ℕ) [NeZero N] (i j a b : SpIndex N) :
    (∫ g : Sp N, spMatrix g i a * spMatrix g j b ∂spHaar N) =
      Matrix.J (Fin N) ℂ i j * Matrix.J (Fin N) ℂ a b / (2 * N : ℂ) := by
  let L : SpMatrix N →L[ℂ] ℂ :=
    ({ toFun := fun B => B i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : SpMatrix N →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hentry (g : Sp N) : L (tensorSquareAction N g (Matrix.single a b (1 : ℂ))) =
      spMatrix g i a * spMatrix g j b := by
    change (spMatrix g * Matrix.single a b (1 : ℂ) * (spMatrix g).transpose) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp only [Matrix.mul_single_apply_same, mul_one, Matrix.transpose_apply]
    · intro k _ hk
      have hz : (spMatrix g * Matrix.single a b (1 : ℂ)) i k = 0 :=
        Matrix.mul_single_apply_of_ne 1 a b i k hk (spMatrix g)
      rw [hz, zero_mul]
    · simp
  have hJ : Matrix.J (Fin N) ℂ b a = -Matrix.J (Fin N) ℂ a b :=
    congrArg (fun M : SpMatrix N => M a b) (Matrix.J_transpose (Fin N) ℂ)
  calc
    _ = ∫ g : Sp N, L (tensorSquareAction N g (Matrix.single a b (1 : ℂ))) ∂spHaar N := by
      simp only [hentry]
    _ = L ((tensorSquareRepresentation N).average (spHaar N) (Matrix.single a b 1)) := by
      rw [CompactRepresentation.average_apply]
      exact L.integral_comp_comm
        ((tensorSquareRepresentation N).orbit_integrable (spHaar N) (Matrix.single a b 1))
    _ = _ := by
      rw [tensorSquare_average]
      change (-(formContraction N (Matrix.single a b 1)) / (2 * N : ℂ)) *
        Matrix.J (Fin N) ℂ i j = _
      rw [formContraction_single, hJ, neg_neg]
      ring

end BaileyKeating.Analytic
