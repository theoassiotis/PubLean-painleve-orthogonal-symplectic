import BaileyKeating.SymplecticTensorPowers
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The tensor square in matrix coordinates

The coordinate equivalence identifies `A ⊗ A` with `B ↦ A B Aᵀ`.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix Finset
open scoped Matrix.Norms.Elementwise

def tensorSquareEquiv (N : ℕ) : SpTensorVector N 2 ≃ₗ[ℂ] SpMatrix N where
  toFun v := fun i j => v ![i, j]
  invFun B := fun x => B (x 0) (x 1)
  left_inv v := by
    funext x
    have hx : (![x 0, x 1] : Fin 2 → SpIndex N) = x := by
      funext k
      fin_cases k <;> rfl
    exact congrArg v hx
  right_inv B := by
    funext i j
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tensorSquareEquiv_action (N : ℕ) (g : Sp N) (v : SpTensorVector N 2) :
    tensorSquareEquiv N (tensorSpAction N 2 g v) =
      spMatrix g * tensorSquareEquiv N v * (spMatrix g).transpose := by
  ext i j
  change (∑ y : Fin 2 → SpIndex N,
    (∏ k : Fin 2, spMatrix g (![i, j] k) (y k)) * v y) = _
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  calc
    (∑ y : Fin 2 → SpIndex N, (spMatrix g i (y 0) * spMatrix g j (y 1)) * v y) =
        ∑ p : SpIndex N × SpIndex N,
          (spMatrix g i p.1 * spMatrix g j p.2) * v ![p.1, p.2] := by
      apply Fintype.sum_equiv (finTwoArrowEquiv (SpIndex N))
      intro y
      congr 1
      congr 1
      ext k
      fin_cases k <;> rfl
    _ = (spMatrix g * tensorSquareEquiv N v * (spMatrix g).transpose) i j := by
      simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, tensorSquareEquiv]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      change (spMatrix g i b * spMatrix g j a) * v ![b, a] =
        (spMatrix g i b * v ![b, a]) * spMatrix g j a
      ring

def tensorSquareAction (N : ℕ) : Representation ℂ (Sp N) (SpMatrix N) where
  toFun g :=
    { toFun B := spMatrix g * B * (spMatrix g).transpose
      map_add' B C := by rw [mul_add, add_mul]
      map_smul' c B := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  map_one' := by
    apply LinearMap.ext
    intro B
    change (1 : SpMatrix N) * B * (1 : SpMatrix N).transpose = B
    simp only [transpose_one, one_mul, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro B
    change (spMatrix g * spMatrix h) * B * (spMatrix g * spMatrix h).transpose =
      spMatrix g * (spMatrix h * B * (spMatrix h).transpose) * (spMatrix g).transpose
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]

def tensorSquareRepresentation (N : ℕ) : CompactRepresentation (Sp N) (SpMatrix N) where
  toRepresentation := tensorSquareAction N
  continuous := by
    apply continuous_clm_apply.mpr
    intro B
    change Continuous (fun g : Sp N => spMatrix g * B * (spMatrix g).transpose)
    have hc := continuous_spMatrix N
    fun_prop

theorem tensorSquareAction_conj (N : ℕ) (g : Sp N) :
    tensorSquareAction N g = (tensorSquareEquiv N).conj (tensorSpAction N 2 g) := by
  apply LinearMap.ext
  intro B
  change spMatrix g * B * (spMatrix g).transpose =
    tensorSquareEquiv N (tensorSpAction N 2 g ((tensorSquareEquiv N).symm B))
  rw [tensorSquareEquiv_action, LinearEquiv.apply_symm_apply]

theorem tensorSquare_character (N : ℕ) (g : Sp N) :
    (tensorSquareRepresentation N).character g = (spMatrix g).trace ^ 2 := by
  change LinearMap.trace ℂ (SpMatrix N) (tensorSquareAction N g) = _
  rw [tensorSquareAction_conj, LinearMap.trace_conj']
  exact tensorSp_character N 2 g

end BaileyKeating.Analytic
