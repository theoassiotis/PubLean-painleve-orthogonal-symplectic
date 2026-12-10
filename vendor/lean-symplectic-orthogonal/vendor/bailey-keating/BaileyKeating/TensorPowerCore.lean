/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in vendor/QICLean/LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# Matrix tensor powers

Selected algebraic lemmas adapted from LionSR/QICLean, revision
`603fc408b9f4c2a50f2475e1e44843fdc0a9c0ac`,
`Representation/SchurWeylCommutant.lean` and `Representation/UnitaryTwirl.lean`.
The direct product definition replaces the upstream partial-tensor wrapper.
Only these matrix identities are reused, not its unitary character theory.
-/

noncomputable section

namespace BaileyKeating.TensorPower

open Matrix Finset

variable {ι : Type*} {d : ℕ}

def matrix (d : ℕ) (A : Matrix ι ι ℂ) : Matrix (Fin d → ι) (Fin d → ι) ℂ :=
  .of fun x y => ∏ j, A (x j) (y j)

@[simp] theorem matrix_apply (A : Matrix ι ι ℂ) (x y : Fin d → ι) :
    matrix d A x y = ∏ j, A (x j) (y j) := rfl

theorem matrix_mul [Fintype ι] (A B : Matrix ι ι ℂ) :
    matrix d (A * B) = matrix d A * matrix d B := by
  ext x y
  simp only [matrix_apply, mul_apply]
  rw [Finset.prod_univ_sum]
  exact Fintype.sum_congr _ _ fun _ => Finset.prod_mul_distrib

@[simp] theorem matrix_one [DecidableEq ι] : matrix d (1 : Matrix ι ι ℂ) = 1 := by
  ext x y
  rw [matrix_apply]
  by_cases h : x = y
  · subst h
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), one_apply_ne h]

theorem matrix_conjTranspose (A : Matrix ι ι ℂ) :
    (matrix d A)ᴴ = matrix d Aᴴ := by
  ext x y
  simp [matrix_apply, conjTranspose_apply, star_prod]

theorem matrix_neg (A : Matrix ι ι ℂ) :
    matrix d (-A) = (-1 : ℂ) ^ d • matrix d A := by
  ext x y
  change (∏ j : Fin d, -A (x j) (y j)) = (-1 : ℂ) ^ d * ∏ j, A (x j) (y j)
  calc
    (∏ j : Fin d, -A (x j) (y j)) =
        (∏ _ : Fin d, (-1 : ℂ)) * ∏ j, A (x j) (y j) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro j _
      ring
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin]

theorem matrix_unitary [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A ∈ Matrix.unitaryGroup ι ℂ) :
    matrix d A ∈ Matrix.unitaryGroup (Fin d → ι) ℂ := by
  constructor <;> change _ = 1
  · rw [star_eq_conjTranspose, matrix_conjTranspose, ← matrix_mul]
    change matrix d (star A * A) = 1
    rw [hA.1, matrix_one]
  · rw [star_eq_conjTranspose, matrix_conjTranspose, ← matrix_mul]
    change matrix d (A * star A) = 1
    rw [hA.2, matrix_one]

theorem trace_matrix [Fintype ι] (A : Matrix ι ι ℂ) : (matrix d A).trace = A.trace ^ d := by
  simpa only [Matrix.trace, Matrix.diag, matrix_apply] using
    (Fintype.sum_pow (fun i => A i i) d).symm

theorem continuous_matrix (d : ℕ) : Continuous (matrix d : Matrix ι ι ℂ →
    Matrix (Fin d → ι) (Fin d → ι) ℂ) := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  change Continuous (fun A : Matrix ι ι ℂ => ∏ j : Fin d, A (x j) (y j))
  fun_prop

end BaileyKeating.TensorPower
