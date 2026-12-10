module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The explicit matrices in the appendix of arXiv:2407.19233v3 that appear in
the two rank cancellations in the proof of Proposition 4.11. -/

@[expose] public section

namespace ExchangeableArrays.HankelAppendix

noncomputable section

/-- Translate Lean's zero-based matrix index to the appendix's index. -/
def oneBased (i : Fin n) : ℕ := i.val + 1

theorem oneBased_le (i : Fin n) : oneBased i ≤ n := Nat.succ_le_of_lt i.isLt

def entrySign (i : Fin n) (j : Fin m) : ℂ :=
  (-1 : ℂ)^(oneBased i + oneBased j)

private theorem oneBased_add_ne_zero (j : Fin n) (k : ℕ) :
    (oneBased j : ℂ) + (k : ℂ) ≠ 0 := by
  rw [← Nat.cast_add]
  exact Nat.cast_ne_zero.mpr (by simp [oneBased, Nat.add_assoc])

/-- The appendix matrix `Q₁`, with columns indexed by `1, …, ℓ−1`. -/
def Q1 (ℓ : ℕ) : Matrix (Fin ℓ) (Fin (ℓ - 1)) ℂ := fun i j =>
  let c : ℂ := oneBased j
  if oneBased i ≤ oneBased j then
    entrySign i j / (c * (c + 1))
  else if oneBased j + 1 = oneBased i then
    -c / (c + 1)
  else
    0

/-- The appendix matrix `Q̃₁`. -/
def tildeQ1 (ℓ : ℕ) (N : ℂ) : Matrix (Fin ℓ) (Fin (ℓ - 1)) ℂ := fun i j =>
  let c : ℂ := oneBased j
  if oneBased i ≤ oneBased j then
    entrySign i j / (c + 1) * (2 * N / c - c - 2 + (ℓ : ℂ))
  else if oneBased j + 1 = oneBased i then
    -(c * (2 * N - c) + (ℓ : ℂ) - c - 1) / (c + 1)
  else
    0

/-- The printed appendix formula for `Q₀`. -/
def Q0 (ℓ : ℕ) (s : ℂ) : Matrix (Fin ℓ) (Fin (ℓ - 1)) ℂ := fun i j =>
  let c : ℂ := oneBased j
  if oneBased i ≤ oneBased j then
    entrySign i j * (c * ((ℓ : ℂ) - c - 2) + 1 - 2 * s) / (c * (c + 1))
  else if oneBased j + 1 = oneBased i then
    (c * (c + 2 * s) - (ℓ : ℂ) + 1) / (c + 1)
  else
    0

/-- The appendix matrix `Q̂₂`, with columns indexed by `1, …, ℓ−2`. -/
def hatQ2 (ℓ : ℕ) (N : ℂ) : Matrix (Fin ℓ) (Fin (ℓ - 2)) ℂ := fun i j =>
  let c : ℂ := oneBased j
  if oneBased i ≤ oneBased j + 1 then
    entrySign i j * (N + 2) / ((c + 1) * (c + 2))
  else if oneBased j + 2 = oneBased i then
    (c - N) / (c + 2)
  else
    0

/-- The appendix matrix `Q̃₂`. -/
def tildeQ2 (ℓ : ℕ) (N : ℂ) : Matrix (Fin ℓ) (Fin (ℓ - 2)) ℂ := fun i j =>
  let c : ℂ := oneBased j
  if oneBased i ≤ oneBased j + 1 then
    entrySign i j * (N^2 + 3 * N - c * (c + 3) + (c + 2) * ((ℓ : ℂ) - 2)) /
      ((c + 1) * (c + 2))
  else if oneBased j + 2 = oneBased i then
    (-N^2 + N * (2 * c + 1) - c * (c + 1)) / (c + 2)
  else
    0

/-- The printed appendix formula for `Q₂`. -/
def Q2 (ℓ : ℕ) (N s : ℂ) : Matrix (Fin ℓ) (Fin (ℓ - 2)) ℂ := fun i j =>
  let c : ℂ := oneBased j
  if oneBased i ≤ oneBased j + 1 then
    entrySign i j * ((s - 2) * N + c * (c + 3) - (c + 2) * ((ℓ : ℂ) - 2) + 2 * (s - 1)) /
      ((c + 1) * (c + 2))
  else if oneBased j + 2 = oneBased i then
    (c + s) * (c - N) / (c + 2)
  else
    0

/-- The linear terms in rank cancel against one another in the definition of `Q₀`. -/
theorem Q0_eq (ℓ : ℕ) (N s : ℂ) :
    Q0 ℓ s = (-2 * N + 1 - 2 * s) • Q1 ℓ + tildeQ1 ℓ N := by
  ext i j
  have h₀ : (oneBased j : ℂ) ≠ 0 := by simpa using oneBased_add_ne_zero j 0
  have h₁ := oneBased_add_ne_zero j 1
  simp only [Q0, Q1, tildeQ1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> field_simp [h₀, h₁] <;> ring

/-- The quadratic terms in rank cancel against one another in the definition of `Q₂`. -/
theorem Q2_eq (ℓ : ℕ) (N s : ℂ) :
    Q2 ℓ N s = (N + s - 1) • hatQ2 ℓ N - tildeQ2 ℓ N := by
  ext i j
  have h₁ := oneBased_add_ne_zero j 1
  have h₂ := oneBased_add_ne_zero j 2
  simp only [Q2, hatQ2, tildeQ2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> field_simp [h₁, h₂] <;> ring

/-- The constant coefficient of `Q₂` in the rank. -/
def Q2Constant (ℓ : ℕ) (s : ℂ) : Matrix (Fin ℓ) (Fin (ℓ - 2)) ℂ := fun i j =>
  let c : ℂ := oneBased j
  if oneBased i ≤ oneBased j + 1 then
    entrySign i j * (c * (c + 3) - (c + 2) * ((ℓ : ℂ) - 2) + 2 * (s - 1)) /
      ((c + 1) * (c + 2))
  else if oneBased j + 2 = oneBased i then
    (c + s) * c / (c + 2)
  else
    0

/-- The linear coefficient of `Q₂` in the rank. -/
def Q2Linear (ℓ : ℕ) (s : ℂ) : Matrix (Fin ℓ) (Fin (ℓ - 2)) ℂ := fun i j =>
  let c : ℂ := oneBased j
  if oneBased i ≤ oneBased j + 1 then
    entrySign i j * (s - 2) / ((c + 1) * (c + 2))
  else if oneBased j + 2 = oneBased i then
    -(c + s) / (c + 2)
  else
    0

/-- The entrywise affine expression for `Q₂`. -/
theorem Q2_eq_affine (ℓ : ℕ) (N s : ℂ) :
    Q2 ℓ N s = Q2Constant ℓ s + N • Q2Linear ℓ s := by
  ext i j
  simp only [Q2, Q2Constant, Q2Linear, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    div_eq_mul_inv]
  split_ifs <;> ring

/-- The rank polynomial of each entry of `Q₀`. -/
def Q0Polynomial (ℓ : ℕ) (s : ℂ) : Matrix (Fin ℓ) (Fin (ℓ - 1)) (Polynomial ℂ) :=
  fun i j => Polynomial.C (Q0 ℓ s i j)

/-- The rank polynomial of each entry of `Q₂`. -/
def Q2Polynomial (ℓ : ℕ) (s : ℂ) : Matrix (Fin ℓ) (Fin (ℓ - 2)) (Polynomial ℂ) :=
  fun i j => Polynomial.C (Q2Constant ℓ s i j) + Polynomial.C (Q2Linear ℓ s i j) * Polynomial.X

@[simp] theorem Q0Polynomial_eval (ℓ : ℕ) (N s : ℂ) (i : Fin ℓ) (j : Fin (ℓ - 1)) :
    (Q0Polynomial ℓ s i j).eval N = Q0 ℓ s i j := by simp [Q0Polynomial]

@[simp] theorem Q2Polynomial_eval (ℓ : ℕ) (N s : ℂ) (i : Fin ℓ) (j : Fin (ℓ - 2)) :
    (Q2Polynomial ℓ s i j).eval N = Q2 ℓ N s i j := by
  rw [Q2_eq_affine]
  simp only [Q2Polynomial, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm (Q2Linear ℓ s i j) N]

theorem Q0Polynomial_natDegree (ℓ : ℕ) (s : ℂ) (i : Fin ℓ) (j : Fin (ℓ - 1)) :
    (Q0Polynomial ℓ s i j).natDegree = 0 := by simp [Q0Polynomial]

theorem Q2Polynomial_natDegree_le (ℓ : ℕ) (s : ℂ) (i : Fin ℓ) (j : Fin (ℓ - 2)) :
    (Q2Polynomial ℓ s i j).natDegree ≤ 1 := by
  unfold Q2Polynomial
  exact Polynomial.natDegree_add_le_of_degree_le (by simp)
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))

@[simp] theorem Q2Polynomial_coeff_zero (ℓ : ℕ) (s : ℂ) (i : Fin ℓ) (j : Fin (ℓ - 2)) :
    (Q2Polynomial ℓ s i j).coeff 0 = Q2Constant ℓ s i j := by
  simp [Q2Polynomial]

@[simp] theorem Q2Polynomial_coeff_one (ℓ : ℕ) (s : ℂ) (i : Fin ℓ) (j : Fin (ℓ - 2)) :
    (Q2Polynomial ℓ s i j).coeff 1 = Q2Linear ℓ s i j := by
  simp [Q2Polynomial]

end
end ExchangeableArrays.HankelAppendix
