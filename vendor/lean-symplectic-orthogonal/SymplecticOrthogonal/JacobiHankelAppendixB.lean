module

public import ExchangeableArrays.HankelAppendixLowerMatrices
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Scalar extension of the rational hook recurrence matrices. -/

open Finset Matrix
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal.JacobiHankelAppendix

open ExchangeableArrays.HankelAppendix

/-- The rational coefficients of the Appendix matrix `B`. -/
def BRat (l : ℕ) : Matrix (Fin l) (Fin l) ℚ := fun i j =>
  if j.val + 1 = l then (-1 : ℚ) ^ i.val / (l : ℚ)
  else if i.val ≤ j.val then
    (-1 : ℚ) ^ (i.val + j.val + 1) / ((j.val + 1 : ℕ) * (j.val + 2 : ℕ) : ℚ)
  else if j.val + 1 = i.val then -1 / (i.val + 1 : ℕ) else 0

/-- The rational coefficients of the higher-shift Appendix matrix. -/
def higherQRat (l r : ℕ) : Matrix (Fin l) (Fin (l + r)) ℚ := fun i j =>
  if i.val = 0 ∧ j.val ≤ r then (-1 : ℚ) ^ (r - j.val)
  else if i.val + r < j.val then
    (-1 : ℚ) ^ (i.val + j.val + r) * (-(r : ℚ)) /
      (((j.val - r : ℕ) : ℚ) * ((j.val - r + 1 : ℕ) : ℚ))
  else if j.val = i.val + r ∧ i.val ≠ 0 then
    ((i.val + r + 1 : ℕ) : ℚ) / ((i.val + 1 : ℕ) : ℚ)
  else 0

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The Appendix matrix `B` over any rational algebra. -/
def BAlgebra (l : ℕ) : Matrix (Fin l) (Fin l) R := (BRat l).map (algebraMap ℚ R)

/-- The higher-shift Appendix matrix over any rational algebra. -/
def higherQAlgebra (l r : ℕ) : Matrix (Fin l) (Fin (l + r)) R :=
  (higherQRat l r).map (algebraMap ℚ R)

@[simp] theorem BAlgebra_complex (l : ℕ) : BAlgebra ℂ l = B l := by
  ext i j
  simp only [BAlgebra, Matrix.map_apply, BRat, B]
  split_ifs <;> simp only [map_div₀, map_pow, map_neg, map_one, map_natCast, map_mul, map_zero]

@[simp] theorem higherQAlgebra_complex (l r : ℕ) : higherQAlgebra ℂ l r = higherQ l r := by
  ext i j
  simp only [higherQAlgebra, Matrix.map_apply, higherQRat, higherQ]
  split_ifs <;> simp only [map_div₀, map_pow, map_neg, map_one, map_natCast, map_mul, map_zero]

variable {R}

/-- The signed prefix combinations with a higher shift, in a rational module. -/
def shiftedSignedHookCombinationAlgebra (l r : ℕ) (f : ℕ → R) (j : Fin l) : R :=
  if j.val + 1 = l then ∑ k ∈ range (l + r), f k
  else (-1 : ℚ) ^ (j.val + 1) •
    ((∑ k ∈ range (j.val + 1 + r), f k) - ((j.val + 1 + r : ℕ) : ℚ) • f (j.val + 1 + r))

/-- The inverse action written using signed prefix sums. -/
def signedHookCombinationAlgebra (l : ℕ) (f : ℕ → R) : Fin l → R :=
  shiftedSignedHookCombinationAlgebra l 0 f

/-- The inverse action on a finite hook vector. -/
def hookCombinationAlgebra (l : ℕ) (v : Fin l → R) : Fin l → R :=
  signedHookCombinationAlgebra l (fun i => if hi : i < l then (-1 : ℚ) ^ i • v ⟨i, hi⟩ else 0)

private theorem eq_of_forall_complexLinearMap {x y : R}
    (h : ∀ φ : R →ₗ[ℚ] ℂ, φ x = φ y) : x = y := by
  by_contra hne
  obtain ⟨e, he⟩ := Module.Projective.exists_dual_eq_one ℚ (sub_ne_zero.mpr hne)
  let φ : R →ₗ[ℚ] ℂ := (Algebra.linearMap ℚ ℂ).comp e
  have hz : φ (x - y) = 0 := by rw [map_sub, h φ, sub_self]
  simp [φ, he, Algebra.linearMap_apply] at hz

private theorem map_mulVec (φ : R →ₗ[ℚ] ℂ) {m n : Type*} [Fintype n]
    (A : Matrix m n ℚ) (v : n → R) (i : m) :
    φ (((A.map (algebraMap ℚ R)).mulVec v) i) =
      ((A.map (algebraMap ℚ ℂ)).mulVec (φ ∘ v)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Algebra.smul_def, map_sum,
    map_smul, Function.comp_apply]

private theorem map_shiftedSignedHookCombination (φ : R →ₗ[ℚ] ℂ) (l r : ℕ)
    (f : ℕ → R) :
    (φ ∘ shiftedSignedHookCombinationAlgebra l r f) = shiftedSignedHookCombination l r (φ ∘ f) := by
  funext j
  simp only [Function.comp_apply, shiftedSignedHookCombinationAlgebra,
    shiftedSignedHookCombination, hookPrefixSum, hookPrefixDifference]
  split_ifs
  · simp only [map_sum]
  · simp only [map_smul, map_sub, map_sum]
    simp only [Algebra.smul_def, map_pow, map_neg, map_one, map_natCast]

/-- The exact inverse on signed prefix data, extended from the pinned complex identity. -/
theorem BAlgebra_mulVec_signedHookCombination (l : ℕ) (f : ℕ → R) :
    (BAlgebra R l).mulVec (signedHookCombinationAlgebra l f) =
      fun i => (-1 : ℚ) ^ i.val • f i.val := by
  funext i
  apply eq_of_forall_complexLinearMap
  intro φ
  rw [BAlgebra, map_mulVec]
  change ((BAlgebra ℂ l).mulVec (φ ∘ signedHookCombinationAlgebra l f)) i = _
  rw [BAlgebra_complex, signedHookCombinationAlgebra, map_shiftedSignedHookCombination]
  simp only [map_smul]
  simpa only [signedHookCombination, Function.comp_apply, Algebra.smul_def,
    map_pow, map_neg, map_one] using
    congrFun (B_mulVec_signedHookCombination l (φ ∘ f)) i

/-- The exact inverse action on arbitrary hook vectors over a rational algebra. -/
theorem BAlgebra_mulVec_hookCombination (l : ℕ) (v : Fin l → R) :
    (BAlgebra R l).mulVec (hookCombinationAlgebra l v) = v := by
  rw [hookCombinationAlgebra, BAlgebra_mulVec_signedHookCombination]
  funext i
  rw [dite_eq_left i.isLt, ← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- The exact higher-shift action using the rational `higherQ` coefficients. -/
theorem BAlgebra_mulVec_shiftedSignedHookCombination_eq_higherQ (l r : ℕ) (f : ℕ → R) :
    (BAlgebra R l).mulVec (shiftedSignedHookCombinationAlgebra l r f) =
      (-1 : ℚ) ^ r • ((higherQAlgebra R l r).mulVec fun j => (-1 : ℚ) ^ j.val • f j.val) := by
  funext i
  apply eq_of_forall_complexLinearMap
  intro φ
  rw [BAlgebra, map_mulVec]
  change ((BAlgebra ℂ l).mulVec (φ ∘ shiftedSignedHookCombinationAlgebra l r f)) i = _
  rw [BAlgebra_complex, map_shiftedSignedHookCombination, Pi.smul_apply, map_smul,
    higherQAlgebra, map_mulVec]
  change ((B l).mulVec (shiftedSignedHookCombination l r (φ ∘ f))) i =
    (-1 : ℚ) ^ r • ((higherQAlgebra ℂ l r).mulVec (φ ∘ fun j => (-1 : ℚ) ^ j.val • f j.val)) i
  rw [higherQAlgebra_complex]
  simp only [Function.comp_def, map_smul]
  have h := congrFun (B_mulVec_shiftedSignedHookCombination_eq_higherQ l r (φ ∘ f)) i
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [Algebra.smul_def, map_pow, map_neg, map_one]
  exact h

def entrySignRat {l m : ℕ} (i : Fin l) (j : Fin m) : ℚ :=
  (-1 : ℚ) ^ (oneBased i + oneBased j)

/-- The rational coefficients of the first lower-shift matrix. -/
def Q1Rat (l : ℕ) : Matrix (Fin l) (Fin (l - 1)) ℚ := fun i j =>
  let c : ℚ := oneBased j
  if oneBased i ≤ oneBased j then entrySignRat i j / (c * (c + 1))
  else if oneBased j + 1 = oneBased i then -c / (c + 1)
  else 0

/-- The rational coefficients of the second lower-shift matrix. -/
def hatQ2Rat (l : ℕ) (N : ℚ) : Matrix (Fin l) (Fin (l - 2)) ℚ := fun i j =>
  let c : ℚ := oneBased j
  if oneBased i ≤ oneBased j + 1 then entrySignRat i j * (N + 2) / ((c + 1) * (c + 2))
  else if oneBased j + 2 = oneBased i then (c - N) / (c + 2)
  else 0

/-- The rational coefficients of the first weighted lower-shift matrix. -/
def tildeQ1Rat (l : ℕ) (N : ℚ) : Matrix (Fin l) (Fin (l - 1)) ℚ := fun i j =>
  let c : ℚ := oneBased j
  if oneBased i ≤ oneBased j then entrySignRat i j / (c + 1) * (2 * N / c - c - 2 + (l : ℚ))
  else if oneBased j + 1 = oneBased i then -(c * (2 * N - c) + (l : ℚ) - c - 1) / (c + 1)
  else 0

/-- The rational coefficients of the second weighted lower-shift matrix. -/
def tildeQ2Rat (l : ℕ) (N : ℚ) : Matrix (Fin l) (Fin (l - 2)) ℚ := fun i j =>
  let c : ℚ := oneBased j
  if oneBased i ≤ oneBased j + 1 then
    entrySignRat i j * (N ^ 2 + 3 * N - c * (c + 3) + (c + 2) * ((l : ℚ) - 2)) /
      ((c + 1) * (c + 2))
  else if oneBased j + 2 = oneBased i then (-N ^ 2 + N * (2 * c + 1) - c * (c + 1)) / (c + 2)
  else 0

variable (R)

def Q1Algebra (l : ℕ) : Matrix (Fin l) (Fin (l - 1)) R := (Q1Rat l).map (algebraMap ℚ R)

def hatQ2Algebra (l : ℕ) (N : ℚ) : Matrix (Fin l) (Fin (l - 2)) R :=
  (hatQ2Rat l N).map (algebraMap ℚ R)

def tildeQ1Algebra (l : ℕ) (N : ℚ) : Matrix (Fin l) (Fin (l - 1)) R :=
  (tildeQ1Rat l N).map (algebraMap ℚ R)

def tildeQ2Algebra (l : ℕ) (N : ℚ) : Matrix (Fin l) (Fin (l - 2)) R :=
  (tildeQ2Rat l N).map (algebraMap ℚ R)

@[simp] theorem Q1Algebra_complex (l : ℕ) : Q1Algebra ℂ l = Q1 l := by
  ext i j
  simp only [Q1Algebra, Matrix.map_apply, Q1Rat, Q1, entrySignRat, entrySign]
  split_ifs <;> simp only [map_add, map_div₀, map_pow, map_neg, map_one, map_natCast,
    map_mul, map_zero]

@[simp] theorem hatQ2Algebra_complex (l : ℕ) (N : ℚ) :
    hatQ2Algebra ℂ l N = hatQ2 l (algebraMap ℚ ℂ N) := by
  ext i j
  simp only [hatQ2Algebra, Matrix.map_apply, hatQ2Rat, hatQ2, entrySignRat, entrySign]
  split_ifs <;> simp only [map_add, map_sub, map_div₀, map_pow, map_neg, map_one,
    map_ofNat, map_natCast, map_mul, map_zero]

@[simp] theorem tildeQ1Algebra_complex (l : ℕ) (N : ℚ) :
    tildeQ1Algebra ℂ l N = tildeQ1 l (algebraMap ℚ ℂ N) := by
  ext i j
  simp only [tildeQ1Algebra, Matrix.map_apply, tildeQ1Rat, tildeQ1, entrySignRat, entrySign]
  split_ifs <;> simp only [map_add, map_sub, map_div₀, map_pow, map_neg, map_one,
    map_ofNat, map_natCast, map_mul, map_zero]

@[simp] theorem tildeQ2Algebra_complex (l : ℕ) (N : ℚ) :
    tildeQ2Algebra ℂ l N = tildeQ2 l (algebraMap ℚ ℂ N) := by
  ext i j
  simp only [tildeQ2Algebra, Matrix.map_apply, tildeQ2Rat, tildeQ2, entrySignRat, entrySign]
  split_ifs <;> simp only [map_add, map_sub, map_div₀, map_pow, map_neg, map_one,
    map_ofNat, map_natCast, map_mul, map_zero]

private theorem tildeQ1Rat_eq (l : ℕ) (N : ℚ) :
    tildeQ1Rat l N = (2 * N) • Q1Rat l + tildeQ1Rat l 0 := by
  ext i j
  have hc : (oneBased j : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by simp [oneBased])
  have hc' : (oneBased j : ℚ) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero (oneBased j))
  simp only [tildeQ1Rat, Q1Rat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> field_simp [hc, hc'] <;> ring

/-- The linear rank term of the first weighted lower-shift matrix. -/
theorem tildeQ1Algebra_eq (l : ℕ) (N : ℚ) :
    tildeQ1Algebra R l N = (algebraMap ℚ R (2 * N)) • Q1Algebra R l + tildeQ1Algebra R l 0 := by
  ext i j
  simp only [tildeQ1Algebra, Q1Algebra, Matrix.map_apply, tildeQ1Rat_eq l N,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul]

variable {R}

/-- The sign convention for indexing a hook by its number of rows minus one. -/
def signedHookValues (x : ℕ → R) (q : ℕ) : R := (-1 : ℚ) ^ q • x q

/-- The two lower-shift prefix combinations over a rational algebra. -/
def lowerSignedHookCombinationAlgebra (l b : ℕ) (g f : ℕ → R) (j : Fin l) : R :=
  if j.val + 1 = l then ∑ k ∈ range (l - b), f k
  else (-1 : ℚ) ^ (j.val + 1) • (if b ≤ j.val + 1 then
    let q := j.val + 1 - b
    (∑ k ∈ range q, f k) - (q : ℚ) • f q + g q
  else 0)

/-- The lower-shift combination with a constant zero-shift contribution. -/
def delayedSignedHookCombinationAlgebra (l b : ℕ) (A : ℚ) (f : ℕ → R) : Fin l → R :=
  lowerSignedHookCombinationAlgebra l b (fun q => A • f q) f

/-- The weighted lower-shift combination with its zero-shift coefficient. -/
def weightedLowerShiftCombinationAlgebra (l b : ℕ) (N A : ℚ) (x : ℕ → R) : Fin l → R :=
  lowerSignedHookCombinationAlgebra l b
    (fun q => (A + (q : ℚ) * ((l - b : ℕ) - (q : ℚ) - 1)) • signedHookValues x q)
    (fun q => (2 * N - 2 * ((q + 1 : ℕ) : ℚ) + ((l - b : ℕ) : ℚ)) • signedHookValues x q)

private theorem map_lowerSignedHookCombination (φ : R →ₗ[ℚ] ℂ) (l b : ℕ)
    (g f : ℕ → R) :
    (φ ∘ lowerSignedHookCombinationAlgebra l b g f) =
      lowerSignedHookCombination l b (φ ∘ g) (φ ∘ f) := by
  funext j
  simp only [Function.comp_apply, lowerSignedHookCombinationAlgebra, lowerSignedHookCombination,
    hookPrefixSum, delayedHookDifference, hookPrefixDifference]
  split_ifs with hlast hq
  · simp only [map_sum]
  · simp only [map_smul, map_add, map_sub, map_sum]
    simp only [Algebra.smul_def, map_pow, map_neg, map_one, map_natCast]
  · simp only [smul_zero, map_zero, mul_zero]

private theorem map_delayedSignedHookCombination (φ : R →ₗ[ℚ] ℂ) (l b : ℕ) (A : ℚ)
    (x : ℕ → R) :
    (φ ∘ delayedSignedHookCombinationAlgebra l b A (signedHookValues x)) =
      delayedSignedHookCombination l b (algebraMap ℚ ℂ A)
        (fun q => (-1 : ℂ) ^ q * φ (x q)) := by
  rw [delayedSignedHookCombinationAlgebra, delayedSignedHookCombination,
    map_lowerSignedHookCombination]
  simp only [Function.comp_def, signedHookValues, map_smul]
  simp only [Algebra.smul_def, map_pow, map_neg, map_one]

private theorem map_weightedLowerShiftCombination (φ : R →ₗ[ℚ] ℂ) (l b : ℕ) (N A : ℚ)
    (x : ℕ → R) :
    (φ ∘ weightedLowerShiftCombinationAlgebra l b N A x) =
      weightedLowerShiftCombination l b (algebraMap ℚ ℂ N) (algebraMap ℚ ℂ A) (φ ∘ x) := by
  rw [weightedLowerShiftCombinationAlgebra, weightedLowerShiftCombination,
    map_lowerSignedHookCombination]
  simp only [Function.comp_def, signedHookValues, lowerHookWeight, map_smul]
  simp only [Algebra.smul_def, map_add, map_mul, map_sub, map_ofNat, map_pow, map_neg,
    map_one, map_natCast]

/-- The first lower-shift action over any rational algebra. -/
theorem BAlgebra_mulVec_delayed_one (n : ℕ) (hn : 0 < n) (x : ℕ → R) :
    (BAlgebra R (n + 1)).mulVec
      (delayedSignedHookCombinationAlgebra (n + 1) 1 0 (signedHookValues x)) =
      (Q1Algebra R (n + 1)).mulVec (fun j => x j.val) := by
  funext i
  apply eq_of_forall_complexLinearMap
  intro φ
  rw [BAlgebra, map_mulVec, Q1Algebra, map_mulVec]
  change (BAlgebra ℂ (n + 1) *ᵥ (φ ∘ _)) i = (Q1Algebra ℂ (n + 1) *ᵥ (φ ∘ _)) i
  rw [BAlgebra_complex, Q1Algebra_complex, map_delayedSignedHookCombination, map_zero]
  exact congrFun (B_mulVec_delayed_one n hn (φ ∘ x)) i

/-- The second lower-shift action over any rational algebra. -/
theorem BAlgebra_mulVec_delayed_two (n : ℕ) (hn : 2 ≤ n) (N : ℚ) (x : ℕ → R) :
    (BAlgebra R (n + 1)).mulVec
      (delayedSignedHookCombinationAlgebra (n + 1) 2 N (signedHookValues x)) =
      (hatQ2Algebra R (n + 1) N).mulVec (fun j => x j.val) := by
  funext i
  apply eq_of_forall_complexLinearMap
  intro φ
  rw [BAlgebra, map_mulVec, hatQ2Algebra, map_mulVec]
  change (BAlgebra ℂ (n + 1) *ᵥ (φ ∘ _)) i = (hatQ2Algebra ℂ (n + 1) N *ᵥ (φ ∘ _)) i
  rw [BAlgebra_complex, hatQ2Algebra_complex, map_delayedSignedHookCombination]
  exact congrFun (B_mulVec_delayed_two n hn (algebraMap ℚ ℂ N) (φ ∘ x)) i

/-- The first weighted lower-shift action over any rational algebra. -/
theorem BAlgebra_mulVec_weightedLower_one (n : ℕ) (hn : 0 < n) (N : ℚ) (x : ℕ → R) :
    (BAlgebra R (n + 1)).mulVec (weightedLowerShiftCombinationAlgebra (n + 1) 1 N 0 x) =
      (tildeQ1Algebra R (n + 1) N).mulVec (fun j => x j.val) := by
  funext i
  apply eq_of_forall_complexLinearMap
  intro φ
  rw [BAlgebra, map_mulVec, tildeQ1Algebra, map_mulVec]
  change (BAlgebra ℂ (n + 1) *ᵥ (φ ∘ _)) i = (tildeQ1Algebra ℂ (n + 1) N *ᵥ (φ ∘ _)) i
  rw [BAlgebra_complex, tildeQ1Algebra_complex, map_weightedLowerShiftCombination, map_zero]
  exact congrFun (B_mulVec_weightedLower_one n hn (algebraMap ℚ ℂ N) (φ ∘ x)) i

/-- The second weighted lower-shift action over any rational algebra. -/
theorem BAlgebra_mulVec_weightedLower_two (n : ℕ) (hn : 2 ≤ n) (N : ℚ) (x : ℕ → R) :
    (BAlgebra R (n + 1)).mulVec
      (weightedLowerShiftCombinationAlgebra (n + 1) 2 N (N * (N - 1) + ((n + 1 - 2 : ℕ) : ℚ)) x) =
      (tildeQ2Algebra R (n + 1) N).mulVec (fun j => x j.val) := by
  funext i
  apply eq_of_forall_complexLinearMap
  intro φ
  rw [BAlgebra, map_mulVec, tildeQ2Algebra, map_mulVec]
  change (BAlgebra ℂ (n + 1) *ᵥ (φ ∘ _)) i = (tildeQ2Algebra ℂ (n + 1) N *ᵥ (φ ∘ _)) i
  rw [BAlgebra_complex, tildeQ2Algebra_complex, map_weightedLowerShiftCombination,
    map_add, map_mul, map_sub, map_one, map_natCast]
  exact congrFun (B_mulVec_weightedLower_two n hn (algebraMap ℚ ℂ N) (φ ∘ x)) i

end SymplecticOrthogonal.JacobiHankelAppendix
