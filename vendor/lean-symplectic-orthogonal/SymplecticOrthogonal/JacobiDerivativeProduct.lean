module

public import SymplecticOrthogonal.Ensembles
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The deterministic eigenvalue-pair calculation behind Proposition 3.1.
The normalized pair is written as `w + (1-w)^2/(4x)`, where `w=exp(-iθ)`.
Its derivatives at zero have a common phase and nonnegative real amplitudes. -/

open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

def jacobiLinearPhase (c : ℂ) (θ : ℝ) : ℂ := Complex.exp (c * (θ : ℂ))

theorem contDiff_jacobiLinearPhase (c : ℂ) (n : ℕ) :
    ContDiff ℝ n (jacobiLinearPhase c) := by
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem iteratedDeriv_jacobiLinearPhase (c : ℂ) (n : ℕ) :
    iteratedDeriv n (jacobiLinearPhase c) = fun θ => c ^ n * jacobiLinearPhase c θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext θ
    have hd : HasDerivAt (jacobiLinearPhase c) (jacobiLinearPhase c θ * c) θ := by
      change HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) _ θ
      simpa only [id_eq, mul_one, jacobiLinearPhase] using
        (((hasDerivAt_id (θ : ℂ)).const_mul c).cexp).comp_ofReal
    rw [(hd.const_mul (c ^ n)).deriv]
    ring

/-- The normalized angular eigenvalue pair in Jacobi coordinates. -/
def jacobiAngularPair (x θ : ℝ) : ℂ :=
  jacobiLinearPhase (-Complex.I) θ +
    (1 - jacobiLinearPhase (-Complex.I) θ) ^ 2 / (4 * (x : ℂ))

theorem jacobiAngularPair_zero (x : ℝ) : jacobiAngularPair x 0 = 1 := by
  simp [jacobiAngularPair, jacobiLinearPhase]

theorem contDiff_jacobiAngularPair (x : ℝ) (n : ℕ) :
    ContDiff ℝ n (jacobiAngularPair x) :=
  (contDiff_jacobiLinearPhase _ _).add
    (((contDiff_const.sub (contDiff_jacobiLinearPhase _ _)).pow 2).div_const _)

private theorem jacobiAngularPair_expansion (x θ : ℝ) :
    jacobiAngularPair x θ = 1 / (4 * (x : ℂ)) +
      ((1 - 2 / (4 * (x : ℂ))) * jacobiLinearPhase (-Complex.I) θ +
        (1 / (4 * (x : ℂ))) * jacobiLinearPhase (-2 * Complex.I) θ) := by
  have hsq : jacobiLinearPhase (-Complex.I) θ ^ 2 =
      jacobiLinearPhase (-2 * Complex.I) θ := by
    rw [pow_two, jacobiLinearPhase, jacobiLinearPhase, ← Complex.exp_add]
    congr 1
    ring
  unfold jacobiAngularPair
  calc
    _ = 1 / (4 * (x : ℂ)) +
        ((1 - 2 / (4 * (x : ℂ))) * jacobiLinearPhase (-Complex.I) θ +
          (1 / (4 * (x : ℂ))) * jacobiLinearPhase (-Complex.I) θ ^ 2) := by ring
    _ = _ := by rw [hsq]

/-- The real factor multiplying `(-i)^n`; degree zero is kept separately. -/
def jacobiPairDerivativeAmplitude (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1 else 1 + ((2 : ℝ) ^ n - 2) / (4 * x)

@[simp] theorem jacobiPairDerivativeAmplitude_zero (x : ℝ) :
    jacobiPairDerivativeAmplitude 0 x = 1 := by simp [jacobiPairDerivativeAmplitude]

@[simp] theorem jacobiPairDerivativeAmplitude_one (x : ℝ) :
    jacobiPairDerivativeAmplitude 1 x = 1 := by simp [jacobiPairDerivativeAmplitude]

/-- Every positive-order pair derivative has the phase `(-i)^n` and the
factor appearing in the product expansion of Proposition 3.1. -/
theorem iteratedDeriv_jacobiAngularPair_pos (x : ℝ) (n : ℕ) (hn : 0 < n) :
    iteratedDeriv n (jacobiAngularPair x) 0 =
      (-Complex.I) ^ n * (1 + (((2 : ℝ) ^ n - 2) / (4 * x) : ℝ) : ℂ) := by
  have hfun : jacobiAngularPair x = fun θ => 1 / (4 * (x : ℂ)) +
      ((1 - 2 / (4 * (x : ℂ))) * jacobiLinearPhase (-Complex.I) θ +
        (1 / (4 * (x : ℂ))) * jacobiLinearPhase (-2 * Complex.I) θ) :=
    funext (jacobiAngularPair_expansion x)
  rw [hfun, iteratedDeriv_const_add hn,
    iteratedDeriv_fun_add
      (contDiff_const.mul (contDiff_jacobiLinearPhase (-Complex.I) n)).contDiffAt
      (contDiff_const.mul (contDiff_jacobiLinearPhase (-2 * Complex.I) n)).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_jacobiLinearPhase, iteratedDeriv_jacobiLinearPhase]
  simp only [jacobiLinearPhase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hpow : (-2 * Complex.I) ^ n = (2 : ℂ) ^ n * (-Complex.I) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hpow]
  push_cast
  ring

theorem iteratedDeriv_jacobiAngularPair (x : ℝ) (n : ℕ) :
    iteratedDeriv n (jacobiAngularPair x) 0 =
      (-Complex.I) ^ n * (jacobiPairDerivativeAmplitude n x : ℂ) := by
  cases n with
  | zero => simp [jacobiPairDerivativeAmplitude, jacobiAngularPair_zero]
  | succ n =>
    simpa only [jacobiPairDerivativeAmplitude, Nat.succ_ne_zero, ite_false,
      Complex.ofReal_add, Complex.ofReal_one] using
      iteratedDeriv_jacobiAngularPair_pos x (n + 1) (Nat.succ_pos n)

theorem jacobiPairDerivativeAmplitude_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 ≤ jacobiPairDerivativeAmplitude n x := by
  unfold jacobiPairDerivativeAmplitude
  split_ifs with hn
  · exact zero_le_one
  · have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hp : (2 : ℝ) ≤ 2 ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn'
    exact add_nonneg zero_le_one
      (div_nonneg (sub_nonneg.mpr hp) (mul_pos (by norm_num) hx).le)

theorem norm_iteratedDeriv_jacobiAngularPair {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ‖iteratedDeriv n (jacobiAngularPair x) 0‖ = jacobiPairDerivativeAmplitude n x := by
  rw [iteratedDeriv_jacobiAngularPair, norm_mul, norm_pow]
  simp only [norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (jacobiPairDerivativeAmplitude_nonneg hx n)]

/-- A finite product of normalized Jacobi eigenvalue pairs. -/
def jacobiAngularProduct : List ℝ → ℝ → ℂ
  | [], _ => 1
  | x :: xs, θ => jacobiAngularPair x θ * jacobiAngularProduct xs θ

/-- The iterated product rule, with the common complex phase removed.
This binomial recursion is an equivalent finite expansion of the derivatives. -/
def jacobiAngularProductAmplitude : List ℝ → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | x :: xs, n => ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * jacobiPairDerivativeAmplitude j x *
        jacobiAngularProductAmplitude xs (n - j)

theorem contDiff_jacobiAngularProduct (xs : List ℝ) (n : ℕ) :
    ContDiff ℝ n (jacobiAngularProduct xs) := by
  induction xs with
  | nil => exact contDiff_const
  | cons x xs ih => exact (contDiff_jacobiAngularPair x n).mul ih

theorem jacobiAngularProduct_zero (xs : List ℝ) : jacobiAngularProduct xs 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [jacobiAngularProduct, jacobiAngularPair_zero, one_mul, ih]

@[simp] theorem jacobiAngularProductAmplitude_zero (xs : List ℝ) :
    jacobiAngularProductAmplitude xs 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [jacobiAngularProductAmplitude, ih]

@[simp] theorem jacobiAngularProductAmplitude_one (xs : List ℝ) :
    jacobiAngularProductAmplitude xs 1 = (xs.length : ℝ) := by
  induction xs with
  | nil => simp [jacobiAngularProductAmplitude]
  | cons x xs ih =>
    simp [jacobiAngularProductAmplitude, Finset.sum_range_succ, ih]

theorem jacobiAngularProduct_ofFn {N : ℕ} (x : Fin N → ℝ) (θ : ℝ) :
    jacobiAngularProduct (List.ofFn x) θ = ∏ j, jacobiAngularPair (x j) θ := by
  induction N with
  | zero => simp [jacobiAngularProduct]
  | succ N ih => rw [List.ofFn_succ, jacobiAngularProduct, Fin.prod_univ_succ, ih]

/-- Expanding by the coordinates that supply the quadratic correction gives
the finite-subset form of the elementary-symmetric expansion. -/
theorem jacobiAngularProduct_ofFn_eq_sum_powerset {N : ℕ} (x : Fin N → ℝ) (θ : ℝ) :
    jacobiAngularProduct (List.ofFn x) θ =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
        jacobiLinearPhase (-Complex.I) θ ^ (N - S.card) *
          ((1 - jacobiLinearPhase (-Complex.I) θ) ^ 2 / 4) ^ S.card *
            ∏ j ∈ S, (x j : ℂ)⁻¹ := by
  classical
  let w := jacobiLinearPhase (-Complex.I) θ
  let f (j : Fin N) := ((1 - w) ^ 2 / 4) * (x j : ℂ)⁻¹
  let g (_ : Fin N) := w
  rw [jacobiAngularProduct_ofFn]
  calc
    _ = ∏ j : Fin N, (f j + g j) := by
      apply Finset.prod_congr rfl
      intro j _
      simp only [f, g, w, jacobiAngularPair, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
        (∏ j ∈ S, f j) * ∏ j ∈ Finset.univ \ S, g j := Finset.prod_add f g Finset.univ
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S hS
      have hc : (Finset.univ \ S).card = N - S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      simp only [f, g, Finset.prod_mul_distrib, Finset.prod_const, hc, w]
      ring

/-- Grouping the subsets by cardinality gives an exact elementary-symmetric
expansion, in which the term of order `j` vanishes to order `2j` at zero. -/
theorem jacobiAngularProduct_ofFn_eq_elementary_sum {N : ℕ} (x : Fin N → ℝ) (θ : ℝ) :
    jacobiAngularProduct (List.ofFn x) θ =
      ∑ j ∈ Finset.range (N + 1),
        jacobiLinearPhase (-Complex.I) θ ^ (N - j) *
          ((1 - jacobiLinearPhase (-Complex.I) θ) ^ 2 / 4) ^ j *
            (finiteElementary j (fun i => (x i)⁻¹) : ℂ) := by
  classical
  rw [jacobiAngularProduct_ofFn_eq_sum_powerset, Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro j _
  simp only [finiteElementary, Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_inv]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [(Finset.mem_powersetCard.mp hS).2]

theorem iteratedDeriv_jacobiAngularProduct (xs : List ℝ) (n : ℕ) :
    iteratedDeriv n (jacobiAngularProduct xs) 0 =
      (-Complex.I) ^ n * (jacobiAngularProductAmplitude xs n : ℂ) := by
  induction xs generalizing n with
  | nil =>
    simp only [jacobiAngularProduct, iteratedDeriv_const, jacobiAngularProductAmplitude]
    split_ifs with hn
    · simp [hn]
    · simp
  | cons x xs ih =>
    change iteratedDeriv n (fun θ => jacobiAngularPair x θ * jacobiAngularProduct xs θ) 0 = _
    rw [iteratedDeriv_fun_mul (contDiff_jacobiAngularPair x n).contDiffAt
      (contDiff_jacobiAngularProduct xs n).contDiffAt]
    simp_rw [iteratedDeriv_jacobiAngularPair, ih]
    rw [jacobiAngularProductAmplitude, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hp : (-Complex.I) ^ j * (-Complex.I) ^ (n - j) = (-Complex.I) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hjn]
    push_cast
    calc
      _ = ((-Complex.I) ^ j * (-Complex.I) ^ (n - j)) *
          ((n.choose j : ℂ) * (jacobiPairDerivativeAmplitude j x : ℂ) *
            (jacobiAngularProductAmplitude xs (n - j) : ℂ)) := by ring
      _ = _ := by rw [hp]

theorem jacobiAngularProductAmplitude_nonneg {xs : List ℝ} (hx : ∀ x ∈ xs, 0 < x)
    (n : ℕ) : 0 ≤ jacobiAngularProductAmplitude xs n := by
  induction xs generalizing n with
  | nil => simp only [jacobiAngularProductAmplitude]; split <;> positivity
  | cons x xs ih =>
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (jacobiPairDerivativeAmplitude_nonneg (hx x (by simp)) j))
      (ih (fun y hy => hx y (by simp [hy])) _)

/-- Absolute derivatives of the finite product are exactly its nonnegative
real product-rule expansion, without an estimate or loss from cancellation. -/
theorem norm_iteratedDeriv_jacobiAngularProduct {xs : List ℝ}
    (hx : ∀ x ∈ xs, 0 < x) (n : ℕ) :
    ‖iteratedDeriv n (jacobiAngularProduct xs) 0‖ = jacobiAngularProductAmplitude xs n := by
  rw [iteratedDeriv_jacobiAngularProduct, norm_mul, norm_pow]
  simp only [norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (jacobiAngularProductAmplitude_nonneg hx n)]

/-- The torus eigenvalue-pair factor before normalization. -/
def torusEigenvaluePair (φ θ : ℝ) : ℂ :=
  (1 - jacobiLinearPhase (-Complex.I) θ * Complex.exp (Complex.I * (φ : ℂ))) *
    (1 - jacobiLinearPhase (-Complex.I) θ * Complex.exp (-Complex.I * (φ : ℂ)))

/-- The change of variables `x=(1-cos φ)/2` gives the normalized Jacobi pair. -/
theorem torusEigenvaluePair_div (φ θ : ℝ) {x : ℝ} (hx : x ≠ 0)
    (hφ : x = (1 - Real.cos φ) / 2) :
    torusEigenvaluePair φ θ / (4 * (x : ℂ)) = jacobiAngularPair x θ := by
  have hsum : Complex.exp (Complex.I * (φ : ℂ)) +
      Complex.exp (-Complex.I * (φ : ℂ)) = 2 * (Real.cos φ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      show -Complex.I * (φ : ℂ) = -((φ : ℂ) * Complex.I) by ring]
    ring_nf
  have hprod : Complex.exp (Complex.I * (φ : ℂ)) *
      Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hcos : (Real.cos φ : ℂ) = 1 - 2 * (x : ℂ) := by
    have h : Real.cos φ = 1 - 2 * x := by linarith
    exact_mod_cast h
  have hpair : torusEigenvaluePair φ θ =
      (1 - jacobiLinearPhase (-Complex.I) θ) ^ 2 + 4 * (x : ℂ) * jacobiLinearPhase (-Complex.I) θ := by
    unfold torusEigenvaluePair
    calc
      _ = 1 - jacobiLinearPhase (-Complex.I) θ *
          (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) +
          jacobiLinearPhase (-Complex.I) θ ^ 2 *
            (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) := by ring
      _ = _ := by rw [hsum, hprod, hcos]; ring
  rw [hpair, jacobiAngularPair]
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hx']
  ring

theorem torusEigenvaluePair_zero (φ : ℝ) {x : ℝ} (hx : x ≠ 0)
    (hφ : x = (1 - Real.cos φ) / 2) :
    torusEigenvaluePair φ 0 = 4 * (x : ℂ) := by
  have h := torusEigenvaluePair_div φ 0 hx hφ
  rw [jacobiAngularPair_zero, div_eq_one_iff_eq] at h
  · exact h
  · exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hx)

/-- Exact normalization of all torus eigenvalue pairs, before taking a derivative. -/
theorem torusEigenvaluePair_product_div {N : ℕ} (φ x : Fin N → ℝ)
    (hx : ∀ j, x j ≠ 0) (hφ : ∀ j, x j = (1 - Real.cos (φ j)) / 2) (θ : ℝ) :
    (∏ j, torusEigenvaluePair (φ j) θ) / (∏ j, (4 * (x j : ℂ))) =
      jacobiAngularProduct (List.ofFn x) θ := by
  rw [jacobiAngularProduct_ofFn, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ => torusEigenvaluePair_div (φ j) θ (hx j) (hφ j)

/-- The deterministic torus product has the exact common-phase derivative
expansion needed before applying the Jacobi change of measure. -/
theorem iteratedDeriv_torusEigenvaluePair_product_div {N : ℕ} (φ x : Fin N → ℝ)
    (hx : ∀ j, x j ≠ 0) (hφ : ∀ j, x j = (1 - Real.cos (φ j)) / 2) (n : ℕ) :
    iteratedDeriv n (fun θ => (∏ j, torusEigenvaluePair (φ j) θ) /
      (∏ j, (4 * (x j : ℂ)))) 0 =
      (-Complex.I) ^ n * (jacobiAngularProductAmplitude (List.ofFn x) n : ℂ) := by
  rw [show (fun θ => (∏ j, torusEigenvaluePair (φ j) θ) / (∏ j, (4 * (x j : ℂ)))) =
      jacobiAngularProduct (List.ofFn x) from funext (torusEigenvaluePair_product_div φ x hx hφ)]
  exact iteratedDeriv_jacobiAngularProduct _ _

theorem norm_iteratedDeriv_torusEigenvaluePair_product_div {N : ℕ} (φ x : Fin N → ℝ)
    (hx : ∀ j, 0 < x j) (hφ : ∀ j, x j = (1 - Real.cos (φ j)) / 2) (n : ℕ) :
    ‖iteratedDeriv n (fun θ => (∏ j, torusEigenvaluePair (φ j) θ) /
      (∏ j, (4 * (x j : ℂ)))) 0‖ =
      jacobiAngularProductAmplitude (List.ofFn x) n := by
  rw [iteratedDeriv_torusEigenvaluePair_product_div φ x (fun j => (hx j).ne') hφ,
    norm_mul, norm_pow]
  have hxs : ∀ y ∈ List.ofFn x, 0 < y := by
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact hx j
  simp only [norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (jacobiAngularProductAmplitude_nonneg hxs n)]

/-- Equivalently, the derivative of the unnormalized torus product divided by
its value at zero has the stated common phase and real expansion. -/
theorem iteratedDeriv_torusEigenvaluePair_product_ratio {N : ℕ} (φ x : Fin N → ℝ)
    (hx : ∀ j, x j ≠ 0) (hφ : ∀ j, x j = (1 - Real.cos (φ j)) / 2) (n : ℕ) :
    iteratedDeriv n (fun θ => ∏ j, torusEigenvaluePair (φ j) θ) 0 /
      (∏ j, torusEigenvaluePair (φ j) 0) =
      (-Complex.I) ^ n * (jacobiAngularProductAmplitude (List.ofFn x) n : ℂ) := by
  have hnormal : (∏ j, torusEigenvaluePair (φ j) 0) = ∏ j, (4 * (x j : ℂ)) :=
    Finset.prod_congr rfl fun j _ => torusEigenvaluePair_zero (φ j) (hx j) (hφ j)
  rw [hnormal, ← iteratedDeriv_div_const]
  exact iteratedDeriv_torusEigenvaluePair_product_div φ x hx hφ n

theorem norm_iteratedDeriv_torusEigenvaluePair_product_ratio {N : ℕ} (φ x : Fin N → ℝ)
    (hx : ∀ j, 0 < x j) (hφ : ∀ j, x j = (1 - Real.cos (φ j)) / 2) (n : ℕ) :
    ‖iteratedDeriv n (fun θ => ∏ j, torusEigenvaluePair (φ j) θ) 0‖ /
      ‖∏ j, torusEigenvaluePair (φ j) 0‖ =
      jacobiAngularProductAmplitude (List.ofFn x) n := by
  rw [← norm_div, iteratedDeriv_torusEigenvaluePair_product_ratio φ x (fun j => (hx j).ne') hφ,
    norm_mul, norm_pow]
  have hxs : ∀ y ∈ List.ofFn x, 0 < y := by
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact hx j
  simp only [norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (jacobiAngularProductAmplitude_nonneg hxs n)]

end SymplecticOrthogonal
