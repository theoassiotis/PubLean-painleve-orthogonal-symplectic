import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic

/-!
# Type-C Weyl denominator

The determinant calculation in Bump–Gamburd, equation (44), is a polynomial
identity after expressing each Laurent difference through the monic rescaled
Chebyshev polynomials. No distinctness or noncollision hypothesis is needed.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Polynomial Polynomial.Chebyshev Matrix Finset

variable {K : Type*} [Field K]

theorem S_monic_nat (n : ℕ) : IsMonicOfDegree (S K (n : ℤ)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [Nat.cast_one, S_one] using isMonicOfDegree_X K
  | more n h₀ h₁ =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by omega, S_add_two]
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega]
    have hp := (isMonicOfDegree_X K).mul h₁
    rw [show 1 + (n + 1) = n + 2 by omega] at hp
    exact hp.sub (by rw [h₀.natDegree_eq]; omega)

theorem S_eval_laurent (n : ℕ) (x : Kˣ) :
    ((x : K) - (↑x : K)⁻¹) * (S K (n : ℤ)).eval ((x : K) + (↑x : K)⁻¹) =
      (x : K) ^ (n + 1) - ((↑x : K)⁻¹) ^ (n + 1) := by
  have hx : (x : K) ≠ 0 := Units.ne_zero x
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp only [Nat.cast_one, S_one, eval_X]; ring
  | more n h₀ h₁ =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by omega, S_add_two]
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega]
    simp only [eval_sub, eval_mul, eval_X]
    rw [show ((x : K) - (↑x : K)⁻¹) *
        (((x : K) + (↑x : K)⁻¹) * (S K ((n + 1 : ℕ) : ℤ)).eval ((x : K) + (↑x : K)⁻¹) -
          (S K (n : ℤ)).eval ((x : K) + (↑x : K)⁻¹)) =
        ((x : K) + (↑x : K)⁻¹) * (((x : K) - (↑x : K)⁻¹) *
          (S K ((n + 1 : ℕ) : ℤ)).eval ((x : K) + (↑x : K)⁻¹)) -
          ((x : K) - (↑x : K)⁻¹) * (S K (n : ℤ)).eval ((x : K) + (↑x : K)⁻¹) by ring]
    rw [h₀, h₁]
    simp only [pow_succ]
    field_simp
    ring

/-- Ascending powers, with the variables indexing rows. -/
def ascendingDenominator {n : ℕ} (x : Fin n → Kˣ) : Matrix (Fin n) (Fin n) K :=
  .of fun i j => (x i : K) ^ (j.val + 1) - ((x i : K)⁻¹) ^ (j.val + 1)

def spectralCoordinate {n : ℕ} (x : Fin n → Kˣ) (i : Fin n) : K :=
  (x i : K) + (x i : K)⁻¹

theorem ascendingDenominator_det {n : ℕ} (x : Fin n → Kˣ) :
    (ascendingDenominator x).det =
      (∏ i, ((x i : K) - (x i : K)⁻¹)) *
        (Matrix.vandermonde (spectralCoordinate x)).det := by
  have hm : ascendingDenominator x =
      .of (fun i j => ((x i : K) - (x i : K)⁻¹) *
        (S K (j.val : ℤ)).eval (spectralCoordinate x i)) := by
    ext i j
    exact (S_eval_laurent j.val (x i)).symm
  rw [hm]
  let v (i : Fin n) := (x i : K) - (x i : K)⁻¹
  let M := Matrix.of (fun i j : Fin n => (S K (j.val : ℤ)).eval (spectralCoordinate x i))
  have hd : (Matrix.of fun i j => v i * M i j).det = (∏ i, v i) * M.det :=
    Matrix.det_mul_column v M
  change (Matrix.of fun i j => v i * M i j).det = _
  rw [hd]
  congr 1
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (spectralCoordinate x) (fun j => S K (j.val : ℤ))
    (fun j => (S_monic_nat j.val).natDegree_eq)
    (fun j => (S_monic_nat j.val).monic)).symm

/-- Reversing both ends of an ordered pair reverses their order. -/
theorem prod_Ioi_rev {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, f i.rev j.rev) = ∏ i, ∏ j ∈ Ioi i, f j i := by
  have hi (i : Fin n) : Ioi i = univ.filter (i < ·) := by ext; simp
  simp_rw [hi, prod_filter]
  calc
    (∏ i : Fin n, ∏ j : Fin n, if i < j then f i.rev j.rev else 1) =
        ∏ i, ∏ j, if j < i then f i j else 1 := by
      rw [← (Equiv.prod_comp Fin.revPerm (fun i => ∏ j, if j < i then f i j else 1))]
      apply prod_congr rfl
      intro i _
      simp only [Fin.revPerm_apply]
      rw [← (Equiv.prod_comp Fin.revPerm (fun j => if j < i.rev then f i.rev j else 1))]
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
    _ = ∏ i, ∏ j, if i < j then f j i else 1 := prod_comm

/-- Bump–Gamburd's denominator: zero-based degree index `i` means exponent `n-i`. -/
def weylDenominator {n : ℕ} (x : Fin n → Kˣ) : Matrix (Fin n) (Fin n) K :=
  .of fun i j => (x j : K) ^ (n - i.val) - ((x j : K)⁻¹) ^ (n - i.val)

theorem weylDenominator_det_spectral {n : ℕ} (x : Fin n → Kˣ) :
    (weylDenominator x).det =
      (∏ i, ((x i : K) - (x i : K)⁻¹)) *
        ∏ i, ∏ j ∈ Ioi i, (spectralCoordinate x i - spectralCoordinate x j) := by
  let y : Fin n → Kˣ := fun i => x i.rev
  have hm : weylDenominator x = (ascendingDenominator y).transpose.submatrix
      Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [weylDenominator, ascendingDenominator, y, submatrix_apply,
      transpose_apply, of_apply, Fin.revPerm_apply, Fin.rev_rev]
    congr 2 <;> simp only [Fin.val_rev] <;> omega
  rw [hm, det_submatrix_equiv_self, det_transpose, ascendingDenominator_det]
  have hp : (∏ i, ((y i : K) - (y i : K)⁻¹)) =
      ∏ i, ((x i : K) - (x i : K)⁻¹) :=
    Equiv.prod_comp Fin.revPerm (fun i => ((x i : K) - (x i : K)⁻¹))
  rw [hp, det_vandermonde]
  congr 1
  exact prod_Ioi_rev (fun i j => spectralCoordinate x j - spectralCoordinate x i)

theorem prod_Ioi_swap {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) :
    (∏ i, ∏ j ∈ Ioi i, f i j) = ∏ j, ∏ i ∈ Iio j, f i j := by
  have ho (i : Fin n) : Ioi i = univ.filter (i < ·) := by ext; simp
  have hi (j : Fin n) : Iio j = univ.filter (· < j) := by ext; simp
  simp_rw [ho, hi, prod_filter]
  exact prod_comm

/-- Each variable occurs once on the diagonal and in `n-1` unordered pairs. -/
theorem prod_diagonal_mul_pairs {M : Type*} [CommMonoid M] {n : ℕ}
    (a : Fin n → M) :
    (∏ i, a i) * (∏ i, ∏ j ∈ Ioi i, a i * a j) = (∏ i, a i) ^ n := by
  simp_rw [prod_mul_distrib]
  rw [prod_Ioi_swap (fun _ j => a j)]
  simp_rw [prod_const, Fin.card_Ioi, Fin.card_Iio]
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← pow_add, ← pow_succ']
  congr 1
  have := i.isLt
  omega

theorem spectralCoordinate_sub {n : ℕ} (x : Fin n → Kˣ) (i j : Fin n) :
    spectralCoordinate x i - spectralCoordinate x j =
      ((x i : K) - (x j : K)) * ((x i : K) * (x j : K) - 1) /
        ((x i : K) * (x j : K)) := by
  unfold spectralCoordinate
  field_simp [Units.ne_zero (x i), Units.ne_zero (x j)]
  ring

theorem laurentDifference_eq_div (x : Kˣ) :
    (x : K) - (x : K)⁻¹ = ((x : K) ^ 2 - 1) / (x : K) := by
  field_simp

/-- Bump–Gamburd (44), valid at coincident and reciprocal variables as well. -/
theorem weylDenominator_det {n : ℕ} (x : Fin n → Kˣ) :
    (weylDenominator x).det =
      ((∏ i, ((x i : K) ^ 2 - 1)) *
        ∏ i, ∏ j ∈ Ioi i, ((x i : K) - (x j : K)) * ((x i : K) * (x j : K) - 1)) /
        (∏ i, (x i : K)) ^ n := by
  rw [weylDenominator_det_spectral]
  simp_rw [laurentDifference_eq_div, spectralCoordinate_sub, prod_div_distrib]
  rw [div_mul_div_comm, prod_diagonal_mul_pairs]

/-- Split the pairs in a concatenation into the two blocks and the cross pairs. -/
theorem prod_Ioi_add {M : Type*} [CommMonoid M] {k n : ℕ}
    (f : Fin (k + n) → Fin (k + n) → M) :
    (∏ i, ∏ j ∈ Ioi i, f i j) =
      (∏ i : Fin k, ∏ j ∈ Ioi i, f (i.castAdd n) (j.castAdd n)) *
      (∏ i : Fin n, ∏ j ∈ Ioi i, f (i.natAdd k) (j.natAdd k)) *
      ∏ i : Fin k, ∏ j : Fin n, f (i.castAdd n) (j.natAdd k) := by
  have ho {m : ℕ} (i : Fin m) : Ioi i = univ.filter (i < ·) := by ext; simp
  have hl (i : Fin k) (j : Fin n) : i.castAdd n < j.natAdd k := by
    simp only [Fin.lt_def, Fin.coe_castAdd, Fin.coe_natAdd]
    omega
  simp_rw [ho, prod_filter]
  rw [Fin.prod_univ_add]
  simp_rw [Fin.prod_univ_add]
  simp only [hl, not_lt_of_gt (hl _ _), if_true, if_false, prod_const_one, one_mul,
    Fin.lt_def, Fin.coe_castAdd, Fin.coe_natAdd, Nat.add_lt_add_iff_left]
  rw [prod_mul_distrib]
  ac_rfl

/-- The division-free determinant identity underlying Bump–Gamburd (47)–(48). -/
theorem weylDenominator_append {k n : ℕ} (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    (weylDenominator (Fin.append x t)).det =
      (weylDenominator x).det * (weylDenominator t).det *
        ∏ i, ∏ j, (spectralCoordinate x i - spectralCoordinate t j) := by
  simp_rw [weylDenominator_det_spectral]
  rw [Fin.prod_univ_add, prod_Ioi_add]
  simp only [spectralCoordinate, Fin.append_left, Fin.append_right]
  ac_rfl

/-- The fully factored combined determinant in Bump–Gamburd (48). -/
theorem weylDenominator_append_det {k n : ℕ} (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    (weylDenominator (Fin.append x t)).det =
      ((∏ i, ((x i : K) ^ 2 - 1)) *
        (∏ i, ∏ j ∈ Ioi i, ((x i : K) - (x j : K)) * ((x i : K) * (x j : K) - 1)) *
        (∏ i, ((t i : K) ^ 2 - 1)) *
        (∏ i, ∏ j ∈ Ioi i, ((t i : K) - (t j : K)) * ((t i : K) * (t j : K) - 1)) *
        (∏ i, ∏ j, ((x i : K) - (t j : K)) * ((x i : K) * (t j : K) - 1))) /
        ((∏ i, (x i : K)) ^ (k + n) * (∏ i, (t i : K)) ^ (k + n)) := by
  rw [weylDenominator_det, Fin.prod_univ_add, prod_Ioi_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_pow]
  ring

/-- Exactly which torus points allow division by the Weyl denominator. -/
theorem weylDenominator_det_ne_zero_iff {n : ℕ} (x : Fin n → Kˣ) :
    (weylDenominator x).det ≠ 0 ↔
      (∀ i, (x i : K) ^ 2 ≠ 1) ∧
        ∀ i j, i < j → (x i : K) ≠ (x j : K) ∧ (x i : K) * (x j : K) ≠ 1 := by
  have hp : (∏ i, (x i : K)) ^ n ≠ 0 :=
    pow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _ => Units.ne_zero (x i)))
  rw [weylDenominator_det, div_ne_zero_iff]
  rw [and_iff_left hp]
  simp only [mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, true_implies, sub_ne_zero, mem_Ioi]

/-- The quotient calculation in Lemma 4, only where its denominators are nonzero. -/
theorem weylDenominator_append_div {k n : ℕ} (x : Fin k → Kˣ) (t : Fin n → Kˣ)
    (hx : (weylDenominator x).det ≠ 0) (ht : (weylDenominator t).det ≠ 0) :
    (weylDenominator (Fin.append x t)).det /
        ((weylDenominator x).det * (weylDenominator t).det) =
      ∏ i, ∏ j, (spectralCoordinate x i - spectralCoordinate t j) := by
  rw [weylDenominator_append, mul_div_cancel_left₀ _ (mul_ne_zero hx ht)]

end BaileyKeating.TypeC
