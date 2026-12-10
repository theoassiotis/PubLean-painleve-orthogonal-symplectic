module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite energy algebra for arXiv:2610.13484v1, §4, equations (25)–(29).
The rank is N+1. Coordinates 0,...,N represent physical modes 1,...,N+1.
Only those coordinates of u : ℕ → ℂ are used. -/

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT.FiniteEnergy

open scoped BigOperators
open Complex

noncomputable def normSq (N : ℕ) (u : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), Complex.normSq (u k)

noncomputable def weightedDifferences (N : ℕ) (u : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ((k : ℝ) + 2) *
    Complex.normSq (u k - u (k + 1))

noncomputable def dirichlet (N : ℕ) (u : ℕ → ℂ) : ℝ :=
  weightedDifferences N u + 2 * ((N : ℝ) + 1) * Complex.normSq (u N)

noncomputable def adjacent (N : ℕ) (u : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Finset.range N, (star (u k) * u (k + 1)).re

noncomputable def differences (N : ℕ) (u : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Finset.range N, Complex.normSq (u k - u (k + 1))

/-- Diagonal with the final entry modified as in equation (27). -/
noncomputable def diagonal (a : ℂ) (N k : ℕ) : ℂ :=
  -2 * ((k : ℂ) + 1) ^ 2 * a⁻¹ +
    if k = N then ((N : ℂ) + 1) ^ 2 * a⁻¹ - ((N : ℂ) + 1) else 0

noncomputable def upper (a : ℂ) (k : ℕ) : ℂ :=
  ((k : ℂ) + 1) * ((k : ℂ) + 2) * a⁻¹ + ((k : ℂ) + 1)

noncomputable def lower (a : ℂ) (k : ℕ) : ℂ :=
  ((k : ℂ) + 1) * ((k : ℂ) + 2) * a⁻¹ - ((k : ℂ) + 2)

/-- The finite hierarchy matrix, assembled from its diagonal and adjacent edges. -/
noncomputable def hierarchy (a : ℂ) (N : ℕ) (u : ℕ → ℂ) (k : ℕ) : ℂ :=
  diagonal a N k * u k +
    ∑ j ∈ Finset.range N, (if k = j then upper a j * u (j + 1) else 0) +
    ∑ j ∈ Finset.range N, (if k = j + 1 then lower a j * u j else 0)

/-- The actual real part of the finite ℓ² inner product. -/
noncomputable def energy (a : ℂ) (N : ℕ) (u : ℕ → ℂ) : ℝ :=
  (∑ k ∈ Finset.range (N + 1), star (u k) * hierarchy a N u k).re

@[simp] theorem diagonal_last (a : ℂ) (N : ℕ) :
    diagonal a N N = -((N : ℂ) + 1) ^ 2 / a - ((N : ℂ) + 1) := by
  simp [diagonal, div_eq_mul_inv]
  ring

theorem diagonal_interior (a : ℂ) (N k : ℕ) (hk : k ≠ N) :
    diagonal a N k = -2 * ((k : ℂ) + 1) ^ 2 / a := by
  simp [diagonal, hk, div_eq_mul_inv]

theorem upper_source {a : ℂ} (ha : a ≠ 0) (k : ℕ) :
    upper a k = ((k : ℂ) + 1) * ((k : ℂ) + a + 2) / a := by
  unfold upper
  field_simp
  ring

theorem lower_source {a : ℂ} (ha : a ≠ 0) (k : ℕ) :
    lower a k = ((k : ℂ) + 2) * ((k : ℂ) - a + 1) / a := by
  unfold lower
  field_simp
  ring

/-- Matrix energy decomposes into diagonal entries and adjacent edge pairs. -/
theorem energy_decomposition (a : ℂ) (N : ℕ) (u : ℕ → ℂ) :
    energy a N u =
      (∑ k ∈ Finset.range (N + 1), star (u k) * diagonal a N k * u k).re +
      (∑ k ∈ Finset.range N,
        (star (u k) * upper a k * u (k + 1) +
        star (u (k + 1)) * lower a k * u k)).re := by
  unfold energy hierarchy
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (N + 1)) (t := Finset.range N),
    Finset.sum_comm (s := Finset.range (N + 1)) (t := Finset.range N)]
  have hleft (j : ℕ) (hj : j ∈ Finset.range N) :
      (∑ k ∈ Finset.range (N + 1), star (u k) *
        (if k = j then upper a j * u (j + 1) else 0)) =
        star (u j) * upper a j * u (j + 1) := by
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range] at hj
    simp [show j < N + 1 by omega, mul_assoc]
  have hright (j : ℕ) (hj : j ∈ Finset.range N) :
      (∑ k ∈ Finset.range (N + 1), star (u k) *
        (if k = j + 1 then lower a j * u j else 0)) =
        star (u (j + 1)) * lower a j * u j := by
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range] at hj
    simp [show j + 1 < N + 1 by omega, mul_assoc]
  rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright]
  simp only [Complex.add_re, mul_assoc]
  ring

private theorem edge_real_part (a z w : ℂ) (k : ℕ) :
    (star z * upper a k * w + star w * lower a k * z).re =
      (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * a⁻¹.re - 1) *
        (star z * w).re := by
  simp [upper, lower, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.sub_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem diagonal_real_part (a z : ℂ) (N k : ℕ) :
    (star z * diagonal a N k * z).re =
      (-2 * ((k : ℝ) + 1) ^ 2 * a⁻¹.re +
        if k = N then ((N : ℝ) + 1) ^ 2 * a⁻¹.re - ((N : ℝ) + 1) else 0) *
          Complex.normSq z := by
  by_cases hk : k = N <;>
    simp [diagonal, hk, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply, pow_two] <;> ring

private theorem normSq_sub' (z w : ℂ) :
    Complex.normSq (z - w) = Complex.normSq z + Complex.normSq w -
      2 * (star z * w).re := by
  simp [Complex.normSq_apply, Complex.mul_re]
  ring

/-- Weighted summation by parts, with the exact right boundary contribution. -/
theorem weightedDifferences_expansion (N : ℕ) (u : ℕ → ℂ) :
    weightedDifferences N u =
      2 * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 2 * Complex.normSq (u k)) -
      ((N : ℝ) + 1) * ((N : ℝ) + 2) * Complex.normSq (u N) -
      2 * (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ((k : ℝ) + 2) *
        (star (u k) * u (k + 1)).re) := by
  induction N with
  | zero => simp [weightedDifferences]
  | succ N ih =>
    simp only [weightedDifferences, Finset.sum_range_succ] at ih ⊢
    simp only [Nat.cast_add, Nat.cast_one, normSq_sub'] at ih ⊢
    linear_combination ih

/-- Exact quadratic form: the Hermitian part depends only on σ=Re(1/a). -/
theorem energy_identity (a : ℂ) (N : ℕ) (u : ℕ → ℂ) :
    energy a N u =
      -a⁻¹.re * dirichlet N u - (1 - a⁻¹.re) * ((N : ℝ) + 1) *
        Complex.normSq (u N) - adjacent N u := by
  rw [energy_decomposition]
  simp only [Complex.re_sum, diagonal_real_part, edge_real_part]
  simp only [add_mul, Finset.sum_add_distrib, sub_mul,
    Finset.sum_sub_distrib]
  have hd : (∑ k ∈ Finset.range (N + 1),
      (if k = N then ((N : ℝ) + 1) ^ 2 * a⁻¹.re - ((N : ℝ) + 1) else 0) *
        Complex.normSq (u k)) =
      (((N : ℝ) + 1) ^ 2 * a⁻¹.re - ((N : ℝ) + 1)) * Complex.normSq (u N) := by
    simp_rw [ite_mul, zero_mul]
    simp
  rw [hd]
  have hmain : (∑ k ∈ Finset.range (N + 1),
      -2 * ((k : ℝ) + 1) ^ 2 * a⁻¹.re * Complex.normSq (u k)) =
      -2 * a⁻¹.re * ∑ k ∈ Finset.range (N + 1),
        ((k : ℝ) + 1) ^ 2 * Complex.normSq (u k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  have hedge : (∑ k ∈ Finset.range N,
      2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * a⁻¹.re * (star (u k) * u (k + 1)).re) =
      2 * a⁻¹.re * ∑ k ∈ Finset.range N,
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * (star (u k) * u (k + 1)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  rw [hmain, hedge]
  dsimp [dirichlet, adjacent]
  rw [weightedDifferences_expansion]
  simp only [one_mul, starRingEnd_apply]
  ring

theorem dirichlet_nonneg (N : ℕ) (u : ℕ → ℂ) : 0 ≤ dirichlet N u := by
  unfold dirichlet weightedDifferences
  apply add_nonneg
  · exact Finset.sum_nonneg (fun k _ => mul_nonneg (by positivity) (Complex.normSq_nonneg _))
  · exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

/-- Discrete summation by parts of the squared ℓ² norm. -/
theorem normSq_telescope (N : ℕ) (u : ℕ → ℂ) :
    normSq N u =
      (∑ k ∈ Finset.range N, ((k : ℝ) + 1) *
        (Complex.normSq (u k) - Complex.normSq (u (k + 1)))) +
      ((N : ℝ) + 1) * Complex.normSq (u N) := by
  induction N with
  | zero => simp [normSq]
  | succ N ih =>
    simp only [normSq, Finset.sum_range_succ] at ih ⊢
    push_cast
    linear_combination ih

private theorem normSq_difference_young (z w : ℂ) {n : ℝ} (hn : 0 ≤ n) :
    n * (Complex.normSq z - Complex.normSq w) ≤
      Complex.normSq z / 2 + 2 * n * (n + 1) * Complex.normSq (z - w) := by
  have hd : 0 ≤ n * Complex.normSq (z - w) := mul_nonneg hn (Complex.normSq_nonneg _)
  have hr := sq_nonneg (z.re - 2 * n * (z.re - w.re))
  have hi := sq_nonneg (z.im - 2 * n * (z.im - w.im))
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hd ⊢
  nlinarith

/-- The elementary discrete Hardy estimate used in equation (29). -/
theorem normSq_le_four_dirichlet (N : ℕ) (u : ℕ → ℂ) :
    normSq N u ≤ 4 * dirichlet N u := by
  have hs := Finset.sum_le_sum (s := Finset.range N) (fun k _ =>
    normSq_difference_young (u k) (u (k + 1))
      (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))
  have hsum : (∑ k ∈ Finset.range N,
      (Complex.normSq (u k) / 2 +
        2 * ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1) * Complex.normSq (u k - u (k + 1)))) =
      (∑ k ∈ Finset.range N, Complex.normSq (u k)) / 2 + 2 * weightedDifferences N u := by
    unfold weightedDifferences
    simp only [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intros; ring
  rw [hsum] at hs
  have ht := normSq_telescope N u
  have hn : normSq N u = (∑ k ∈ Finset.range N, Complex.normSq (u k)) +
      Complex.normSq (u N) := by simp [normSq, Finset.sum_range_succ]
  have hlast : 0 ≤ ((N : ℝ) + 1) * Complex.normSq (u N) := mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  unfold dirichlet
  nlinarith [Complex.normSq_nonneg (u N)]

/-- The unweighted differences and last coordinate cost at most half D. -/
theorem differences_last_le_half_dirichlet (N : ℕ) (u : ℕ → ℂ) :
    Complex.normSq (u N) + differences N u ≤ dirichlet N u / 2 := by
  have hs : 2 * differences N u ≤ weightedDifferences N u := by
    unfold differences weightedDifferences
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hn : 2 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
      have h := Nat.cast_nonneg (α := ℝ) k
      nlinarith
    exact mul_le_mul_of_nonneg_right hn (Complex.normSq_nonneg _)
  unfold dirichlet
  have hn : 0 ≤ (N : ℝ) * Complex.normSq (u N) := mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  nlinarith

private noncomputable def edgeWeight (N k : ℕ) : ℝ :=
  if k < N then ((k : ℝ) + 1) * ((k : ℝ) + 2) else 2 * ((N : ℝ) + 1)

private noncomputable def increment (N : ℕ) (u : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k < N then u k - u (k + 1) else u N

private theorem edgeWeight_pos (N k : ℕ) : 0 < edgeWeight N k := by
  unfold edgeWeight
  split_ifs <;> positivity

private theorem increment_sum (N : ℕ) (u : ℕ → ℂ) :
    (∑ k ∈ Finset.range (N + 1), increment N u k) = u 0 := by
  rw [Finset.sum_range_succ]
  have ht : (∑ k ∈ Finset.range N, increment N u k) =
      ∑ k ∈ Finset.range N, (u k - u (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [increment, Finset.mem_range.mp hk]
  rw [ht]
  simp only [increment, lt_self_iff_false, ite_false]
  have htel := Finset.sum_range_sub' (fun k => u k) N
  linear_combination htel

private theorem inverseWeight_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

private theorem edgeWeight_inverse_sum_le_one (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), 1 / edgeWeight N k) ≤ 1 := by
  rw [Finset.sum_range_succ]
  have ht : (∑ k ∈ Finset.range N, 1 / edgeWeight N k) =
      ∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [edgeWeight, Finset.mem_range.mp hk]
  rw [ht, inverseWeight_sum]
  simp only [edgeWeight, lt_self_iff_false, ite_false]
  have hp : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
  have he : 1 / (2 * ((N : ℝ) + 1)) = (1 / ((N : ℝ) + 1)) / 2 := by
    field_simp
  rw [he]
  linarith

private theorem edgeWeight_increment_sum (N : ℕ) (u : ℕ → ℂ) :
    (∑ k ∈ Finset.range (N + 1), edgeWeight N k * Complex.normSq (increment N u k)) =
      dirichlet N u := by
  rw [Finset.sum_range_succ]
  unfold dirichlet weightedDifferences
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    simp [edgeWeight, increment, Finset.mem_range.mp hk]
  · simp [edgeWeight, increment]

/-- The endpoint control follows from weighted telescoping and Cauchy–Schwarz. -/
theorem first_le_dirichlet (N : ℕ) (u : ℕ → ℂ) :
    Complex.normSq (u 0) ≤ dirichlet N u := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range (N + 1))
    (r := fun k => ‖increment N u k‖)
    (f := fun k => edgeWeight N k * Complex.normSq (increment N u k))
    (g := fun k => 1 / edgeWeight N k)
    (fun k _ => mul_nonneg (edgeWeight_pos N k).le (Complex.normSq_nonneg _))
    (fun k _ => div_nonneg zero_le_one (edgeWeight_pos N k).le)
    (fun k _ => by
      rw [Complex.normSq_eq_norm_sq]
      field_simp [(edgeWeight_pos N k).ne']
      exact le_rfl)
  rw [edgeWeight_increment_sum] at hcs
  have hs : ‖u 0‖ ≤ ∑ k ∈ Finset.range (N + 1), ‖increment N u k‖ := by
    rw [← increment_sum N u]
    exact norm_sum_le _ _
  have hs0 : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖increment N u k‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left (edgeWeight_inverse_sum_le_one N)
    (dirichlet_nonneg N u)
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (u 0)]

/-- Expansion of the adjacent products, including both endpoint squares. -/
theorem adjacent_expansion (N : ℕ) (u : ℕ → ℂ) :
    2 * adjacent N u = 2 * normSq N u - Complex.normSq (u 0) -
      Complex.normSq (u N) - differences N u := by
  induction N with
  | zero => simp [adjacent, normSq, differences]; ring
  | succ N ih =>
    simp only [adjacent, normSq, differences, Finset.sum_range_succ] at ih ⊢
    rw [normSq_sub']
    linear_combination ih

private theorem neighboring_squares (N : ℕ) (u : ℕ → ℂ) :
    (∑ k ∈ Finset.range N, (Complex.normSq (u k) + Complex.normSq (u (k + 1)))) =
      2 * normSq N u - Complex.normSq (u 0) - Complex.normSq (u N) := by
  induction N with
  | zero => simp [normSq]; ring
  | succ N ih =>
    simp only [Finset.sum_range_succ, normSq] at ih ⊢
    linear_combination ih

/-- The σ=0 endpoint of the Hermitian energy estimate. -/
theorem zero_endpoint_bound (N : ℕ) (u : ℕ → ℂ) :
    -adjacent N u - ((N : ℝ) + 1) * Complex.normSq (u N) ≤ normSq N u := by
  have hp (z w : ℂ) : -(star z * w).re ≤
      (Complex.normSq z + Complex.normSq w) / 2 := by
    have h := Complex.normSq_nonneg (z + w)
    simp [Complex.normSq_apply, Complex.mul_re] at h ⊢
    nlinarith
  have hs := Finset.sum_le_sum (s := Finset.range N) (fun k _ => hp (u k) (u (k + 1)))
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div] at hs
  rw [neighboring_squares] at hs
  change -adjacent N u ≤ _ at hs
  have hb : 0 ≤ ((N : ℝ) + 1) * Complex.normSq (u N) :=
    mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  nlinarith [Complex.normSq_nonneg (u 0), Complex.normSq_nonneg (u N)]

/-- The σ=1 endpoint retains a strict negative gap. -/
theorem one_endpoint_bound (N : ℕ) (u : ℕ → ℂ) :
    -dirichlet N u - adjacent N u ≤ -(17 / 16 : ℝ) * normSq N u := by
  have he := adjacent_expansion N u
  have hfirst := first_le_dirichlet N u
  have hdiff := differences_last_le_half_dirichlet N u
  have hhardy := normSq_le_four_dirichlet N u
  linarith

/-- Equation (29), valid uniformly in finite rank. -/
theorem energy_le_kappa (a : ℂ) (N : ℕ) (u : ℕ → ℂ)
    (hσ0 : 0 ≤ a⁻¹.re) (hσ1 : a⁻¹.re ≤ 1) :
    energy a N u ≤ (1 - 33 * a⁻¹.re / 16) * normSq N u := by
  have h0 := mul_le_mul_of_nonneg_left (zero_endpoint_bound N u) (sub_nonneg.mpr hσ1)
  have h1 := mul_le_mul_of_nonneg_left (one_endpoint_bound N u) hσ0
  rw [energy_identity]
  nlinarith

/-- Row access at physical mode one, with the omitted zeroth mode explicit. -/
theorem hierarchy_zero (a : ℂ) (N : ℕ) (u : ℕ → ℂ) :
    hierarchy a N u 0 = diagonal a N 0 * u 0 +
      (if 0 < N then upper a 0 * u 1 else 0) := by
  simp [hierarchy, eq_comm]

/-- Every remaining row has the source lower neighbor and the truncated upper neighbor. -/
theorem hierarchy_succ (a : ℂ) (N k : ℕ) (u : ℕ → ℂ) (hk : k + 1 ≤ N) :
    hierarchy a N u (k + 1) = diagonal a N (k + 1) * u (k + 1) +
      (if k + 1 < N then upper a (k + 1) * u (k + 2) else 0) + lower a k * u k := by
  have hkN : k < N := by omega
  simp [hierarchy, eq_comm, hkN, Nat.add_right_cancel_iff]

/-- This is exactly the squared finite ℓ² norm in the source convention. -/
theorem normSq_eq_sum_norm_sq (N : ℕ) (u : ℕ → ℂ) :
    normSq N u = ∑ k ∈ Finset.range (N + 1), ‖u k‖ ^ 2 := by
  simp only [normSq, Complex.normSq_eq_norm_sq]

/-- The energy gap required by both singular-endpoint and infinite-tail integrals. -/
theorem kappa_gaps {σ : ℝ} (hσ : 0 < σ) :
    1 - 33 * σ / 16 < 1 ∧ (1 - 33 * σ / 16) + 2 * σ < 1 := by
  constructor <;> linarith

end SineBetaBKT.FiniteEnergy
