module

public import CauchyMoments.PseudoJacobiSource
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Coefficients of the monic pseudo-Jacobi polynomials in the coordinate
(y=x+i). Parity transports the checked terminating source formula, which
uses the coordinate (x-i), to the shift used in the covariance calculation. -/

@[expose] public section
noncomputable section

open Polynomial CauchyMoments Filter
open scoped BigOperators Topology

namespace ExchangeableArrays

/-- The monic real pseudo-Jacobi polynomial written in the variable `y=x+i`. -/
def pseudoJacobiShiftedPolynomial (A : ℝ) (d : ℕ) (h : (d : ℝ) < A) : ℂ[X] :=
  ((pseudoJacobiPolynomial A d h).map Complex.ofRealHom).comp (X - C Complex.I)

/-- The coefficient at distance `j` from the leading term.
The coefficient formulas below are used for `j ≤ d`. -/
def pseudoJacobiShiftedCoeff (A : ℝ) (d : ℕ) (h : (d : ℝ) < A) (j : ℕ) : ℂ :=
  (pseudoJacobiShiftedPolynomial A d h).coeff (d-j)

private theorem pseudoJacobiShiftedPolynomial_eq_sum_source
    (A : ℝ) (d : ℕ) (h : (d : ℝ) < A) :
    pseudoJacobiShiftedPolynomial A d h =
      ∑ j ∈ Finset.range (d+1), C ((-1 : ℂ)^j * pseudoJacobiSourceCoefficient A d j h) * X^(d-j) := by
  let P := (pseudoJacobiPolynomial A d h).map Complex.ofRealHom
  let T : ℂ[X] := -X + C Complex.I
  have hpar : P.comp (-X) = C ((-1 : ℂ)^d) * P := by
    have he := congrArg (Polynomial.map Complex.ofRealHom) (pseudoJacobiPolynomial_parity A d h)
    simpa [P, Polynomial.map_comp] using he
  have ht : (-X : ℂ[X]).comp T = X - C Complex.I := by
    simp [T, sub_eq_add_neg, add_comm]
  have ht' : ((X : ℂ[X]) - C Complex.I).comp T = -X := by simp [T]
  calc
    pseudoJacobiShiftedPolynomial A d h = (P.comp (-X)).comp T := by
      rw [comp_assoc, ht]
      rfl
    _ = C ((-1 : ℂ)^d) * P.comp T := by rw [hpar, mul_comp, C_comp]
    _ = _ := by
      dsimp only [P]
      rw [← pseudoJacobiSourcePolynomial_eq_map A d h, pseudoJacobiSourcePolynomial,
        sum_comp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have he : (-1 : ℂ)^d * (-1 : ℂ)^(d-j) = (-1 : ℂ)^j := by
        conv_lhs => arg 1; rw [show d = j + (d-j) by omega, pow_add]
        rw [mul_assoc, ← mul_pow]
        norm_num
      have hneg : (-(X : ℂ[X]))^(d-j) = C ((-1 : ℂ)^(d-j)) * X^(d-j) := by
        rw [neg_pow, ← C_1, ← C_neg, ← C_pow]
      rw [mul_comp, C_comp, pow_comp, ht', hneg]
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      linear_combination pseudoJacobiSourceCoefficient A d j h * he

private theorem pseudoJacobiShiftedCoeff_eq_source
    (A : ℝ) (d : ℕ) (h : (d : ℝ) < A) (j : ℕ) (hj : j ≤ d) :
    pseudoJacobiShiftedCoeff A d h j =
      (-1 : ℂ)^j * pseudoJacobiSourceCoefficient A d j h := by
  rw [pseudoJacobiShiftedCoeff, pseudoJacobiShiftedPolynomial_eq_sum_source, finsetSum_coeff,
    Finset.sum_eq_single j]
  · simp only [coeff_C_mul, coeff_X_pow_self, mul_one]
  · intro r hr hne
    have hrd : r ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (show d-j ≠ d-r by omega), mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

/-- The descending expansion in the shifted variable, with the sign coming
from the shift to `x=-i`. -/
theorem pseudoJacobiShiftedPolynomial_eq_sum
    (A : ℝ) (d : ℕ) (h : (d : ℝ) < A) :
    pseudoJacobiShiftedPolynomial A d h =
      ∑ j ∈ Finset.range (d+1), C (pseudoJacobiShiftedCoeff A d h j) * X^(d-j) := by
  rw [pseudoJacobiShiftedPolynomial_eq_sum_source]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pseudoJacobiShiftedCoeff_eq_source A d h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

@[simp] theorem pseudoJacobiShiftedCoeff_zero (A : ℝ) (d : ℕ) (h : (d : ℝ) < A) :
    pseudoJacobiShiftedCoeff A d h 0 = 1 := by
  rw [pseudoJacobiShiftedCoeff_eq_source A d h 0 (Nat.zero_le d)]
  simp [pseudoJacobiSourceCoefficient_zero]

/-- Adjacent high coefficients in the shifted variable, with the denominator cleared. -/
theorem pseudoJacobiShiftedCoeff_mul_succ
    (A : ℝ) (d : ℕ) (h : (d : ℝ) < A) (j : ℕ) (hj : j < d) :
    ((j : ℂ)+1) * (2*((A : ℂ)-(d : ℂ))+(j : ℂ)) * pseudoJacobiShiftedCoeff A d h (j+1) =
      (-2*Complex.I) * ((d : ℂ)-(j : ℂ)) * ((A : ℂ)-(d : ℂ)+(j : ℂ)) *
        pseudoJacobiShiftedCoeff A d h j := by
  rw [pseudoJacobiShiftedCoeff_eq_source A d h j hj.le,
    pseudoJacobiShiftedCoeff_eq_source A d h (j+1) hj, pow_succ]
  have he := pseudoJacobiSourceCoefficient_step A d j h
  linear_combination -(-1 : ℂ)^j * he

/-- The adjacent-coefficient ratio at distances `j+1` and `j` from the top. -/
theorem pseudoJacobiShiftedCoeff_succ
    (A : ℝ) (d : ℕ) (h : (d : ℝ) < A) (j : ℕ) (hj : j < d) :
    pseudoJacobiShiftedCoeff A d h (j+1) =
      (-2*Complex.I) * ((d : ℂ)-(j : ℂ)) * ((A : ℂ)-(d : ℂ)+(j : ℂ)) /
        (((j : ℂ)+1) * (2*((A : ℂ)-(d : ℂ))+(j : ℂ))) * pseudoJacobiShiftedCoeff A d h j := by
  have hpos : 0 < ((j : ℝ)+1) * (2*(A-(d : ℝ))+(j : ℝ)) := by
    have hd := sub_pos.mpr h
    positivity
  have hne : ((j : ℂ)+1) * (2*((A : ℂ)-(d : ℂ))+(j : ℂ)) ≠ 0 := by
    exact_mod_cast hpos.ne'
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hne).mpr (by
    rw [mul_comm]
    exact pseudoJacobiShiftedCoeff_mul_succ A d h j hj)

theorem pseudoJacobiShiftedCoeff_closed
    (A : ℝ) (d : ℕ) (h : (d : ℝ) < A) (j : ℕ) (hj : j ≤ d) :
    pseudoJacobiShiftedCoeff A d h j =
      (-2*Complex.I)^j * (d.descFactorial j : ℂ) *
        (ascPochhammer ℂ j).eval ((A : ℂ)-(d : ℂ)) /
        ((j.factorial : ℂ) * (ascPochhammer ℂ j).eval (2*((A : ℂ)-(d : ℂ)))) := by
  rw [pseudoJacobiShiftedCoeff_eq_source A d h j hj, pseudoJacobiSourceCoefficient,
    ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hz : (-1 : ℂ)^j * (-1 : ℂ)^j = 1 := by rw [← mul_pow]; simp
  rw [show 2*(A : ℂ)-2*(d : ℂ) = 2*((A : ℂ)-(d : ℂ)) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  linear_combination
    (d.descFactorial j : ℂ) * (ascPochhammer ℂ j).eval ((A : ℂ)-(d : ℂ)) *
      ((j.factorial : ℂ)⁻¹ * ((ascPochhammer ℂ j).eval (2*((A : ℂ)-(d : ℂ))))⁻¹) *
      (-2*Complex.I)^j * hz

private theorem tendsto_descFactorial_sub_div_pow (k j : ℕ) :
    Tendsto (fun N : ℕ => ((N-k).descFactorial j : ℂ) / (N : ℂ)^j) atTop (𝓝 1) := by
  induction j with
  | zero =>
    simpa only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
  | succ j ih =>
    have hf : Tendsto (fun N : ℕ => (((N-k)-j : ℕ) : ℂ) / (N : ℂ)) atTop (𝓝 1) := by
      have h := tendsto_add_mul_div_add_mul_atTop_nhds (-(k : ℂ)-(j : ℂ)) 0 1
        (d := (1 : ℂ)) one_ne_zero
      simp only [one_mul, zero_add, div_one] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (k+j)] with N hN
      rw [Nat.cast_sub (by omega : j ≤ N-k), Nat.cast_sub (by omega : k ≤ N)]
      congr 1
      ring
    have hm := ih.mul hf
    rw [one_mul] at hm
    refine hm.congr' ?_
    exact Eventually.of_forall fun N => by
      simp only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, div_eq_mul_inv, mul_inv_rev]
      ring

/-- The normalized coefficient for fixed distance from rank and fixed shifted order. -/
def normalizedPseudoJacobiShiftedCoeff (s : ℝ) (hs : 0 < s) (k j N : ℕ) : ℂ :=
  pseudoJacobiShiftedCoeff ((N : ℝ)+s) (N-k)
    (lt_of_le_of_lt (by exact_mod_cast Nat.sub_le N k : ((N-k : ℕ) : ℝ) ≤ (N : ℝ))
      (by linarith : (N : ℝ) < (N : ℝ)+s)) j / (N : ℂ)^j

theorem tendsto_normalizedPseudoJacobiShiftedCoeff (s : ℝ) (hs : 0 < s) (k j : ℕ) :
    Tendsto (normalizedPseudoJacobiShiftedCoeff s hs k j) atTop
      (𝓝 ((-2*Complex.I)^j * (ascPochhammer ℂ j).eval ((s : ℂ)+(k : ℂ)) /
        ((j.factorial : ℂ) * (ascPochhammer ℂ j).eval (2*((s : ℂ)+(k : ℂ)))))) := by
  let K := (-2*Complex.I)^j * (ascPochhammer ℂ j).eval ((s : ℂ)+(k : ℂ)) /
    ((j.factorial : ℂ) * (ascPochhammer ℂ j).eval (2*((s : ℂ)+(k : ℂ))))
  have ht := (tendsto_descFactorial_sub_div_pow k j).const_mul K
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (k+j)] with N hN
  have hA : (((N : ℝ)+s : ℝ) : ℂ) - ((N-k : ℕ) : ℂ) = (s : ℂ)+(k : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_natCast, Nat.cast_sub (by omega : k ≤ N)]
    ring
  rw [normalizedPseudoJacobiShiftedCoeff, pseudoJacobiShiftedCoeff_closed _ _ _ _ (by omega), hA]
  dsimp only [K]
  simp only [div_eq_mul_inv]
  ring

end ExchangeableArrays
