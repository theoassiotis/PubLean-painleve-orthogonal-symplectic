import DistinguishedPainleve.Moments
import JointMoments.BarnesFinite
import Mathlib.LinearAlgebra.Vandermonde

/-! The normalization at zero in Proposition 2.6, equation (60).
The factorial Hankel determinant is evaluated by reversing both indices,
clearing factorial denominators and using the monic descending Pochhammer
basis in the Vandermonde determinant. -/

open Polynomial
open scoped BigOperators

namespace DistinguishedPainleve

noncomputable section

@[simp] theorem modifiedBesselSeries_zero (m : ℕ) :
    modifiedBesselSeries m 0 = ((m.factorial : ℝ))⁻¹ := by
  rw [modifiedBesselSeries, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

private theorem factorialProduct_barnes (s : ℕ) :
    (∏ i : Fin s, (i.val.factorial : ℝ)) /
        (∏ i : Fin s, ((s + i.val).factorial : ℝ)) = JointMoments.barnesConstant s := by
  have h0 := JointMoments.gamma_prod_eq_barnesG (u := 0) (by norm_num) s
  have hs : -(1 : ℝ) < (s : ℝ) := (by norm_num : -(1 : ℝ) < 0).trans_le (Nat.cast_nonneg s)
  have h1 := JointMoments.gamma_prod_eq_barnesG hs s
  have hn : ∏ i : Fin s, (i.val.factorial : ℝ) = JointMoments.barnesG ((s : ℝ) + 1) := by
    have he : (∏ j ∈ Finset.range s, Real.Gamma (0 + ((j + 1 : ℕ) : ℝ))) =
        ∏ i : Fin s, (i.val.factorial : ℝ) := by
      simp only [zero_add, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
      exact Finset.prod_range _
    rw [he] at h0
    simpa only [zero_add, JointMoments.barnesG_one, div_one] using h0
  have hd : ∏ i : Fin s, ((s + i.val).factorial : ℝ) =
      JointMoments.barnesG (2 * (s : ℝ) + 1) / JointMoments.barnesG ((s : ℝ) + 1) := by
    have he : (∏ j ∈ Finset.range s, Real.Gamma ((s : ℝ) + ((j + 1 : ℕ) : ℝ))) =
        ∏ i : Fin s, ((s + i.val).factorial : ℝ) := by
      have hg (j : ℕ) : Real.Gamma ((s : ℝ) + ((j + 1 : ℕ) : ℝ)) =
          ((s + j).factorial : ℝ) := by
        rw [show (s : ℝ) + ((j + 1 : ℕ) : ℝ) = ((s + j : ℕ) : ℝ) + 1 by
          push_cast; ring, Real.Gamma_nat_eq_factorial]
      simp_rw [hg]
      exact Finset.prod_range _
    rw [he] at h1
    convert h1 using 2
    congr 1
    ring
  rw [hn, hd, JointMoments.barnesConstant]
  field_simp

private theorem vandermonde_nat (s : ℕ) :
    (Matrix.vandermonde (fun i : Fin s => (i.val : ℝ))).det =
      ∏ i : Fin s, (i.val.factorial : ℝ) := by
  cases s with
  | zero => simp
  | succ s =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial]
    norm_cast
    exact ((Finset.prod_range _).symm.trans (Nat.prod_range_succ_factorial s)).symm

private theorem vandermonde_negative_nat (s : ℕ) :
    (Matrix.vandermonde (fun i : Fin s => -(i.val : ℝ))).det =
      (-1 : ℝ) ^ (s * (s - 1) / 2) * ∏ i : Fin s, (i.val.factorial : ℝ) := by
  have he : Matrix.vandermonde (fun i : Fin s => -(i.val : ℝ)) =
      Matrix.of (fun i j : Fin s => (-1 : ℝ) ^ j.val *
        Matrix.vandermonde (fun i : Fin s => (i.val : ℝ)) i j) := by
    ext i j
    simp only [Matrix.vandermonde_apply, Matrix.of_apply]
    rw [← mul_pow]
    congr 1
    ring
  rw [he, Matrix.det_mul_row, vandermonde_nat, Finset.prod_pow_eq_pow_sum,
    ← Finset.sum_range (fun i : ℕ => i), Finset.sum_range_id]

/-- The reciprocal-factorial Hankel determinant is the signed Barnes constant. -/
theorem det_inverse_factorial (s : ℕ) :
    (Matrix.of (fun i j : Fin s => (((i.val + j.val + 1).factorial : ℝ))⁻¹)).det =
      (-1 : ℝ) ^ (s * (s - 1) / 2) * JointMoments.barnesConstant s := by
  classical
  let A : Matrix (Fin s) (Fin s) ℝ := Matrix.of (fun i j =>
    (((i.val + j.val + 1).factorial : ℝ))⁻¹)
  let v (i : Fin s) : ℕ := s + i.rev.val
  let D (i : Fin s) : ℝ := ((v i).factorial : ℝ)
  have hscale : Matrix.of (fun i j : Fin s => D i * A i.rev j.rev) =
      Matrix.of (fun i j : Fin s => (descPochhammer ℝ j.val).eval (v i : ℝ)) := by
    ext i j
    change D i * A i.rev j.rev = (descPochhammer ℝ j.val).eval (v i : ℝ)
    rw [descPochhammer_eval_eq_descFactorial]
    have hj : j.val ≤ v i := by dsimp [v]; omega
    have he : v i - j.val = i.rev.val + j.rev.val + 1 := by
      dsimp [v]
      omega
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.factorial_mul_descFactorial hj)
    push_cast at h
    rw [he] at h
    have hn : (((i.rev.val + j.rev.val + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    change ((v i).factorial : ℝ) / ((i.rev.val + j.rev.val + 1).factorial : ℝ) = _
    apply (div_eq_iff hn).mpr
    simpa only [mul_comm] using h.symm
  have hdet : (∏ i : Fin s, D i) * A.det =
      (Matrix.vandermonde (fun i : Fin s => (v i : ℝ))).det := by
    have he := congrArg Matrix.det hscale
    change (Matrix.of (fun i j : Fin s => D i *
      (A.submatrix Fin.revPerm Fin.revPerm) i j)).det = _ at he
    rw [Matrix.det_mul_column D (A.submatrix Fin.revPerm Fin.revPerm)] at he
    change (∏ i : Fin s, D i) * (A.submatrix Fin.revPerm Fin.revPerm).det = _ at he
    rw [Matrix.det_submatrix_equiv_self] at he
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i : Fin s => (v i : ℝ)) (fun j : Fin s => descPochhammer ℝ j.val)
      (fun j => descPochhammer_natDegree ℝ j.val)
      (fun j => monic_descPochhammer ℝ j.val)] at he
    exact he
  have hv : (Matrix.vandermonde (fun i : Fin s => (v i : ℝ))).det =
      (-1 : ℝ) ^ (s * (s - 1) / 2) * ∏ i : Fin s, (i.val.factorial : ℝ) := by
    have he : (fun i : Fin s => (v i : ℝ)) =
        fun i : Fin s => -(i.val : ℝ) + ((2 * s - 1 : ℕ) : ℝ) := by
      funext i
      change ((s + i.rev.val : ℕ) : ℝ) = _
      rw [Nat.cast_add]
      have hi : s + i.rev.val + i.val = 2 * s - 1 := by simp only [Fin.val_rev]; omega
      have hc := congrArg (fun n : ℕ => (n : ℝ)) hi
      push_cast at hc
      linarith
    rw [he, Matrix.det_vandermonde_add, vandermonde_negative_nat]
  have hD : ∏ i : Fin s, D i = ∏ i : Fin s, ((s + i.val).factorial : ℝ) := by
    exact Fintype.prod_equiv Fin.revPerm (fun i => D i)
      (fun i => ((s + i.val).factorial : ℝ)) (fun i => rfl)
  have hDn : (∏ i : Fin s, D i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change A.det = _
  rw [hv] at hdet
  have he : A.det = ((-1 : ℝ) ^ (s * (s - 1) / 2) *
      ∏ i : Fin s, (i.val.factorial : ℝ)) / ∏ i : Fin s, D i :=
    (eq_div_iff hDn).mpr (by rw [mul_comm, hdet])
  rw [he, hD, mul_div_assoc, factorialProduct_barnes]

/-- The determinant at zero fixes the multiplicative constant in (60). -/
theorem det_modifiedBesselSeries_zero (s : ℕ) :
    (Matrix.of (fun i j : Fin s => modifiedBesselSeries (i.val + j.val + 1) 0)).det =
      (-1 : ℝ) ^ (s * (s - 1) / 2) * JointMoments.barnesConstant s := by
  simp only [modifiedBesselSeries_zero]
  exact det_inverse_factorial s

end

end DistinguishedPainleve
