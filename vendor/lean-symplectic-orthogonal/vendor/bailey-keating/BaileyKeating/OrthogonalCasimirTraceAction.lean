import BaileyKeating.OrthogonalCasimir
import BaileyKeating.OrthogonalTraceDerivatives
import Mathlib.Data.Int.NatAbs

/-! # Orthogonal Casimir action and the actual Haar trace recurrence

The numerical action is computed at arbitrary complex matrices and then
restricted to actual SO matrices. Transpose equals inverse there, reducing
every trace to a nonnegative ordinary power. Integrating gives an unconditional
all-rank, all-positive-degree recurrence against the actual SO Haar measure.
-/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory

theorem soLieUnits_trace_contraction (N : ℕ) (A B : SOComplexMatrix N) :
    (2 : ℂ)⁻¹ * (∑ a, ∑ b, (soComplexLieUnit N a b * A * soComplexLieUnit N a b * B).trace) =
      (A.transpose * B).trace - A.trace * B.trace := by
  have h := congrArg (fun M : SOComplexMatrix N => (M*B).trace) (soLieUnits_contraction N A)
  simpa only [Matrix.smul_mul, Matrix.sum_mul, Matrix.sub_mul, Matrix.trace_smul,
    Matrix.trace_sum, Matrix.trace_sub, one_mul, smul_eq_mul] using h

theorem eval_soPolynomialCasimir_tracePower {N : ℕ} (G : SOComplexMatrix N) (k : ℕ) :
    MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => G ij.1 ij.2)
      (soPolynomialCasimir (soMatrixTracePolynomial N k)) =
      (k : ℂ) * ∑ r ∈ range k,
        ((G^r).transpose * G^(k-r)).trace -
          (k : ℂ) * ∑ r ∈ range k, (G^r).trace * (G^(k-r)).trace := by
  let f (a b : SOIndex N) (r : ℕ) :=
    (soComplexLieUnit N a b * G^r * soComplexLieUnit N a b * G^(k-r)).trace
  have hs : (∑ a, ∑ b, ∑ r ∈ range k, f a b r) = ∑ r ∈ range k, ∑ a, ∑ b, f a b r := by
    calc
      _ = ∑ a, ∑ r ∈ range k, ∑ b, f a b r := by
        apply sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [soPolynomialCasimir, map_smul, map_sum,
    eval_soPolynomialLieDerivative_tracePower_twice, smul_eq_mul, ← Finset.mul_sum]
  change (2 : ℂ)⁻¹ * ((k : ℂ) * (∑ a, ∑ b, ∑ r ∈ range k, f a b r)) = _
  rw [hs, mul_left_comm, Finset.mul_sum, ← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro r _
  exact soLieUnits_trace_contraction N (G^r) (G^(k-r))

@[simp] theorem soComplexMatrix_natPow {N : ℕ} (g : SO N) (k : ℕ) :
    soComplexMatrix (g^k) = soComplexMatrix g^k := by
  induction k with
  | zero => exact soComplexMatrix_one N
  | succ k ih => rw [pow_succ, soComplexMatrix_mul, ih, pow_succ]

theorem soComplexMatrix_inverse {N : ℕ} (g : SO N) :
    soComplexMatrix g⁻¹ = (soComplexMatrix g).transpose := by
  ext i j
  change ((star (soMatrix g)) i j : ℂ) = (soMatrix g j i : ℂ)
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial]

@[simp] theorem trace_soComplexMatrix_inverse {N : ℕ} (g : SO N) :
    (soComplexMatrix g⁻¹).trace = (soComplexMatrix g).trace := by
  rw [soComplexMatrix_inverse, Matrix.trace_transpose]

def soTracePower {N : ℕ} (g : SO N) (k : ℕ) : ℂ := (soComplexMatrix g^k).trace

@[simp] theorem soTracePower_zero {N : ℕ} (g : SO N) : soTracePower g 0 = ((2*N : ℕ) : ℂ) := by
  simp only [soTracePower, pow_zero, Matrix.trace_one, card_soIndex]

theorem trace_soComplexMatrix_inversePower_mul {N : ℕ} (g : SO N) (a b : ℕ) :
    (soComplexMatrix (g^a)⁻¹ * soComplexMatrix (g^b)).trace =
      soTracePower g (Int.natAbs ((a : ℤ)-b)) := by
  rw [← soComplexMatrix_mul]
  by_cases hab : a ≤ b
  · rw [Int.natAbs_natCast_sub_natCast_of_le hab]
    have he : (g^a)⁻¹ * g^b = g^(b-a) := by
      conv_lhs => rw [show b = a+(b-a) by omega, pow_add]
      rw [inv_mul_cancel_left]
    rw [he, soComplexMatrix_natPow]
    rfl
  · have hba : b ≤ a := by omega
    rw [Int.natAbs_natCast_sub_natCast_of_ge hba]
    have he : (g^a)⁻¹ * g^b = (g^(a-b))⁻¹ := by
      have ha : g^a = g^b * g^(a-b) := by rw [← pow_add]; congr 1; omega
      rw [ha, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [he, trace_soComplexMatrix_inverse, soComplexMatrix_natPow]
    rfl

theorem eval_soPolynomialCasimir_tracePower_SO {N : ℕ} (g : SO N) (k : ℕ) :
    MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => soComplexMatrix g ij.1 ij.2)
      (soPolynomialCasimir (soMatrixTracePolynomial N k)) =
      (k : ℂ) * ∑ r ∈ range k,
        (soTracePower g (Int.natAbs ((r : ℤ)-((k-r : ℕ) : ℤ))) -
          soTracePower g r * soTracePower g (k-r)) := by
  rw [eval_soPolynomialCasimir_tracePower, ← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [← soComplexMatrix_natPow, ← soComplexMatrix_inverse,
    ← soComplexMatrix_natPow, trace_soComplexMatrix_inversePower_mul]
  simp only [soComplexMatrix_natPow, soTracePower]

theorem integral_soTracePower_recurrence {N : ℕ} (k : ℕ) (hk : 0 < k) :
    (∫ g : SO N, ∑ r ∈ range k,
      (soTracePower g (Int.natAbs ((r : ℤ)-((k-r : ℕ) : ℤ))) -
        soTracePower g r * soTracePower g (k-r)) ∂soHaar N) = 0 := by
  have h := integral_soPolynomialCasimir_eq_zero (soMatrixTracePolynomial N k)
  simp_rw [eval_soPolynomialCasimir_tracePower_SO] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (by omega))

theorem integral_soTracePower_one_eq_zero (N : ℕ) :
    (∫ g : SO N, soTracePower g 1 ∂soHaar N) = 0 := by
  have h := integral_soTracePower_recurrence (N := N) 1 (by omega)
  have he (g : SO N) : (∑ r ∈ range 1,
      (soTracePower g (Int.natAbs ((r : ℤ)-((1-r : ℕ) : ℤ))) -
        soTracePower g r * soTracePower g (1-r))) =
      (1-((2*N : ℕ) : ℂ))*soTracePower g 1 := by
    norm_num [soTracePower_zero]
    ring
  simp_rw [he] at h
  rw [integral_const_mul] at h
  have hc : (1-((2*N : ℕ) : ℂ)) ≠ 0 := by
    intro hz
    have hn : (1 : ℂ) = ((2*N : ℕ) : ℂ) := sub_eq_zero.mp hz
    have : 1 = 2*N := by exact_mod_cast hn
    omega
  exact (mul_eq_zero.mp h).resolve_left hc

end BaileyKeating.Analytic
