import BaileyKeating.PolynomialTraceDerivatives
import BaileyKeating.SymplecticCasimir
import BaileyKeating.GTOrdinaryTracePolynomial
import Mathlib.Data.Int.NatAbs

/-! # Uniform Casimir action on ordinary matrix power traces -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory

/-- Trace version of the compact symplectic sandwich contraction. -/
theorem spLieDirections_trace_contraction (N : ℕ) (A B : SpMatrix N) :
    (8 : ℂ)⁻¹ * (∑ a : SpIndex N, ∑ b : SpIndex N,
      ((spRealLieDirection (Matrix.single a b 1) * A *
          spRealLieDirection (Matrix.single a b 1) * B).trace +
       (spImagLieDirection (Matrix.single a b 1) * A *
          spImagLieDirection (Matrix.single a b 1) * B).trace)) =
      -A.trace * B.trace + (Matrix.J (Fin N) ℂ * A.transpose * Matrix.J (Fin N) ℂ * B).trace := by
  have h := congrArg (fun M : SpMatrix N => (M * B).trace)
    (spLieDirections_contraction N A)
  simpa only [Matrix.smul_mul, Matrix.sum_mul, Matrix.add_mul, Matrix.trace_smul,
    Matrix.trace_sum, Matrix.trace_add, one_mul, smul_eq_mul] using h

/-- The numerical formula holds for every complex matrix, including degree and rank zero. -/
theorem eval_spPolynomialCasimir_tracePower {N : ℕ} (G : SpMatrix N) (k : ℕ) :
    MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => G ij.1 ij.2)
      (spPolynomialCasimir (spMatrixTracePolynomial N k)) =
      (k : ℂ) * ∑ r ∈ Finset.range k,
        (-(G ^ r).trace * (G ^ (k-r)).trace +
          (Matrix.J (Fin N) ℂ * (G ^ r).transpose * Matrix.J (Fin N) ℂ * G ^ (k-r)).trace) := by
  let f (a b : SpIndex N) (r : ℕ) :=
    (spRealLieDirection (Matrix.single a b 1) * G ^ r *
      spRealLieDirection (Matrix.single a b 1) * G ^ (k-r)).trace +
    (spImagLieDirection (Matrix.single a b 1) * G ^ r *
      spImagLieDirection (Matrix.single a b 1) * G ^ (k-r)).trace
  have hs : (∑ a, ∑ b, ∑ r ∈ Finset.range k, f a b r) =
      ∑ r ∈ Finset.range k, ∑ a, ∑ b, f a b r := by
    calc
      _ = ∑ a, ∑ r ∈ Finset.range k, ∑ b, f a b r := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [spPolynomialCasimir, map_smul, map_sum, map_add,
    eval_spPolynomialLieDerivative_tracePower_twice, smul_eq_mul,
    ← mul_add, ← Finset.sum_add_distrib, ← Finset.mul_sum]
  change (8 : ℂ)⁻¹ * ((k : ℂ) * (∑ a, ∑ b, ∑ r ∈ Finset.range k, f a b r)) = _
  rw [hs, mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact spLieDirections_trace_contraction N (G ^ r) (G ^ (k-r))

@[simp] theorem spMatrix_natPow {N : ℕ} (g : Sp N) (k : ℕ) :
    spMatrix (g ^ k) = spMatrix g ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change spMatrix (g ^ k) * spMatrix g = _
    rw [ih, pow_succ]

theorem spMatrix_J_transpose_J {N : ℕ} (g : Sp N) :
    Matrix.J (Fin N) ℂ * (spMatrix g).transpose * Matrix.J (Fin N) ℂ =
      -spMatrix g⁻¹ := by
  have hVG : spMatrix g⁻¹ * spMatrix g = 1 := by
    change spMatrix (g⁻¹ * g) = 1
    rw [inv_mul_cancel]
    rfl
  calc
    _ = (spMatrix g⁻¹ * spMatrix g) *
        (Matrix.J (Fin N) ℂ * (spMatrix g).transpose * Matrix.J (Fin N) ℂ) := by
      rw [hVG, one_mul]
    _ = spMatrix g⁻¹ * (spMatrix g * Matrix.J (Fin N) ℂ *
        (spMatrix g).transpose) * Matrix.J (Fin N) ℂ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [spMatrix_symplectic]
      simp only [Matrix.mul_assoc, Matrix.J_squared, Matrix.mul_neg, mul_one]

@[simp] theorem trace_spMatrix_inverse {N : ℕ} (g : Sp N) :
    (spMatrix g⁻¹).trace = (spMatrix g).trace := by
  have h := congrArg Matrix.trace (spMatrix_J_transpose_J g)
  rw [Matrix.trace_mul_cycle, Matrix.J_squared, Matrix.neg_mul, one_mul,
    Matrix.trace_neg, Matrix.trace_transpose, Matrix.trace_neg] at h
  exact neg_injective h.symm

theorem trace_spMatrix_inversePower_mul {N : ℕ} (g : Sp N) (a b : ℕ) :
    (spMatrix (g ^ a)⁻¹ * spMatrix (g ^ b)).trace =
      spTracePower g (Int.natAbs ((a : ℤ) - b)) := by
  change (spMatrix ((g ^ a)⁻¹ * g ^ b)).trace = _
  by_cases hab : a ≤ b
  · rw [Int.natAbs_natCast_sub_natCast_of_le hab]
    have he : (g ^ a)⁻¹ * g ^ b = g ^ (b-a) := by
      conv_lhs => rw [show b = a + (b-a) by omega, pow_add]
      rw [inv_mul_cancel_left]
    rw [he, spMatrix_natPow]
    rfl
  · have hba : b ≤ a := by omega
    rw [Int.natAbs_natCast_sub_natCast_of_ge hba]
    have he : (g ^ a)⁻¹ * g ^ b = (g ^ (a-b))⁻¹ := by
      have ha : g ^ a = g ^ b * g ^ (a-b) := by
        rw [← pow_add, show b + (a-b) = a by omega]
      rw [ha, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [he, trace_spMatrix_inverse, spMatrix_natPow]
    rfl

/-- The symplectic trace formula uses only nonnegative ordinary trace powers. -/
theorem eval_spPolynomialCasimir_tracePower_sp {N : ℕ} (g : Sp N) (k : ℕ) :
    MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => spMatrix g ij.1 ij.2)
      (spPolynomialCasimir (spMatrixTracePolynomial N k)) =
      -(k : ℂ) * ∑ r ∈ Finset.range k,
        (spTracePower g r * spTracePower g (k-r) +
          spTracePower g (Int.natAbs ((r : ℤ) - ((k-r : ℕ) : ℤ)))) := by
  rw [eval_spPolynomialCasimir_tracePower]
  rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [← spMatrix_natPow, spMatrix_J_transpose_J, Matrix.neg_mul, Matrix.trace_neg,
    ← spMatrix_natPow, trace_spMatrix_inversePower_mul]
  simp only [spTracePower, spMatrix_natPow]
  ring

/-- A genuine Haar recurrence, obtained by integrating the computed Casimir. -/
theorem integral_spTracePower_recurrence {N : ℕ} (k : ℕ) (hk : 0 < k) :
    (∫ g : Sp N, ∑ r ∈ Finset.range k,
      (spTracePower g r * spTracePower g (k-r) +
        spTracePower g (Int.natAbs ((r : ℤ) - ((k-r : ℕ) : ℤ)))) ∂spHaar N) = 0 := by
  have h := integral_spPolynomialCasimir_eq_zero (spMatrixTracePolynomial N k)
  simp_rw [eval_spPolynomialCasimir_tracePower_sp] at h
  rw [MeasureTheory.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))

end BaileyKeating.Analytic
