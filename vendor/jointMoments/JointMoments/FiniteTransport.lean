module

public import JointMoments.FiniteNormalizer
public import CauchyMoments.CayleyWeight

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar factors and chamber step in Proposition 2.5, equations
(10) and (11), of arXiv:2005.13961v2. -/

open CauchyMoments MeasureTheory

namespace JointMoments

@[expose] public noncomputable section

theorem cayleyWeyl_scalar (N : ℕ) :
    cauchyWeylAngularConstant N / printedCauchyMatrixNormalizer 0 N =
      (2 : ℝ) ^ ((N : ℝ) ^ 2) / (2 * Real.pi) ^ N / (N.factorial : ℝ) := by
  have ha := (cauchyWeylAngularConstant_pos N).ne'
  have hf : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  rw [printedCauchyMatrixNormalizer_eq_angular_factorial_mul_printed,
    ← huaPickrellNormalizer_eq_printed, huaPickrellNormalizer, finiteGammaProduct,
    printedCircularNormalizer_zero]
  simp only [mul_one, mul_zero, zero_mul, sub_zero,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

private theorem det_one_add_sq_diagonal {N : ℕ} (x : Row N) :
    (Matrix.det (1 + (hermitianDiagonal x : Matrix (Fin N) (Fin N) ℂ) ^ 2)).re =
      ∏ i : Fin N, (1 + (x i) ^ 2) := by
  change (Matrix.det (1 + Matrix.diagonal (fun i => (x i : ℂ)) ^ 2)).re = _
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
  simp only [Pi.pow_apply, ← Complex.ofReal_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_prod, Complex.ofReal_re]

private theorem trace_hermitianDiagonal_re {N : ℕ} (x : Row N) :
    (hermitianDiagonal x : Matrix (Fin N) (Fin N) ℂ).trace.re = traceSum x := by
  change (Matrix.diagonal (fun i => (x i : ℂ))).trace.re = _
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
  rfl

/-- After the rotation, the Cayley modulus, trace and Weyl factors give the
raw eigenvalue integrand of (10), with its exact scalar. -/
theorem cayleyWeyl_traceWeight_diagonal {N : ℕ} (s h : ℝ) (x : Row N) :
    cauchyWeylAngularConstant N * (eigenvalueVandermonde x) ^ 2 *
      hermitianCauchyBaseDensity N (hermitianDiagonal x) *
      (‖Matrix.det (1 + (hermitianCayley (hermitianDiagonal x) :
        Matrix (Fin N) (Fin N) ℂ))‖ ^ (2 * s) *
        (2 : ℝ) ^ (-2 * h) *
        |(hermitianDiagonal x : Matrix (Fin N) (Fin N) ℂ).trace.re| ^ (2 * h)) =
      ((2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * h) / (2 * Real.pi) ^ N /
        (N.factorial : ℝ)) * traceWeightedDensity s h x := by
  let w := ∏ i : Fin N, (1 + (x i) ^ 2)
  have hw : 0 < w := Finset.prod_pos (fun _ _ => by positivity)
  have hprod : w ^ (-(N : ℝ)) * w ^ (-s) =
      ∏ i : Fin N, (1 + (x i) ^ 2) ^ (-(N : ℝ) - s) := by
    rw [← Real.rpow_add hw, ← sub_eq_add_neg]
    exact (Real.finsetProd_rpow _ _ (fun _ _ => by positivity) _).symm
  have hp : (4 : ℝ) ^ ((N : ℝ) * s) = (2 : ℝ) ^ (2 * s * (N : ℝ)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [cayley_modulus_weight, trace_hermitianDiagonal_re]
  unfold hermitianCauchyBaseDensity
  rw [det_one_add_sq_diagonal]
  change cauchyWeylAngularConstant N * _ *
    (w ^ (-(N : ℝ)) / printedCauchyMatrixNormalizer 0 N) *
    ((4 : ℝ) ^ ((N : ℝ) * s) * w ^ (-s) * (2 : ℝ) ^ (-2 * h) *
      |traceSum x| ^ (2 * h)) = _
  calc
    _ = (cauchyWeylAngularConstant N / printedCauchyMatrixNormalizer 0 N) *
        ((4 : ℝ) ^ ((N : ℝ) * s) * (2 : ℝ) ^ (-2 * h)) *
        ((eigenvalueVandermonde x) ^ 2 * (w ^ (-(N : ℝ)) * w ^ (-s)) *
          |traceSum x| ^ (2 * h)) := by ring
    _ = _ := by
      rw [cayleyWeyl_scalar, hp, hprod, traceWeightedDensity, huaPickrellWeight]
      have hpow :
          (2 : ℝ) ^ ((N : ℝ) ^ 2) * ((2 : ℝ) ^ (2 * s * (N : ℝ)) * (2 : ℝ) ^ (-2 * h)) =
            (2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * h) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add
          (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      calc
        _ = ((2 : ℝ) ^ ((N : ℝ) ^ 2) * ((2 : ℝ) ^ (2 * s * (N : ℝ)) * (2 : ℝ) ^ (-2 * h)) /
            (2 * Real.pi) ^ N / (N.factorial : ℝ)) *
            ((eigenvalueVandermonde x ^ 2 * ∏ i : Fin N, (1 + x i ^ 2) ^ (-(N : ℝ) - s)) *
              |traceSum x| ^ (2 * h)) := by ring
        _ = _ := by rw [hpow]

theorem ordered_transport_of_labeled {N : ℕ} {s h : ℝ}
    (hi : Integrable (traceWeightedDensity (N := N) s h))
    (h₁₀ : jointMoment N s h =
      (2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * h) / (2 * Real.pi) ^ N /
        (N.factorial : ℝ) * (∫ x : Row N, traceWeightedDensity s h x)) :
    jointMoment N s h =
      (2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * h) / (2 * Real.pi) ^ N *
        (∫ x in descendingChamber N, traceWeightedDensity s h x) := by
  have hf : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  rw [h₁₀, integral_traceWeightedDensity_eq_factorial_mul_descending s h hi,
    ← mul_assoc, div_mul_cancel₀ _ hf]

end

end JointMoments
