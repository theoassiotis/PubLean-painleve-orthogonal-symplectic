import BaileyKeating.PolynomialCasimirProduct
import BaileyKeating.SymplecticTraceContractions

/-! # The actual mixed Casimir term on every pair of ordinary power traces -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

theorem eval_spPolynomialGamma_tracePowers {N : ℕ} (G : SpMatrix N) (a b : ℕ) :
    MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => G ij.1 ij.2)
      (spPolynomialGamma (spMatrixTracePolynomial N a) (spMatrixTracePolynomial N b)) =
      (a : ℂ) * (b : ℂ) * (-(G ^ (a+b)).trace -
        (Matrix.J (Fin N) ℂ * (G ^ a).transpose * Matrix.J (Fin N) ℂ * G ^ b).trace) := by
  have hf (r s t u : ℂ) : ((a : ℂ)*r)*((b : ℂ)*s) + ((a : ℂ)*t)*((b : ℂ)*u) =
      ((a : ℂ)*(b : ℂ))*(r*s+t*u) := by ring
  simp only [spPolynomialGamma, map_smul, map_sum, map_add, map_mul,
    eval_spPolynomialLieDerivative_tracePower, smul_eq_mul, hf, ← Finset.mul_sum]
  rw [mul_left_comm, spLieDirections_trace_product_contraction, ← pow_add]

theorem eval_spPolynomialGamma_tracePowers_sp {N : ℕ} (g : Sp N) (a b : ℕ) :
    MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => spMatrix g ij.1 ij.2)
      (spPolynomialGamma (spMatrixTracePolynomial N a) (spMatrixTracePolynomial N b)) =
      (a : ℂ) * (b : ℂ) * (-spTracePower g (a+b) +
        spTracePower g (Int.natAbs ((a : ℤ) - b))) := by
  rw [eval_spPolynomialGamma_tracePowers, ← spMatrix_natPow g a,
    spMatrix_J_transpose_J, Matrix.neg_mul, Matrix.trace_neg, ← spMatrix_natPow g b,
    trace_spMatrix_inversePower_mul]
  simp only [sub_neg_eq_add, spTracePower]

end BaileyKeating.Analytic
