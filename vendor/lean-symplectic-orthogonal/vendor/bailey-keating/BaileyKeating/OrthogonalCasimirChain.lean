import BaileyKeating.OrthogonalPolynomialDerivation
import BaileyKeating.OrthogonalCasimirTraceAction
import BaileyKeating.DerivationPolynomialChain
import BaileyKeating.MatrixTraceUnits

/-! # Mixed trace contraction and the actual SO polynomial Casimir chain rule -/
noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

theorem soLieUnits_trace_product_contraction (N : ℕ) (A B : SOComplexMatrix N) :
    (2 : ℂ)⁻¹ * (∑ a, ∑ b,
      (soComplexLieUnit N a b * A).trace * (soComplexLieUnit N a b * B).trace) =
      (A.transpose * B).trace - (A * B).trace := by
  have he : (∑ a, ∑ b, (soComplexLieUnit N a b * A).trace • soComplexLieUnit N a b) =
      (2 : ℂ) • (A.transpose - A) := by
    have hl (a b : SOIndex N) : soComplexLieUnit N a b =
        Matrix.single a b 1 - Matrix.single b a 1 := rfl
    have h₃ : (∑ a,∑ b,(Matrix.single b a 1 * A).trace • Matrix.single a b 1) = A := by
      rw [Finset.sum_comm]
      exact sum_trace_single_mul_single A
    have h₄ : (∑ a,∑ b,(Matrix.single b a 1 * A).trace • Matrix.single b a 1) = A.transpose := by
      rw [Finset.sum_comm]
      exact sum_trace_single_mul_single_transpose A
    simp only [hl,Matrix.sub_mul,Matrix.trace_sub,sub_smul,smul_sub,Finset.sum_sub_distrib]
    rw [sum_trace_single_mul_single_transpose,sum_trace_single_mul_single,h₃,h₄]
    module
  have h := congrArg (fun M : SOComplexMatrix N => (M*B).trace) he
  simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,
    Matrix.sub_mul,Matrix.trace_sub,smul_eq_mul] at h
  rw [h]
  ring

def soPolynomialGamma {N : ℕ} (p q : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    MvPolynomial (SOIndex N × SOIndex N) ℂ :=
  (2 : ℂ)⁻¹ • ∑ a, ∑ b,
    soPolynomialLieDerivative (soComplexLieUnit N a b) p *
    soPolynomialLieDerivative (soComplexLieUnit N a b) q

theorem eval_soPolynomialGamma_tracePowers {N : ℕ} (G : SOComplexMatrix N) (a b : ℕ) :
    MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => G ij.1 ij.2)
      (soPolynomialGamma (soMatrixTracePolynomial N a) (soMatrixTracePolynomial N b)) =
      (a : ℂ) * (b : ℂ) * (((G^a).transpose * G^b).trace - (G^(a+b)).trace) := by
  have hf (r s : ℂ) : ((a : ℂ)*r)*((b : ℂ)*s) = ((a : ℂ)*(b : ℂ))*(r*s) := by ring
  simp only [soPolynomialGamma,map_smul,map_sum,map_mul,
    eval_soPolynomialLieDerivative_tracePower,smul_eq_mul,hf,← Finset.mul_sum]
  rw [mul_left_comm,soLieUnits_trace_product_contraction,← pow_add]

theorem eval_soPolynomialGamma_tracePowers_SO {N : ℕ} (g : SO N) (a b : ℕ) :
    MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => soComplexMatrix g ij.1 ij.2)
      (soPolynomialGamma (soMatrixTracePolynomial N a) (soMatrixTracePolynomial N b)) =
      (a : ℂ) * (b : ℂ) * (soTracePower g (Int.natAbs ((a : ℤ)-b)) - soTracePower g (a+b)) := by
  rw [eval_soPolynomialGamma_tracePowers,← soComplexMatrix_natPow g a,
    ← soComplexMatrix_inverse,← soComplexMatrix_natPow g b,trace_soComplexMatrix_inversePower_mul]
  rfl

theorem soPolynomialCasimir_aeval {N : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → MvPolynomial (SOIndex N × SOIndex N) ℂ) (p : MvPolynomial ι ℂ) :
    soPolynomialCasimir (MvPolynomial.aeval v p) =
      (∑ i, soPolynomialCasimir (v i) * MvPolynomial.aeval v (MvPolynomial.pderiv i p)) +
      ∑ i, ∑ j, soPolynomialGamma (v i) (v j) *
        MvPolynomial.aeval v (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
  have hc (q : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
      soPolynomialCasimir q = (2 : ℂ)⁻¹ • ∑ c : SOIndex N × SOIndex N,
        soPolynomialDerivation (soComplexLieUnit N c.1 c.2)
          (soPolynomialDerivation (soComplexLieUnit N c.1 c.2) q) := by
    simp only [Fintype.sum_prod_type,soPolynomialDerivation_apply,soPolynomialCasimir]
  have hg (q r : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
      soPolynomialGamma q r = (2 : ℂ)⁻¹ • ∑ c : SOIndex N × SOIndex N,
        soPolynomialDerivation (soComplexLieUnit N c.1 c.2) q *
          soPolynomialDerivation (soComplexLieUnit N c.1 c.2) r := by
    simp only [Fintype.sum_prod_type,soPolynomialDerivation_apply,soPolynomialGamma]
  rw [hc,sum_derivation_aeval_twice,smul_add]
  congr 1
  · rw [Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw [← smul_mul_assoc,← hc]
  · rw [Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    rw [← smul_mul_assoc,← hg]
end BaileyKeating.Analytic
