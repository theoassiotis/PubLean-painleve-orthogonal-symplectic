import BaileyKeating.MatrixTraceUnits
import BaileyKeating.SymplecticLieContractions

/-! # Mixed trace contractions for the actual compact symplectic directions -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

theorem trace_form_matrix_unit (N : ℕ) (A : SpMatrix N) (a b : SpIndex N) :
    (Matrix.J (Fin N) ℂ * Matrix.single b a (1 : ℂ) * Matrix.J (Fin N) ℂ * A).trace =
      (Matrix.single b a (1 : ℂ) * (Matrix.J (Fin N) ℂ * A * Matrix.J (Fin N) ℂ)).trace := by
  have h := (Matrix.trace_mul_cycle
    (Matrix.single b a (1 : ℂ) * Matrix.J (Fin N) ℂ) A (Matrix.J (Fin N) ℂ)).symm
  simpa only [Matrix.mul_assoc] using h

theorem spLieUnit_trace_dual_sum (N : ℕ) (A : SpMatrix N) :
    (∑ a, ∑ b, (spLieUnit N a b * A).trace • spLieUnit N b a) =
      (2 : ℂ) • spLieProjection A := by
  let J := Matrix.J (Fin N) ℂ
  have h1 : (∑ a, ∑ b, (Matrix.single a b (1 : ℂ) * A).trace • Matrix.single b a (1 : ℂ)) = A :=
    sum_trace_single_mul_single A
  have h2 : (∑ a, ∑ b, (Matrix.single a b (1 : ℂ) * A).trace •
      (J * Matrix.single a b (1 : ℂ) * J)) = J * A.transpose * J := by
    calc
      _ = ∑ a, ∑ b, J * ((Matrix.single a b (1 : ℂ) * A).trace • Matrix.single a b (1 : ℂ)) * J := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [sum_matrix_sandwich, sum_trace_single_mul_single_transpose]
  have h3 : (∑ a, ∑ b, (Matrix.single b a (1 : ℂ) * (J * A * J)).trace •
      Matrix.single b a (1 : ℂ)) = J * A.transpose * J := by
    rw [Finset.sum_comm, sum_trace_single_mul_single_transpose]
    simp only [Matrix.transpose_mul, Matrix.J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, J, Matrix.mul_assoc]
  have h4 : (∑ a, ∑ b, (Matrix.single b a (1 : ℂ) * (J * A * J)).trace •
      (J * Matrix.single a b (1 : ℂ) * J)) = A := by
    calc
      _ = ∑ a, ∑ b, J * ((Matrix.single b a (1 : ℂ) * (J * A * J)).trace • Matrix.single a b (1 : ℂ)) * J := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (J * J) * A * (J * J) := by
        rw [sum_matrix_sandwich, Finset.sum_comm, sum_trace_single_mul_single]
        simp only [Matrix.mul_assoc]
      _ = A := by
        simp only [J, Matrix.J_squared, Matrix.mul_neg, Matrix.neg_mul,
          neg_neg, mul_one, one_mul]
  simp only [spLieUnit_eq, Matrix.add_mul, Matrix.trace_add, add_smul, smul_add,
    Finset.sum_add_distrib, trace_form_matrix_unit]
  change _ = (2 : ℂ) • (A + J * A.transpose * J)
  rw [h1, h2, h3, h4]
  simp only [two_smul]
  abel

theorem spLieDirections_trace_dual_pair {N : ℕ} (X A : SpMatrix N) :
    (spRealLieDirection X * A).trace • spRealLieDirection X +
      (spImagLieDirection X * A).trace • spImagLieDirection X =
      (-2 : ℂ) • ((spLieProjection X * A).trace • (spLieProjection X)ᴴ +
        ((spLieProjection X)ᴴ * A).trace • spLieProjection X) := by
  have hi : (spImagLieDirection X * A).trace • spImagLieDirection X =
      -((spLieProjection X * A).trace + ((spLieProjection X)ᴴ * A).trace) •
        (spLieProjection X + (spLieProjection X)ᴴ) := by
    simp only [spImagLieDirection, Matrix.smul_mul, Matrix.trace_smul, smul_smul,
      Matrix.add_mul, Matrix.trace_add, smul_eq_mul]
    rw [mul_right_comm Complex.I _ Complex.I, Complex.I_mul_I, neg_one_mul]
  rw [hi]
  simp only [spRealLieDirection, Matrix.sub_mul, Matrix.trace_sub, sub_smul,
    smul_sub, neg_smul, smul_add, add_smul, two_smul]
  abel

theorem spLieDirections_trace_dual_sum (N : ℕ) (A : SpMatrix N) :
    (8 : ℂ)⁻¹ • (∑ a : SpIndex N, ∑ b : SpIndex N,
      ((spRealLieDirection (Matrix.single a b (1 : ℂ)) * A).trace •
          spRealLieDirection (Matrix.single a b (1 : ℂ)) +
       (spImagLieDirection (Matrix.single a b (1 : ℂ)) * A).trace •
          spImagLieDirection (Matrix.single a b (1 : ℂ)))) = -spLieProjection A := by
  simp only [spLieDirections_trace_dual_pair]
  change (8 : ℂ)⁻¹ • (∑ a, ∑ b, (-2 : ℂ) •
    ((spLieUnit N a b * A).trace • (spLieUnit N a b)ᴴ +
     ((spLieUnit N a b)ᴴ * A).trace • spLieUnit N a b)) = _
  simp only [spLieUnit_conjTranspose, ← Finset.smul_sum, Finset.sum_add_distrib]
  have hs : (∑ a, ∑ b, (spLieUnit N b a * A).trace • spLieUnit N a b) =
      ∑ a, ∑ b, (spLieUnit N a b * A).trace • spLieUnit N b a := Finset.sum_comm
  rw [hs, spLieUnit_trace_dual_sum]
  simp only [← two_smul ℂ, smul_smul]
  norm_num

theorem spLieDirections_trace_product_contraction (N : ℕ) (A B : SpMatrix N) :
    (8 : ℂ)⁻¹ * (∑ a : SpIndex N, ∑ b : SpIndex N,
      ((spRealLieDirection (Matrix.single a b (1 : ℂ)) * A).trace *
          (spRealLieDirection (Matrix.single a b (1 : ℂ)) * B).trace +
       (spImagLieDirection (Matrix.single a b (1 : ℂ)) * A).trace *
          (spImagLieDirection (Matrix.single a b (1 : ℂ)) * B).trace)) =
      -(A * B).trace - (Matrix.J (Fin N) ℂ * A.transpose * Matrix.J (Fin N) ℂ * B).trace := by
  have h := congrArg (fun M : SpMatrix N => (M * B).trace)
    (spLieDirections_trace_dual_sum N A)
  simpa only [Matrix.smul_mul, Matrix.sum_mul, Matrix.add_mul, Matrix.trace_smul,
    Matrix.trace_sum, Matrix.trace_add, smul_eq_mul, spLieProjection,
    Matrix.neg_mul, Matrix.trace_neg, neg_add, sub_eq_add_neg] using h

end BaileyKeating.Analytic
