import BaileyKeating.MatrixUnitContractions

/-! # Uniform projected matrix-unit contractions for the compact symplectic Casimir -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

def spLieUnit (N : ℕ) (a b : SpIndex N) : SpMatrix N :=
  spLieProjection (Matrix.single a b (1 : ℂ))

@[simp] theorem spLieUnit_eq (N : ℕ) (a b : SpIndex N) :
    spLieUnit N a b = Matrix.single a b 1 +
      Matrix.J (Fin N) ℂ * Matrix.single b a 1 * Matrix.J (Fin N) ℂ := by
  simp only [spLieUnit, spLieProjection, Matrix.transpose_single]

@[simp] theorem spLieUnit_conjTranspose (N : ℕ) (a b : SpIndex N) :
    (spLieUnit N a b)ᴴ = spLieUnit N b a := by
  simp only [spLieUnit, spLieProjection_conjTranspose, Matrix.conjTranspose_single, star_one]

theorem sum_matrix_unit_form_right (N : ℕ) (A : SpMatrix N) :
    (∑ a, ∑ b, Matrix.single a b (1 : ℂ) * A *
      (Matrix.J (Fin N) ℂ * Matrix.single a b 1 * Matrix.J (Fin N) ℂ)) =
      -(Matrix.J (Fin N) ℂ * A.transpose * Matrix.J (Fin N) ℂ) := by
  let J := Matrix.J (Fin N) ℂ
  have hJt : J.transpose = -J := Matrix.J_transpose _ _
  calc
    _ = (∑ a, ∑ b, Matrix.single a b (1 : ℂ) * (A * J) * Matrix.single a b 1) * J := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [Matrix.mul_assoc, J]
    _ = (A * J).transpose * J := by rw [sum_matrix_unit_transpose]
    _ = _ := by rw [Matrix.transpose_mul, hJt, Matrix.neg_mul, Matrix.neg_mul]

theorem sum_matrix_unit_form_left (N : ℕ) (A : SpMatrix N) :
    (∑ a, ∑ b, (Matrix.J (Fin N) ℂ * Matrix.single b a (1 : ℂ) * Matrix.J (Fin N) ℂ) * A *
      Matrix.single b a 1) = -(Matrix.J (Fin N) ℂ * A.transpose * Matrix.J (Fin N) ℂ) := by
  let J := Matrix.J (Fin N) ℂ
  have hJt : J.transpose = -J := Matrix.J_transpose _ _
  calc
    _ = J * (∑ a, ∑ b, Matrix.single b a (1 : ℂ) * (J * A) * Matrix.single b a 1) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [Matrix.mul_assoc, J]
    _ = J * (J * A).transpose := by rw [sum_matrix_unit_transpose_reverse]
    _ = _ := by
      simp only [Matrix.transpose_mul, hJt, Matrix.mul_neg, Matrix.mul_assoc]
      rfl

theorem sum_matrix_unit_form_both (N : ℕ) (A : SpMatrix N) :
    (∑ a, ∑ b, (Matrix.J (Fin N) ℂ * Matrix.single b a (1 : ℂ) * Matrix.J (Fin N) ℂ) * A *
      (Matrix.J (Fin N) ℂ * Matrix.single a b 1 * Matrix.J (Fin N) ℂ)) = A.trace • 1 := by
  let J := Matrix.J (Fin N) ℂ
  have hJsq : J * J = -1 := Matrix.J_squared _ _
  have htr : (J * A * J).trace = -A.trace := by
    rw [Matrix.trace_mul_cycle, hJsq, Matrix.neg_mul, one_mul, Matrix.trace_neg]
  calc
    _ = ∑ a, ∑ b, J * (Matrix.single b a (1 : ℂ) * (J * A * J) * Matrix.single a b 1) * J := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [Matrix.mul_assoc, J]
    _ = J * (∑ a, ∑ b, Matrix.single b a (1 : ℂ) * (J * A * J) * Matrix.single a b 1) * J :=
      sum_matrix_sandwich _ _ _
    _ = J * ((J * A * J).trace • 1) * J := by rw [sum_matrix_unit_conjugate_reverse]
    _ = _ := by
      rw [htr, Matrix.mul_smul, Matrix.smul_mul, mul_one, hJsq]
      simp only [smul_neg, neg_smul, neg_neg]

theorem spLieUnit_sandwich_sum (N : ℕ) (A : SpMatrix N) :
    (∑ a, ∑ b, spLieUnit N a b * A * spLieUnit N b a) =
      (2 : ℂ) • (A.trace • 1 - Matrix.J (Fin N) ℂ * A.transpose * Matrix.J (Fin N) ℂ) := by
  simp only [spLieUnit_eq, Matrix.add_mul, Matrix.mul_add, Finset.sum_add_distrib]
  rw [sum_matrix_unit_conjugate, sum_matrix_unit_form_right, sum_matrix_unit_form_left,
    sum_matrix_unit_form_both]
  simp only [two_smul]
  abel

theorem spLieDirections_sandwich (B A : SpMatrix N) :
    spRealLieDirection B * A * spRealLieDirection B +
      spImagLieDirection B * A * spImagLieDirection B =
      (-2 : ℂ) • (spLieProjection B * A * (spLieProjection B)ᴴ +
        (spLieProjection B)ᴴ * A * spLieProjection B) := by
  have hi : spImagLieDirection B * A * spImagLieDirection B =
      -((spLieProjection B + (spLieProjection B)ᴴ) * A *
        (spLieProjection B + (spLieProjection B)ᴴ)) := by
    simp only [spImagLieDirection, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, neg_one_smul]
  rw [hi]
  simp only [spRealLieDirection, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_add, neg_smul, two_smul]
  abel

/-- The uniform coefficient `1/8` includes all projected ordered matrix units. -/
theorem spLieDirections_contraction (N : ℕ) (A : SpMatrix N) :
    (8 : ℂ)⁻¹ • (∑ a : SpIndex N, ∑ b : SpIndex N,
      (spRealLieDirection (Matrix.single a b 1) * A * spRealLieDirection (Matrix.single a b 1) +
       spImagLieDirection (Matrix.single a b 1) * A * spImagLieDirection (Matrix.single a b 1))) =
      -A.trace • 1 + Matrix.J (Fin N) ℂ * A.transpose * Matrix.J (Fin N) ℂ := by
  simp only [spLieDirections_sandwich]
  change (8 : ℂ)⁻¹ • (∑ a, ∑ b, (-2 : ℂ) •
    (spLieUnit N a b * A * (spLieUnit N a b)ᴴ + (spLieUnit N a b)ᴴ * A * spLieUnit N a b)) = _
  simp only [spLieUnit_conjTranspose, ← Finset.smul_sum, Finset.sum_add_distrib]
  have hs : (∑ a, ∑ b, spLieUnit N b a * A * spLieUnit N a b) =
      ∑ a, ∑ b, spLieUnit N a b * A * spLieUnit N b a := Finset.sum_comm
  rw [hs, spLieUnit_sandwich_sum]
  simp only [← two_smul ℂ, smul_smul]
  norm_num
  abel

end BaileyKeating.Analytic
