import BaileyKeating.OrthogonalPolynomialHaarDerivative
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Actual special orthogonal exponential curves

A real matrix exponential has positive determinant: write it as the square of
the exponential of half the matrix. A skew-symmetric exponential is orthogonal,
so its determinant is one. These curves give zero Haar mean for every matrix
polynomial Lie derivative in a real skew-symmetric direction.
-/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.Operator

theorem real_matrix_exp_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : 0 < (exp A).det := by
  let B := (1/2 : ℝ) • A
  have hB : B + B = A := by
    dsimp [B]
    rw [← add_smul]
    norm_num
  have he : exp A = exp B * exp B := by
    rw [← Matrix.exp_add_of_commute B B (Commute.refl B), hB]
  rw [he, Matrix.det_mul]
  exact mul_self_pos.mpr ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp B)).ne_zero

set_option backward.isDefEq.respectTransparency false in
def soExpCurve {N : ℕ} (X : SOMatrix N) (hX : X.transpose = -X) (t : ℝ) : SO N := by
  have hs : star (t • X) = -(t • X) := by
    change (t • X).conjTranspose = -(t • X)
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_smul, hX, smul_neg]
  have hu : exp (t • X) ∈ unitary (SOMatrix N) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hs
  refine ⟨⟨exp (t • X), hu⟩, ?_⟩
  have hd := congrArg Matrix.det hu.1
  change (star (exp (t • X)) * exp (t • X)).det = (1 : SOMatrix N).det at hd
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
    star_trivial, Matrix.det_one] at hd
  have hp := real_matrix_exp_det_pos (t • X)
  change (exp (t • X)).det = 1
  nlinarith only [hd, hp]

@[simp] theorem soExpCurve_zero {N : ℕ} (X : SOMatrix N) (hX : X.transpose = -X) :
    soExpCurve X hX 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change exp ((0 : ℝ) • X) = 1
  rw [zero_smul, NormedSpace.exp_zero]

set_option backward.isDefEq.respectTransparency false in
theorem soExpCurve_hasDerivAt {N : ℕ} (X : SOMatrix N) (hX : X.transpose = -X)
    (i j : SOIndex N) :
    HasDerivAt (fun t : ℝ => soComplexMatrix (soExpCurve X hX t) i j) (X i j : ℂ) 0 := by
  have hd : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const X (0 : ℝ)
  let L : SOMatrix N →ₗ[ℝ] ℝ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd)

/-- Actual probability SO Haar annihilates polynomial derivatives in every Lie direction. -/
theorem integral_soPolynomialLieDerivative_eq_zero_of_skew {N : ℕ} (X : SOMatrix N)
    (hX : X.transpose = -X) (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    (∫ g : SO N, MvPolynomial.aeval
      (fun ij : SOIndex N × SOIndex N => soComplexMatrix g ij.1 ij.2)
      (soPolynomialLieDerivative (X.map (algebraMap ℝ ℂ)) p) ∂soHaar N) = 0 :=
  integral_soPolynomialLieDerivative_eq_zero (soExpCurve X hX) _ p
    (soExpCurve_zero X hX) (soExpCurve_hasDerivAt X hX)

end BaileyKeating.Analytic
