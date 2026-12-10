import BaileyKeating.PolynomialHaarDerivative
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Actual symplectic exponential curves and infinitesimal Haar invariance -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.Operator

def spFormUnit (N : ℕ) : (SpMatrix N)ˣ where
  val := Matrix.J (Fin N) ℂ
  inv := -Matrix.J (Fin N) ℂ
  val_inv := by rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
  inv_val := by rw [Matrix.neg_mul, Matrix.J_squared, neg_neg]

theorem sp_exp_symplectic {N : ℕ} (A : SpMatrix N)
    (hA : A * Matrix.J (Fin N) ℂ + Matrix.J (Fin N) ℂ * A.transpose = 0) :
    exp A * Matrix.J (Fin N) ℂ * (exp A).transpose = Matrix.J (Fin N) ℂ := by
  let U := spFormUnit N
  have hi : A * (U : SpMatrix N) = (U : SpMatrix N) * (-A.transpose) := by
    change A * Matrix.J (Fin N) ℂ = Matrix.J (Fin N) ℂ * (-A.transpose)
    rw [Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left hA
  have he : A = (U : SpMatrix N) * (-A.transpose) * (↑U⁻¹ : SpMatrix N) := by
    calc
      _ = (A * (U : SpMatrix N)) * (↑U⁻¹ : SpMatrix N) := by
        rw [Matrix.mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hi]
  have hex : exp A = (U : SpMatrix N) * exp (-A.transpose) * (↑U⁻¹ : SpMatrix N) := by
    calc
      _ = exp ((U : SpMatrix N) * (-A.transpose) * (↑U⁻¹ : SpMatrix N)) := congrArg (exp) he
      _ = _ := Matrix.exp_units_conj U _
  have hUJ : (↑U⁻¹ : SpMatrix N) * Matrix.J (Fin N) ℂ = 1 := U.inv_val
  calc
    _ = Matrix.J (Fin N) ℂ * exp (-A.transpose) * (exp A).transpose := by
      nth_rw 1 [hex]
      change ((U : SpMatrix N) * exp (-A.transpose) * (↑U⁻¹ : SpMatrix N)) *
        Matrix.J (Fin N) ℂ * (exp A).transpose = _
      calc
        _ = ((U : SpMatrix N) * exp (-A.transpose)) *
            ((↑U⁻¹ : SpMatrix N) * Matrix.J (Fin N) ℂ) * (exp A).transpose := by
          simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hUJ, mul_one]
          rfl
    _ = Matrix.J (Fin N) ℂ := by
      rw [← Matrix.exp_transpose, Matrix.mul_assoc,
        ← Matrix.exp_add_of_commute (-A.transpose) A.transpose (Commute.refl _).neg_left,
        neg_add_cancel, NormedSpace.exp_zero, mul_one]

set_option backward.isDefEq.respectTransparency false in
def spExpCurve {N : ℕ} (X : SpMatrix N) (hstar : Xᴴ = -X)
    (hJ : X * Matrix.J (Fin N) ℂ + Matrix.J (Fin N) ℂ * X.transpose = 0)
    (t : ℝ) : Sp N := by
  refine ⟨⟨exp (t • X), ?_⟩, ?_⟩
  · change exp (t • X) ∈ unitary (SpMatrix N)
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    change (t • X)ᴴ = -(t • X)
    simp only [Matrix.conjTranspose_smul, star_trivial, hstar, smul_neg]
  · apply sp_exp_symplectic
    simpa only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, ← smul_add,
      smul_zero] using congrArg (fun A : SpMatrix N => t • A) hJ

@[simp] theorem spExpCurve_zero {N : ℕ} (X : SpMatrix N) (hstar : Xᴴ = -X)
    (hJ : X * Matrix.J (Fin N) ℂ + Matrix.J (Fin N) ℂ * X.transpose = 0) :
    spExpCurve X hstar hJ 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change exp ((0 : ℝ) • X) = 1
  rw [zero_smul, NormedSpace.exp_zero]

set_option backward.isDefEq.respectTransparency false in
theorem spExpCurve_hasDerivAt {N : ℕ} (X : SpMatrix N) (hstar : Xᴴ = -X)
    (hJ : X * Matrix.J (Fin N) ℂ + Matrix.J (Fin N) ℂ * X.transpose = 0)
    (i j : SpIndex N) :
    HasDerivAt (fun t : ℝ => spMatrix (spExpCurve X hstar hJ t) i j) (X i j) 0 := by
  have hd : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      (hasDerivAt_exp_smul_const X (0 : ℝ))
  let L : SpMatrix N →ₗ[ℝ] ℂ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd

/-- Haar annihilates every polynomial derivative in an actual compact symplectic Lie direction. -/
theorem integral_spPolynomialLieDerivative_eq_zero_of_lie {N : ℕ} (X : SpMatrix N)
    (hstar : Xᴴ = -X)
    (hJ : X * Matrix.J (Fin N) ℂ + Matrix.J (Fin N) ℂ * X.transpose = 0)
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    (∫ g : Sp N, MvPolynomial.aeval
      (fun ij : SpIndex N × SpIndex N => spMatrix g ij.1 ij.2)
      (spPolynomialLieDerivative X p) ∂spHaar N) = 0 :=
  integral_spPolynomialLieDerivative_eq_zero (spExpCurve X hstar hJ) X p
    (spExpCurve_zero X hstar hJ) (spExpCurve_hasDerivAt X hstar hJ)

end BaileyKeating.Analytic
