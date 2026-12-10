import BaileyKeating.OrthogonalContinuousHaar
import BaileyKeating.PolynomialCurveDerivative

/-! # Infinitesimal SO Haar invariance for actual matrix-entry polynomials -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory

abbrev SOComplexMatrix (N : ℕ) := Matrix (SOIndex N) (SOIndex N) ℂ

@[simp] theorem soComplexMatrix_one (N : ℕ) : soComplexMatrix (1 : SO N) = 1 := by
  change (1 : SOMatrix N).map (algebraMap ℝ ℂ) = 1
  exact Matrix.map_one _ (map_zero _) (map_one _)

@[simp] theorem soComplexMatrix_mul {N : ℕ} (a g : SO N) :
    soComplexMatrix (a*g) = soComplexMatrix a * soComplexMatrix g := by
  exact Matrix.map_mul (L := soMatrix a) (M := soMatrix g)

def soCoordinate (N : ℕ) (ij : SOIndex N × SOIndex N) : C(SO N, ℂ) :=
  ⟨fun g => soComplexMatrix g ij.1 ij.2, by fun_prop⟩

def soPolynomialFunction {N : ℕ} (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) : C(SO N, ℂ) :=
  MvPolynomial.aeval (soCoordinate N) p

@[simp] theorem soPolynomialFunction_apply {N : ℕ}
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) (g : SO N) :
    soPolynomialFunction p g =
      MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => soComplexMatrix g ij.1 ij.2) p := by
  change (ContinuousMap.evalAlgHom ℂ ℂ g) (MvPolynomial.aeval (soCoordinate N) p) = _
  rw [MvPolynomial.comp_aeval_apply]
  rfl

def soLeftTranslationAlgHom {N : ℕ} (a : SO N) : C(SO N, ℂ) →ₐ[ℂ] C(SO N, ℂ) where
  toFun := soLeftTranslate a
  map_zero' := by ext g; rfl
  map_one' := by ext g; rfl
  map_add' _ _ := by ext g; rfl
  map_mul' _ _ := by ext g; rfl
  commutes' _ := by ext g; rfl

def soComplexMatrixLinearCoordinate (N : ℕ) (A : SOComplexMatrix N) (ij : SOIndex N × SOIndex N) :
    C(SO N, ℂ) :=
  ∑ k, A ij.1 k • soCoordinate N (k, ij.2)

theorem soLeftTranslate_coordinate {N : ℕ} (a : SO N) (ij : SOIndex N × SOIndex N) :
    soLeftTranslate a (soCoordinate N ij) = soComplexMatrixLinearCoordinate N (soComplexMatrix a) ij := by
  ext g
  change soComplexMatrix (a*g) ij.1 ij.2 = _
  rw [soComplexMatrix_mul]
  simp [soComplexMatrixLinearCoordinate, soCoordinate, Matrix.mul_apply]

theorem soComplexMatrixLinearCoordinate_one (N : ℕ) :
    soComplexMatrixLinearCoordinate N 1 = soCoordinate N := by
  funext ij
  ext g
  simp [soComplexMatrixLinearCoordinate, soCoordinate, Matrix.one_apply]

theorem soLeftTranslate_polynomial {N : ℕ} (a : SO N)
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    soLeftTranslate a (soPolynomialFunction p) =
      MvPolynomial.aeval (soComplexMatrixLinearCoordinate N (soComplexMatrix a)) p := by
  change soLeftTranslationAlgHom a (MvPolynomial.aeval (soCoordinate N) p) = _
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun ij => soLeftTranslationAlgHom a (soCoordinate N ij)) =
      soComplexMatrixLinearCoordinate N (soComplexMatrix a) := by
    funext ij
    exact soLeftTranslate_coordinate a ij
  rw [he]

theorem soComplexMatrixLinearCoordinate_hasDerivAt {N : ℕ} (A : ℝ → SOComplexMatrix N) (X : SOComplexMatrix N)
    (t : ℝ) (hA : ∀ i j, HasDerivAt (fun s => A s i j) (X i j) t)
    (ij : SOIndex N × SOIndex N) :
    HasDerivAt (fun s => soComplexMatrixLinearCoordinate N (A s) ij)
      (soComplexMatrixLinearCoordinate N X ij) t := by
  exact HasDerivAt.fun_sum (fun k _ => (hA ij.1 k).smul_const (soCoordinate N (k, ij.2)))

/-- The actual left matrix directional derivative on coordinate polynomials. -/
def soPolynomialLieDerivative {N : ℕ} (X : SOComplexMatrix N)
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    MvPolynomial (SOIndex N × SOIndex N) ℂ :=
  ∑ ij : SOIndex N × SOIndex N,
    (∑ k, MvPolynomial.C (X ij.1 k) * MvPolynomial.X (k, ij.2)) * MvPolynomial.pderiv ij p

theorem soPolynomialFunction_lieDerivative {N : ℕ} (X : SOComplexMatrix N)
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    soPolynomialFunction (soPolynomialLieDerivative X p) =
      polynomialDirectionalEval (soCoordinate N) (soComplexMatrixLinearCoordinate N X) p := by
  simp only [soPolynomialFunction, soPolynomialLieDerivative, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, polynomialDirectionalEval,
    soComplexMatrixLinearCoordinate, Algebra.smul_def]

theorem soLeftTranslate_polynomial_hasDerivAt {N : ℕ} (a : ℝ → SO N) (X : SOComplexMatrix N)
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) (ha : a 0 = 1)
    (hA : ∀ i j, HasDerivAt (fun s => soComplexMatrix (a s) i j) (X i j) 0) :
    HasDerivAt (fun s => soLeftTranslate (a s) (soPolynomialFunction p))
      (soPolynomialFunction (soPolynomialLieDerivative X p)) 0 := by
  simp_rw [soLeftTranslate_polynomial]
  have h := hasDerivAt_mvPolynomial_aeval p
    (fun s => soComplexMatrixLinearCoordinate N (soComplexMatrix (a s))) (soComplexMatrixLinearCoordinate N X) 0
    (fun ij => soComplexMatrixLinearCoordinate_hasDerivAt _ X 0 hA ij)
  have hb : soComplexMatrixLinearCoordinate N (soComplexMatrix (a 0)) = soCoordinate N := by
    rw [ha, soComplexMatrix_one]
    exact soComplexMatrixLinearCoordinate_one N
  rw [hb, ← soPolynomialFunction_lieDerivative] at h
  exact h

/-- Haar annihilates the polynomial derivative along every actual special orthogonal curve through one. -/
theorem integral_soPolynomialLieDerivative_eq_zero {N : ℕ} (a : ℝ → SO N) (X : SOComplexMatrix N)
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) (ha : a 0 = 1)
    (hA : ∀ i j, HasDerivAt (fun s => soComplexMatrix (a s) i j) (X i j) 0) :
    (∫ g : SO N, MvPolynomial.aeval
      (fun ij : SOIndex N × SOIndex N => soComplexMatrix g ij.1 ij.2)
      (soPolynomialLieDerivative X p) ∂soHaar N) = 0 := by
  have h := integral_soLeftTranslate_derivative_eq_zero a (soPolynomialFunction p)
    (soPolynomialFunction (soPolynomialLieDerivative X p)) 0
    (soLeftTranslate_polynomial_hasDerivAt a X p ha hA)
  simpa only [soPolynomialFunction_apply] using h

end BaileyKeating.Analytic
