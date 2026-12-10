import BaileyKeating.ContinuousHaarIntegral
import BaileyKeating.GTMatrixPolynomial
import BaileyKeating.PolynomialCurveDerivative

/-! # Infinitesimal Haar invariance for actual matrix-entry polynomials -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory

def spCoordinate (N : ℕ) (ij : SpIndex N × SpIndex N) : C(Sp N, ℂ) :=
  ⟨fun g => spMatrix g ij.1 ij.2, by fun_prop⟩

def spPolynomialFunction {N : ℕ} (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) : C(Sp N, ℂ) :=
  MvPolynomial.aeval (spCoordinate N) p

@[simp] theorem spPolynomialFunction_apply {N : ℕ}
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) (g : Sp N) :
    spPolynomialFunction p g =
      MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => spMatrix g ij.1 ij.2) p := by
  change (ContinuousMap.evalAlgHom ℂ ℂ g) (MvPolynomial.aeval (spCoordinate N) p) = _
  rw [MvPolynomial.comp_aeval_apply]
  rfl

def spLeftTranslationAlgHom {N : ℕ} (a : Sp N) : C(Sp N, ℂ) →ₐ[ℂ] C(Sp N, ℂ) where
  toFun := spLeftTranslate a
  map_zero' := by ext g; rfl
  map_one' := by ext g; rfl
  map_add' _ _ := by ext g; rfl
  map_mul' _ _ := by ext g; rfl
  commutes' _ := by ext g; rfl

def spMatrixLinearCoordinate (N : ℕ) (A : SpMatrix N) (ij : SpIndex N × SpIndex N) :
    C(Sp N, ℂ) :=
  ∑ k, A ij.1 k • spCoordinate N (k, ij.2)

theorem spLeftTranslate_coordinate {N : ℕ} (a : Sp N) (ij : SpIndex N × SpIndex N) :
    spLeftTranslate a (spCoordinate N ij) = spMatrixLinearCoordinate N (spMatrix a) ij := by
  ext g
  change (spMatrix a * spMatrix g) ij.1 ij.2 = _
  simp [spMatrixLinearCoordinate, spCoordinate, Matrix.mul_apply, smul_eq_mul]

theorem spMatrixLinearCoordinate_one (N : ℕ) :
    spMatrixLinearCoordinate N 1 = spCoordinate N := by
  funext ij
  ext g
  simp [spMatrixLinearCoordinate, spCoordinate, Matrix.one_apply]

theorem spLeftTranslate_polynomial {N : ℕ} (a : Sp N)
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    spLeftTranslate a (spPolynomialFunction p) =
      MvPolynomial.aeval (spMatrixLinearCoordinate N (spMatrix a)) p := by
  change spLeftTranslationAlgHom a (MvPolynomial.aeval (spCoordinate N) p) = _
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun ij => spLeftTranslationAlgHom a (spCoordinate N ij)) =
      spMatrixLinearCoordinate N (spMatrix a) := by
    funext ij
    exact spLeftTranslate_coordinate a ij
  rw [he]

theorem spMatrixLinearCoordinate_hasDerivAt {N : ℕ} (A : ℝ → SpMatrix N) (X : SpMatrix N)
    (t : ℝ) (hA : ∀ i j, HasDerivAt (fun s => A s i j) (X i j) t)
    (ij : SpIndex N × SpIndex N) :
    HasDerivAt (fun s => spMatrixLinearCoordinate N (A s) ij)
      (spMatrixLinearCoordinate N X ij) t := by
  exact HasDerivAt.fun_sum (fun k _ => (hA ij.1 k).smul_const (spCoordinate N (k, ij.2)))

/-- The actual left matrix directional derivative on coordinate polynomials. -/
def spPolynomialLieDerivative {N : ℕ} (X : SpMatrix N)
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    MvPolynomial (SpIndex N × SpIndex N) ℂ :=
  ∑ ij : SpIndex N × SpIndex N,
    (∑ k, MvPolynomial.C (X ij.1 k) * MvPolynomial.X (k, ij.2)) * MvPolynomial.pderiv ij p

theorem spPolynomialFunction_lieDerivative {N : ℕ} (X : SpMatrix N)
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    spPolynomialFunction (spPolynomialLieDerivative X p) =
      polynomialDirectionalEval (spCoordinate N) (spMatrixLinearCoordinate N X) p := by
  simp only [spPolynomialFunction, spPolynomialLieDerivative, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, polynomialDirectionalEval,
    spMatrixLinearCoordinate, Algebra.smul_def]

theorem spLeftTranslate_polynomial_hasDerivAt {N : ℕ} (a : ℝ → Sp N) (X : SpMatrix N)
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) (ha : a 0 = 1)
    (hA : ∀ i j, HasDerivAt (fun s => spMatrix (a s) i j) (X i j) 0) :
    HasDerivAt (fun s => spLeftTranslate (a s) (spPolynomialFunction p))
      (spPolynomialFunction (spPolynomialLieDerivative X p)) 0 := by
  simp_rw [spLeftTranslate_polynomial]
  have h := hasDerivAt_mvPolynomial_aeval p
    (fun s => spMatrixLinearCoordinate N (spMatrix (a s))) (spMatrixLinearCoordinate N X) 0
    (fun ij => spMatrixLinearCoordinate_hasDerivAt _ X 0 hA ij)
  have hb : spMatrixLinearCoordinate N (spMatrix (a 0)) = spCoordinate N := by
    rw [ha]
    exact spMatrixLinearCoordinate_one N
  rw [hb, ← spPolynomialFunction_lieDerivative] at h
  exact h

/-- Haar annihilates the polynomial derivative along every actual symplectic curve through one. -/
theorem integral_spPolynomialLieDerivative_eq_zero {N : ℕ} (a : ℝ → Sp N) (X : SpMatrix N)
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) (ha : a 0 = 1)
    (hA : ∀ i j, HasDerivAt (fun s => spMatrix (a s) i j) (X i j) 0) :
    (∫ g : Sp N, MvPolynomial.aeval
      (fun ij : SpIndex N × SpIndex N => spMatrix g ij.1 ij.2)
      (spPolynomialLieDerivative X p) ∂spHaar N) = 0 := by
  have h := integral_spLeftTranslate_derivative_eq_zero a (spPolynomialFunction p)
    (spPolynomialFunction (spPolynomialLieDerivative X p)) 0
    (spLeftTranslate_polynomial_hasDerivAt a X p ha hA)
  simpa only [spPolynomialFunction_apply] using h

end BaileyKeating.Analytic
