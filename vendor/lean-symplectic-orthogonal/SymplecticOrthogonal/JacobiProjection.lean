module

public import SymplecticOrthogonal.JacobiMehlerHeine
public import SymplecticOrthogonal.JacobiPowerSumAssembly
public import InverseWishart.LaguerreJointDensity

/-! The projection determinant for the finite Jacobi eigenvalue density. -/

open Matrix Set
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem det_jacobiEndpointEval (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {N : ℕ} (x : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N => (jacobiEndpointPolynomial a b j.val).eval (x i)).det =
      (Matrix.vandermonde x).det *
        ∏ j : Fin N, (jacobiEndpointPolynomial a b j.val).leadingCoeff := by
  let p (j : Fin N) := jacobiEndpointPolynomial a b j.val
  let q (j : Fin N) := p j * Polynomial.C (p j).leadingCoeff⁻¹
  have hlead (j : Fin N) : (p j).leadingCoeff ≠ 0 :=
    leadingCoeff_jacobiEndpointPolynomial_ne_zero a b ha hb j.val
  have hdeg (j : Fin N) : (q j).natDegree = j.val := by
    dsimp only [q]
    rw [Polynomial.natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero (hlead j)))]
    exact natDegree_jacobiEndpointPolynomial a b ha hb j.val
  have hmonic (j : Fin N) : (q j).Monic :=
    Polynomial.monic_mul_leadingCoeff_inv (Polynomial.leadingCoeff_ne_zero.mp (hlead j))
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (p j).eval (x i)
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (q j).eval (x i)
  have hA : A = B * Matrix.diagonal (fun j => (p j).leadingCoeff) := by
    ext i j
    simp only [A, B, q, Matrix.of_apply, Matrix.mul_diagonal, Polynomial.eval_mul, Polynomial.eval_C]
    rw [mul_assoc, inv_mul_cancel₀ (hlead j), mul_one]
  change A.det = _
  rw [hA, Matrix.det_mul, Matrix.det_diagonal,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x q hdeg hmonic]

/-- A Jacobi wave normalized by the supplied squared norm of its polynomial. -/
def jacobiWave (a b : ℝ) (normSq : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (jacobiWeight a b x) * (jacobiEndpointPolynomial a b n).eval x /
    Real.sqrt (normSq n)

/-- The kernel formed by the first `N` orthonormal Jacobi waves. -/
def jacobiProjectionKernel (a b : ℝ) (normSq : ℕ → ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ j : Fin N, jacobiWave a b normSq j.val x * jacobiWave a b normSq j.val y

/-- The determinant of the finite Jacobi projection equals the squared Vandermonde density
times the quotient of squared leading coefficients by squared polynomial norms. -/
theorem jacobiProjectionKernel_det (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {N : ℕ} (normSq : ℕ → ℝ) (hn : ∀ j : Fin N, 0 < normSq j.val)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) :
    InverseWishart.kernelDet (jacobiProjectionKernel a b normSq N) x =
      realJacobiDensity N a b x *
        ((∏ j : Fin N, (jacobiEndpointPolynomial a b j.val).leadingCoeff ^ 2) /
          (∏ j : Fin N, normSq j.val)) := by
  let P : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => (jacobiEndpointPolynomial a b j.val).eval (x i)
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => jacobiWave a b normSq j.val (x i)
  have hA : A = Matrix.diagonal (fun i => Real.sqrt (jacobiWeight a b (x i))) * P *
      Matrix.diagonal (fun i : Fin N => (Real.sqrt (normSq i.val))⁻¹) := by
    ext i j
    simp [A, P, jacobiWave, div_eq_mul_inv]
  have hK : (Matrix.of fun i j : Fin N => jacobiProjectionKernel a b normSq N (x i) (x j)) =
      A * A.transpose := by
    ext i j
    simp [jacobiProjectionKernel, A, Matrix.mul_apply]
  have hw (i : Fin N) : (Real.sqrt (jacobiWeight a b (x i))) ^ 2 = jacobiWeight a b (x i) :=
    Real.sq_sqrt (jacobiWeight_pos (hx i)).le
  have hnorm (i : Fin N) : (Real.sqrt (normSq i.val)) ^ 2 = normSq i.val :=
    Real.sq_sqrt (hn i).le
  have hP : P.det = (Matrix.vandermonde x).det *
      ∏ j : Fin N, (jacobiEndpointPolynomial a b j.val).leadingCoeff :=
    det_jacobiEndpointEval a b ha hb x
  rw [InverseWishart.kernelDet, hK, Matrix.det_mul, Matrix.det_transpose, ← sq, hA,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hP]
  simp only [realJacobiDensity, mul_pow, ← Finset.prod_pow, inv_pow, hw, hnorm,
    Finset.prod_inv_distrib, InverseWishart.matrix_det_vandermonde_sq, div_eq_mul_inv]
  ring

end SymplecticOrthogonal
