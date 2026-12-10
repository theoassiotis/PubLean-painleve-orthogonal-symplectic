module

public import PainleveOrthogonalSymplectic.BesselZeroModelRH
public import PainleveOrthogonalSymplectic.RHMatrixReflection
import Mathlib.Tactic

/-! Assembly of the scalar Hankel expansions into the normalization (34). -/

open scoped BigOperators Matrix Matrix.Norms.Operator

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The coefficients of the normalized scalar modified Bessel expansion. -/
def besselHankelCoefficient (a : ℝ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (4 * (a : ℂ) ^ 2 - (2 * (j : ℂ) + 1) ^ 2) / (8 * ((j : ℂ) + 1))

/-- The coefficients for the normalized derivatives `I'` and `-K'`. -/
def besselHankelDerivativeCoefficient (a : ℝ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => besselHankelCoefficient a (k + 1) + ((k : ℂ) + 1 / 2) * besselHankelCoefficient a k

def besselHankelPolynomial (a : ℝ) (v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 5, besselHankelCoefficient a k * v ^ k

def besselHankelDerivativePolynomial (a : ℝ) (v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 5, besselHankelDerivativeCoefficient a k * v ^ k

def besselHankelLowerCorrection (a : ℝ) : ℂ := Complex.I / 8 * (4 * (a : ℂ) ^ 2 + 3)

/-- The normalized matrix in terms of its scalar values and derivatives.
Here `v` is the reciprocal of the principal square root of the spectral variable. -/
def besselAsymptoticNormalizedMatrix (a : ℝ) (v f g df dg : ℂ) : RHMatrix :=
  let q := besselHankelLowerCorrection a
  !![(f + g) / 2, Complex.I * v * (g - f) / 2;
    q * (f + g) / 2 + Complex.I * (df - dg) / (2 * v),
    (df + dg) / 2 + q * Complex.I * v * (g - f) / 2]

private theorem besselHankelPolynomial_even (a : ℝ) (v : ℂ) :
    (besselHankelPolynomial a (-v) + besselHankelPolynomial a v) / 2 =
      1 + besselHankelCoefficient a 2 * v ^ 2 + besselHankelCoefficient a 4 * v ^ 4 := by
  norm_num [besselHankelPolynomial, Finset.sum_range_succ, besselHankelCoefficient, Finset.prod_range_succ]
  ring

private theorem besselHankelPolynomial_odd (a : ℝ) (v : ℂ) :
    (besselHankelPolynomial a v - besselHankelPolynomial a (-v)) / 2 =
      besselHankelCoefficient a 1 * v + besselHankelCoefficient a 3 * v ^ 3 := by
  norm_num [besselHankelPolynomial, Finset.sum_range_succ]
  ring

private theorem besselHankelDerivativePolynomial_even (a : ℝ) (v : ℂ) :
    (besselHankelDerivativePolynomial a (-v) + besselHankelDerivativePolynomial a v) / 2 =
      1 + besselHankelDerivativeCoefficient a 2 * v ^ 2 + besselHankelDerivativeCoefficient a 4 * v ^ 4 := by
  norm_num [besselHankelDerivativePolynomial, Finset.sum_range_succ, besselHankelDerivativeCoefficient]
  ring

private theorem besselHankelDerivativePolynomial_odd (a : ℝ) (v : ℂ) :
    (besselHankelDerivativePolynomial a (-v) - besselHankelDerivativePolynomial a v) / 2 =
      -(besselHankelDerivativeCoefficient a 1 * v + besselHankelDerivativeCoefficient a 3 * v ^ 3) := by
  norm_num [besselHankelDerivativePolynomial, Finset.sum_range_succ]
  ring

def besselHankelFourthMatrix (a : ℝ) : RHMatrix :=
  let q := besselHankelLowerCorrection a
  !![besselHankelCoefficient a 4, Complex.I * besselHankelCoefficient a 3;
    q * besselHankelCoefficient a 4,
    besselHankelDerivativeCoefficient a 4 + q * Complex.I * besselHankelCoefficient a 3]

/-- The scalar Laurent polynomials give exactly the coefficient in (34).
The terms of order `v` and `v³` cancel after the quarter-power factors. -/
theorem besselAsymptoticNormalizedMatrix_polynomial (a : ℝ) {v : ℂ} (hv : v ≠ 0) :
    besselAsymptoticNormalizedMatrix a v (besselHankelPolynomial a (-v))
      (besselHankelPolynomial a v) (besselHankelDerivativePolynomial a (-v))
      (besselHankelDerivativePolynomial a v) =
    1 + v ^ 2 • besselZeroFirstCoefficient a + v ^ 4 • besselHankelFourthMatrix a := by
  let e := (besselHankelPolynomial a (-v) + besselHankelPolynomial a v) / 2
  let o := (besselHankelPolynomial a v - besselHankelPolynomial a (-v)) / 2
  let ed := (besselHankelDerivativePolynomial a (-v) + besselHankelDerivativePolynomial a v) / 2
  let od := (besselHankelDerivativePolynomial a (-v) - besselHankelDerivativePolynomial a v) / 2
  let q := besselHankelLowerCorrection a
  have he : e = _ := besselHankelPolynomial_even a v
  have ho : o = _ := besselHankelPolynomial_odd a v
  have hed : ed = _ := besselHankelDerivativePolynomial_even a v
  have hod : od = _ := besselHankelDerivativePolynomial_odd a v
  have hmat : besselAsymptoticNormalizedMatrix a v (besselHankelPolynomial a (-v))
      (besselHankelPolynomial a v) (besselHankelDerivativePolynomial a (-v))
      (besselHankelDerivativePolynomial a v) =
      !![e, Complex.I * v * o; q * e + Complex.I * od / v, ed + q * Complex.I * v * o] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [besselAsymptoticNormalizedMatrix, e, o, ed, od, q] <;> ring
  rw [hmat, he, ho, hed, hod]
  have hi : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [besselZeroFirstCoefficient, besselHankelFourthMatrix, q]
  · norm_num [besselHankelCoefficient, Finset.prod_range_succ]
    ring
  · norm_num [besselHankelCoefficient, Finset.prod_range_succ]
    ring
  · norm_num [besselHankelLowerCorrection, besselHankelCoefficient,
      besselHankelDerivativeCoefficient, Finset.prod_range_succ]
    field_simp [hv]
    ring
  · norm_num [besselHankelLowerCorrection, besselHankelCoefficient,
      besselHankelDerivativeCoefficient, Finset.prod_range_succ]
    ring_nf
    simp only [hi]
    ring

end PainleveOrthogonalSymplectic
