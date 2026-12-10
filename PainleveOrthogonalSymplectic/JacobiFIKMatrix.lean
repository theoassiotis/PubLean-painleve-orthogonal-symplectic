import PainleveOrthogonalSymplectic.JacobiOrthogonalRH
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Instances.Matrix

/-! The actual Fokas–Its–Kitaev matrix and its normalized limit at complex infinity. -/

open Filter Polynomial Matrix
open scoped Topology Matrix

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem tendsto_complex_inv_cocompact :
    Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  simpa only [Metric.cobounded_eq_cocompact] using (tendsto_inv₀_cobounded (α := ℂ))

private theorem eventually_complex_ne_zero : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 1] with z hz
  exact norm_pos_iff.mp (lt_trans zero_lt_one hz)

/-- A monic polynomial is normalized by its leading power in every complex direction. -/
theorem monic_eval₂_div_pow_tendsto (P : ℝ[X]) (hP : P.Monic) :
    Tendsto (fun z : ℂ => P.eval₂ Complex.ofRealHom z / z ^ P.natDegree)
      (cocompact ℂ) (𝓝 1) := by
  have h := (P.reverse.continuous_eval₂ Complex.ofRealHom).continuousAt.tendsto.comp tendsto_complex_inv_cocompact
  have hzero : P.reverse.eval₂ Complex.ofRealHom (0 : ℂ) = 1 := by
    rw [Polynomial.eval₂_at_zero, Polynomial.coeff_zero_reverse, hP.leadingCoeff, map_one]
  rw [hzero] at h
  apply h.congr'
  filter_upwards [eventually_complex_ne_zero] with z hz
  letI : Invertible z := invertibleOfNonzero hz
  have he := Polynomial.eval₂_reverse_mul_pow Complex.ofRealHom z P
  rw [invOf_eq_inv] at he
  exact (eq_div_iff (pow_ne_zero _ hz)).mpr he

def jacobiFIKGamma {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) : ℂ :=
  -(2 * (Real.pi : ℂ) * Complex.I) / (jacobiOrthogonalNorm ha hb ht n : ℂ)

/-- The degree-`n+1` FIK matrix, with the usual Cauchy denominator `x-z`. -/
def jacobiFIKMatrix {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(jacobiOrthogonalPolynomial ha hb ht (n + 1)).eval₂ Complex.ofRealHom z,
      inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht (n + 1)) z;
    jacobiFIKGamma ha hb ht n * (jacobiOrthogonalPolynomial ha hb ht n).eval₂ Complex.ofRealHom z,
      jacobiFIKGamma ha hb ht n * inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht n) z]

/-- Right multiplication by the inverse leading diagonal. -/
def jacobiFIKNormalized {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(jacobiOrthogonalPolynomial ha hb ht (n + 1)).eval₂ Complex.ofRealHom z / z ^ (n + 1),
      z ^ (n + 1) * inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht (n + 1)) z;
    jacobiFIKGamma ha hb ht n * (jacobiOrthogonalPolynomial ha hb ht n).eval₂ Complex.ofRealHom z / z ^ (n + 1),
      jacobiFIKGamma ha hb ht n * (z ^ (n + 1) * inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht n) z)]

theorem jacobiFIKNormalized_eq_mul_diagonal {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) (z : ℂ) :
    jacobiFIKNormalized ha hb ht n z = jacobiFIKMatrix ha hb ht n z *
      Matrix.diagonal ![(z ^ (n + 1))⁻¹, z ^ (n + 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiFIKNormalized, jacobiFIKMatrix, Matrix.mul_diagonal, div_eq_mul_inv, mul_comm, mul_assoc] <;> ring

private theorem jacobiFIKGamma_leading_coefficient {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    jacobiFIKGamma ha hb ht n * (-(jacobiOrthogonalNorm ha hb ht n : ℂ) /
      (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
  have hn : (jacobiOrthogonalNorm ha hb ht n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (jacobiOrthogonalNorm_pos ha hb ht n).ne'
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  unfold jacobiFIKGamma
  field_simp

/-- The complete FIK normalization `Y(z) diag(z^(-N),z^N) → I`, uniformly over complex directions. -/
theorem jacobiFIKNormalized_tendsto {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (jacobiFIKNormalized ha hb ht n) (cocompact ℂ) (𝓝 1) := by
  have hP (k : ℕ) : Tendsto (fun z : ℂ =>
      (jacobiOrthogonalPolynomial ha hb ht k).eval₂ Complex.ofRealHom z / z ^ k)
        (cocompact ℂ) (𝓝 1) := by
    simpa only [(jacobiOrthogonalPolynomial_monic_natDegree ha hb ht k).2] using
      monic_eval₂_div_pow_tendsto (jacobiOrthogonalPolynomial ha hb ht k)
        (jacobiOrthogonalPolynomial_monic_natDegree ha hb ht k).1
  have hC (k : ℕ) := jacobiOrthogonalCauchy_tendsto ha hb ht k
  have h01 : Tendsto (fun z : ℂ => z ^ (n + 1) *
      inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht (n + 1)) z)
        (cocompact ℂ) (𝓝 0) := by
    have h := (hC (n + 1)).mul tendsto_complex_inv_cocompact
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_complex_ne_zero] with z hz
    field_simp
    <;> ring
  have h10 : Tendsto (fun z : ℂ => jacobiFIKGamma ha hb ht n *
      (jacobiOrthogonalPolynomial ha hb ht n).eval₂ Complex.ofRealHom z / z ^ (n + 1))
        (cocompact ℂ) (𝓝 0) := by
    have h := ((hP n).mul tendsto_complex_inv_cocompact).const_mul (jacobiFIKGamma ha hb ht n)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_complex_ne_zero] with z hz
    field_simp
    <;> ring
  have h11 := (hC n).const_mul (jacobiFIKGamma ha hb ht n)
  rw [jacobiFIKGamma_leading_coefficient] at h11
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [jacobiFIKNormalized] using hP (n + 1)
  · simpa [jacobiFIKNormalized] using h01
  · simpa [jacobiFIKNormalized] using h10
  · simpa [jacobiFIKNormalized] using h11

/-- The exact determinant with the FIK sign and norm coefficient visible. -/
theorem det_jacobiFIKMatrix {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (z : ℂ) :
    (jacobiFIKMatrix ha hb ht n z).det = jacobiFIKGamma ha hb ht n *
      ((jacobiOrthogonalPolynomial ha hb ht (n + 1)).eval₂ Complex.ofRealHom z *
        inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht n) z -
       (jacobiOrthogonalPolynomial ha hb ht n).eval₂ Complex.ofRealHom z *
        inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht (n + 1)) z) := by
  simp only [jacobiFIKMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem det_jacobiFIKNormalized_eq {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (jacobiFIKNormalized ha hb ht n z).det = (jacobiFIKMatrix ha hb ht n z).det := by
  rw [jacobiFIKNormalized_eq_mul_diagonal, Matrix.det_mul, Matrix.det_diagonal]
  simp [pow_ne_zero _ hz]

/-- In particular the actual FIK determinant has limit one at complex infinity. -/
theorem det_jacobiFIKMatrix_tendsto {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun z => (jacobiFIKMatrix ha hb ht n z).det) (cocompact ℂ) (𝓝 1) := by
  have h := continuous_id.matrix_det.continuousAt.tendsto.comp (jacobiFIKNormalized_tendsto ha hb ht n)
  simp only [Function.comp_def, id_eq, Matrix.det_one] at h
  apply h.congr'
  filter_upwards [eventually_complex_ne_zero] with z hz
  exact det_jacobiFIKNormalized_eq ha hb ht n hz

end
end PainleveOrthogonalSymplectic
