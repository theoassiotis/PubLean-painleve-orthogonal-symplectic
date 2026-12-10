import DistinguishedPainleve.Section2LaguerreAnalytic
import JointMoments.FiniteCharacteristicHankel

/-! Andréief's identification of the deformed Laguerre Hankel determinant in
equation (45) of arXiv:2009.04760v3. -/

open MeasureTheory Set
open scoped BigOperators

namespace DistinguishedPainleve

theorem integral_laguerreRealIntegrand_eq_hankel (N : ℕ) {s u : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hu : 0 ≤ u) :
    (∫ y in positiveRows N, laguerreRealIntegrand N s u y) =
      (N.factorial : ℝ) * deformedLaguerreHankel N s s u := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let w (x : ℝ) := (x + u) ^ s * x ^ s * Real.exp (-x)
  let f (i : Fin N) (x : ℝ) := (x : ℂ) ^ i.val
  let g (i : Fin N) (x : ℝ) := f i x * (w x : ℂ)
  have hfg (i j : Fin N) (x : ℝ) : f i x * g j x = (x ^ (i.val + j.val) * w x : ℝ) := by
    simp only [f, g, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, mul_assoc]
  have hint (i j : Fin N) : Integrable (fun x => f i x * g j x) μ := by
    change IntegrableOn (fun x => f i x * g j x) (Ioi 0)
    exact (integrableOn_laguerreWeight_monomial (i.val + j.val) hs hu).ofReal.congr_fun
      (fun x _ => (hfg i j x).symm) measurableSet_Ioi
  have hμ : (Measure.pi fun _ : Fin N => μ) = volume.restrict (positiveRows N) := by
    have hpos : positiveRows N = univ.pi (fun _ : Fin N => Ioi (0 : ℝ)) := by
      ext y
      simp [positiveRows, Set.mem_pi]
    rw [hpos, volume_pi, Measure.restrict_pi_pi]
  have hAndreief := JointMoments.complex_andreief μ f g hint
  rw [hμ] at hAndreief
  have hIntegrand (y : JointMoments.Row N) :
      Matrix.det (fun i j => f j (y i)) * Matrix.det (fun i j => g j (y i)) =
        (laguerreRealIntegrand N s u y : ℂ) := by
    let V : Matrix (Fin N) (Fin N) ℂ := Matrix.vandermonde (fun i => (y i : ℂ))
    have hv : V.det = (CauchyMoments.eigenvalueVandermonde y : ℂ) := by
      rw [show V = Matrix.vandermonde (fun i => (y i : ℂ)) from rfl, Matrix.det_vandermonde]
      simp only [CauchyMoments.eigenvalueVandermonde, Complex.ofReal_prod, Complex.ofReal_sub]
    have hg : Matrix.det (fun i j => g j (y i)) = (∏ i, (w (y i) : ℂ)) * V.det := by
      have he : (fun i j => g j (y i)) = Matrix.of (fun i j => (w (y i) : ℂ) * V i j) := by
        ext i j
        exact mul_comm _ _
      rw [he]
      exact Matrix.det_mul_column (fun i => (w (y i) : ℂ)) V
    rw [show Matrix.det (fun i j => f j (y i)) = V.det from rfl, hg, hv]
    simp only [laguerreRealIntegrand, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod, w]
    ring
  let H : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun i j =>
    ∫ x in Ioi (0 : ℝ), x ^ (i.val + j.val) * (x + u) ^ s * x ^ s * Real.exp (-x))
  have hentry (i j : Fin N) : (∫ x, f i x * g j x ∂μ) = (H i j : ℂ) := by
    calc
      _ = ∫ x, ((x ^ (i.val + j.val) * w x : ℝ) : ℂ) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall (hfg i j))
      _ = ((∫ x, x ^ (i.val + j.val) * w x ∂μ : ℝ) : ℂ) := integral_complex_ofReal
      _ = _ := by simp only [H, Matrix.of_apply, w, mul_assoc, μ]
  have hdet : Matrix.det (fun i j => ∫ x, f i x * g j x ∂μ) =
      (deformedLaguerreHankel N s s u : ℂ) := by
    simp_rw [hentry]
    exact (Complex.ofRealHom.map_det H).symm
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∫ y in positiveRows N, (laguerreRealIntegrand N s u y : ℂ) := integral_complex_ofReal.symm
    _ = (N.factorial : ℂ) * deformedLaguerreHankel N s s u := by
      simpa only [hIntegrand, hdet] using hAndreief

end DistinguishedPainleve
