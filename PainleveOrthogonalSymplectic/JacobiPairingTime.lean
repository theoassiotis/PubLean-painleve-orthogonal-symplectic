import PainleveOrthogonalSymplectic.JacobiFIKDifferential
import SymplecticOrthogonal.BesselLaplaceRightDerivatives
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-! Positive-time differentiation of the Jacobi pairing, with the polynomials fixed. -/

open Filter MeasureTheory Polynomial Set SymplecticOrthogonal
open scoped Topology

noncomputable section

namespace PainleveOrthogonalSymplectic

/-- For fixed polynomials, differentiation inserts minus the reciprocal
coordinate into the deformed Jacobi weight. -/
theorem hasDerivAt_inverseJacobiPairing {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (P Q : ℝ[X]) :
    HasDerivAt (fun s : ℝ => inverseJacobiPairing a b s P Q)
      (-(∫ v in Ioo (0 : ℝ) 1, P.eval v * Q.eval v * inverseJacobiWeight a b t v / v)) t := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let w (v : ℝ) := P.eval v * Q.eval v * inverseJacobiWeight a b (t / 2) v
  have hhalf : 0 < t / 2 := half_pos ht
  have hw : Integrable w μ := integrableOn_inverseJacobiPairing ha hb hhalf.le P Q
  have hderiv : Integrable (fun v => -v⁻¹ * w v) μ := by
    have h := (integrableOn_inverseJacobiWeight_div_mul_polynomial a hb hhalf (P * Q)).neg
    apply h.congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.neg_apply, Polynomial.eval_mul, w, div_eq_mul_inv]
    ring
  have hpos : ∀ᵐ v ∂μ, 0 ≤ v⁻¹ :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun v hv => inv_nonneg.mpr hv.1.le
  have hExp (u v : ℝ) : Real.exp (-(u - t / 2) * v⁻¹) * w v =
      P.eval v * Q.eval v * inverseJacobiWeight a b u v := by
    dsimp only [w, inverseJacobiWeight]
    rw [show Real.exp (-(u - t / 2) * v⁻¹) *
        (P.eval v * Q.eval v * (jacobiWeight a b v * Real.exp (-(t / 2) / v))) =
      P.eval v * Q.eval v * (jacobiWeight a b v *
        (Real.exp (-(u - t / 2) * v⁻¹) * Real.exp (-(t / 2) / v))) by ring]
    rw [← Real.exp_add]
    congr 1
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hshift : 0 < t - t / 2 := by linarith
  have h := (hasDerivWithinAt_exp_neg_mul_weight_integral measurable_id.inv hpos hw hderiv
    hshift.le).hasDerivAt (Ici_mem_nhds hshift)
  have h := h.comp_sub_const t (t / 2)
  have hf : (fun u : ℝ => ∫ v, Real.exp (-(u - t / 2) * v⁻¹) * w v ∂μ) =
      fun u => inverseJacobiPairing a b u P Q := by
    funext u
    exact integral_congr_ae (Eventually.of_forall (hExp u))
  change HasDerivAt (fun u : ℝ => ∫ v, Real.exp (-(u - t / 2) * v⁻¹) * w v ∂μ)
    (∫ v, Real.exp (-(t - t / 2) * v⁻¹) * (-v⁻¹ * w v) ∂μ) t at h
  rw [hf] at h
  convert h using 1
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [← hExp t v, div_eq_mul_inv]
  ring

end PainleveOrthogonalSymplectic
