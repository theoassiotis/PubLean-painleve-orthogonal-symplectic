module

public import SymplecticOrthogonal.LaplaceJets
import SymplecticOrthogonal.JacobiPowerSumAssembly
import Mathlib.Probability.Moments.MGFAnalytic

/-! Positivity and analyticity of the Laplace transforms for positive time. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- A nonnegative observable on a probability space has a positive
analytic Laplace transform at positive time. -/
theorem analyticAt_positiveLaplace {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {p : X → ℝ} (hp : Measurable p)
    (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (fun t : ℝ => ∫ x, Real.exp (-t * p x) ∂μ) t ∧
      0 < ∫ x, Real.exp (-t * p x) ∂μ := by
  have hsub : Ioi (0 : ℝ) ⊆ integrableExpSet (fun x => -p x) μ := by
    intro u hu
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp (hp.neg.const_mul u)).aestronglyMeasurable ?_
    filter_upwards [hp₀] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hu.le (neg_nonpos.mpr hx)
  have hx : t ∈ interior (integrableExpSet (fun x => -p x) μ) :=
    interior_maximal hsub isOpen_Ioi ht
  have heq : (fun t : ℝ => ∫ x, Real.exp (-t * p x) ∂μ) = mgf (fun x => -p x) μ := by
    funext u
    simp only [mgf, neg_mul, mul_neg]
  rw [heq]
  have htInt : Integrable (fun x => Real.exp (t * -p x)) μ := hsub ht
  refine ⟨analyticOnNhd_mgf t hx, ?_⟩
  simpa only [mgf, mul_neg, neg_mul] using mgf_pos (X := fun x => -p x) (t := t) htInt

theorem jacobiLaplace_analytic_pos (N : ℕ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) (u : ℝ) (hu : 0 < u) :
    AnalyticAt ℝ (jacobiLaplace N a b) u ∧ 0 < jacobiLaplace N a b u := by
  let _ : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  exact analyticAt_positiveLaplace (measurable_scaledJacobiPowerSum N 1)
    (ae_scaledJacobiPowerSum_one_nonneg N a b) hu

theorem besselLaplace_analytic_pos (ν : ProbabilityMeasure InverseWishart.Omega)
    (u : ℝ) (hu : 0 < u) : AnalyticAt ℝ (besselLaplace ν) u ∧ 0 < besselLaplace ν u :=
  analyticAt_positiveLaplace (measurable_besselPowerSum 1)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hu

/-- The next derivative of a positive-time Jacobi Laplace jet. -/
theorem hasDerivAt_iteratedDeriv_jacobiLaplace (N m : ℕ) {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    HasDerivAt (iteratedDeriv m (jacobiLaplace N a b))
      (iteratedDeriv (m + 1) (jacobiLaplace N a b) t) t := by
  have h := ((jacobiLaplace_analytic_pos N ha hb t ht).1.iterated_deriv m).differentiableAt
  rw [iteratedDeriv_succ]
  exact (show DifferentiableAt ℝ (iteratedDeriv m (jacobiLaplace N a b)) t by
    rwa [iteratedDeriv_eq_iterate]).hasDerivAt

end SymplecticOrthogonal
