import DistinguishedPainleve.Section3BesselMomentBounds
import DistinguishedPainleve.Section3BesselLimit

/-! The finite right endpoint calculations (103) and their zero-time
limits in (104), for the nonnegative inverse-Laguerre statistic. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace DistinguishedPainleve
noncomputable section

private theorem finiteBesselXi_endpoints {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    ContinuousWithinAt (finiteBesselXi (n + 1) ν) (Ici 0) 0 ∧
      finiteBesselXi (n + 1) ν 0 = 0 ∧
      HasDerivWithinAt (finiteBesselXi (n + 1) ν) (-1 / ν) (Ici 0) 0 := by
  have hν' : -1 < ν := by linarith
  letI := isProbabilityMeasure_laguerreEigenvalueLaw ν hν' (Nat.succ_pos n)
  have hi : Integrable (@finiteLaguerreInverseMean (n + 1))
      (InverseWishart.laguerreEigenvalueLaw ν (n + 1)) := by
    simpa only [Real.rpow_one] using
      (finiteLaguerreInverseMean_rpow_bound hν' (p := 1) le_rfl (by linarith) n).1
  have h := nonnegativeLaplace_scaledLogDerivative_endpoint
    (InverseWishart.laguerreEigenvalueLaw ν (n + 1)) finiteLaguerreInverseMean
    (measurable_finiteLaguerreInverseMean (n + 1))
    (ae_finiteLaguerreInverseMean_nonneg ν (n + 1)) hi
  change ContinuousWithinAt (finiteBesselXi (n + 1) ν) (Ici 0) 0 ∧
    finiteBesselXi (n + 1) ν 0 = 0 ∧ HasDerivWithinAt (finiteBesselXi (n + 1) ν)
      (-(∫ x, finiteLaguerreInverseMean x ∂InverseWishart.laguerreEigenvalueLaw ν (n + 1))) (Ici 0) 0 at h
  simpa only [integral_finiteLaguerreInverseMean hν n, neg_div] using h

/-- The first finite origin clause in (103), including right continuity. -/
theorem finiteBesselXi_continuousWithinAt_zero {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    ContinuousWithinAt (finiteBesselXi (n + 1) ν) (Ici 0) 0 ∧ finiteBesselXi (n + 1) ν 0 = 0 :=
  ⟨(finiteBesselXi_endpoints hν n).1, (finiteBesselXi_endpoints hν n).2.1⟩

/-- The second finite origin clause in (103), as an actual right derivative. -/
theorem finiteBesselXi_hasDerivWithinAt_zero {ν : ℝ} (hν : 1 < ν) (n : ℕ) :
    HasDerivWithinAt (finiteBesselXi (n + 1) ν) (-1 / ν) (Ici 0) 0 :=
  (finiteBesselXi_endpoints (by linarith : 0 < ν) n).2.2

private theorem besselXi_hasDerivWithinAt_zero {ν : ℝ} (hν : 1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ) :
    HasDerivWithinAt (besselXi μ) (-1 / ν) (Ici 0) 0 := by
  convert (besselSigma_hasDerivWithinAt_zero hν hμ).sub_const (ν ^ 2 / 4) using 1
  funext t
  dsimp [besselSigma, besselXi]
  ring

/-- The value convergence at zero in (104), under the first threshold. -/
theorem tendsto_finiteBesselXi_zero {ν : ℝ} (hν : 0 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ) :
    Tendsto (fun n : ℕ => finiteBesselXi (n + 1) ν 0) atTop (𝓝 (besselXi μ 0)) := by
  simp only [(finiteBesselXi_continuousWithinAt_zero hν _).2, besselXi, zero_mul]
  exact tendsto_const_nhds

/-- The right first-derivative convergence at zero in (104), under the
second threshold. This states actual right derivatives throughout. -/
theorem tendsto_derivWithin_finiteBesselXi_zero {ν : ℝ} (hν : 1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ) :
    Tendsto (fun n : ℕ => derivWithin (finiteBesselXi (n + 1) ν) (Ici 0) 0) atTop
      (𝓝 (derivWithin (besselXi μ) (Ici 0) 0)) := by
  have hdiff := uniqueDiffWithinAt_Ici (0 : ℝ)
  simp only [(finiteBesselXi_hasDerivWithinAt_zero hν _).derivWithin hdiff,
    (besselXi_hasDerivWithinAt_zero hν hμ).derivWithin hdiff]
  exact tendsto_const_nhds

/-- The value part of (104) on the closed half-line, combining the
positive-time limit with the finite origin calculation. -/
theorem tendsto_finiteBesselXi_of_nonneg {ν : ℝ} (hν : 0 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => finiteBesselXi (n + 1) ν t) atTop (𝓝 (besselXi μ t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact tendsto_finiteBesselXi_zero hν hμ
  · simpa only [iteratedDeriv_zero] using
      tendsto_iteratedDeriv_finiteBesselXi (by linarith : -1 < ν) hμ 0 ht

/-- The first-derivative part of (104) on the closed half-line. At zero
it uses actual right derivatives, and at positive time these are ordinary derivatives. -/
theorem tendsto_derivWithin_finiteBesselXi_of_nonneg {ν : ℝ} (hν : 1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => derivWithin (finiteBesselXi (n + 1) ν) (Ici 0) t) atTop
      (𝓝 (derivWithin (besselXi μ) (Ici 0) t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact tendsto_derivWithin_finiteBesselXi_zero hν hμ
  · simp only [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    simpa only [iteratedDeriv_one] using
      tendsto_iteratedDeriv_finiteBesselXi (by linarith : -1 < ν) hμ 1 ht

end
end DistinguishedPainleve
