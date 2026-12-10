import SymplecticOrthogonal.JacobiHankelExpansion
import SymplecticOrthogonal.JacobiLaguerreDeterminant
import SymplecticOrthogonal.JacobiLaguerreSigma
import DistinguishedPainleve.Section2LaguerreCompatibility
import PainleveOrthogonalSymplectic.JacobiDegeneration
import PainleveOrthogonalSymplectic.SigmaReconstruction

/-! Equation (20) in the full Jacobi parameter range. The adapter uses `SymplecticOrthogonal.jacobi_painleveV`. Its positive-shape condition enters at the empty Hankel insertion, whose threshold is `-1 < a`. The deformed Laguerre equation is `DistinguishedPainleve.proposition2_3`. 




-/

open Filter Matrix MeasureTheory Set

namespace PainleveOrthogonalSymplectic

open SymplecticOrthogonal

noncomputable section

private theorem jacobiHankel_eq_deformedLaguerreHankel {N : ℕ} (hN : 0 < N) (a : ℝ)
    {b t : ℝ} (hb : -1 < b) (ht : 0 < t) :
    jacobiShiftedHankel N a b t (fun _ => 0) =
      (t ^ ((N : ℝ) * (a + (N : ℝ))) * Real.exp (-(N : ℝ) * t)) *
        DistinguishedPainleve.deformedLaguerreHankel N b (-a - b - 2 * (N : ℝ)) t := by
  let tilt := -a - b - 2 * (N : ℝ)
  have hI (k : ℕ) : IntegrableOn (fun y => y ^ k * jacobiLaguerreWeight N a b t y)
      (Ioi (0 : ℝ)) :=
    DistinguishedPainleve.integrableOn_deformedLaguerreWeight_monomial k (tilt := tilt) hb ht
  rw [jacobiHankel_eq_laguerreGram hN a b ht hI]
  congr 1
  unfold positiveMonomialGram DistinguishedPainleve.deformedLaguerreHankel
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  unfold jacobiLaguerreWeight
  ring

/-- Equation (20), in unscaled Jacobi time and in the full Jacobi range. -/
theorem jacobi_painleveV (N : ℕ) (a b t : ℝ) (hN : 0 < N)
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    (t * iteratedDeriv 2 (jacobiSigma N a b) t) ^ 2 =
      jacobiSigmaRhs (N : ℝ) a b t (jacobiSigma N a b t) (deriv (jacobiSigma N a b) t) := by
  let n : ℝ := N
  let tilt := -a - b - 2 * n
  let F (u : ℝ) := ∫ x, Real.exp (-u * finitePowerSum 1 x) ∂jacobiLaw N a b
  let D := DistinguishedPainleve.deformedLaguerreHankel N b tilt
  let H := DistinguishedPainleve.deformedLaguerreSigma N b tilt
  let Z := jacobiShiftedHankel N a b 0 (fun _ => 0)
  let m : Fin 0 → ℕ := fun _ => 0
  have hWeight : (insertionWeight m : ℝ) - 1 < a := by
    simpa only [insertionWeight, Fin.sum_univ_zero, Nat.cast_zero, zero_sub] using
      ha
  have h4 := proposition4_1 N 0 a b m hN hb hWeight
  have hZ : 0 < Z := h4.1
  have hTransform (u : ℝ) (hu : 0 < u) :
      F u = u ^ (n * (a + n)) * Real.exp (-n * u) * D u / Z := by
    have h := (h4.2 u hu.le).2
    simp only [Fin.prod_univ_zero, mul_one, jacobiMixedHankel_empty] at h
    change F u = jacobiShiftedHankel N a b u (fun _ => 0) / Z at h
    rw [h, jacobiHankel_eq_deformedLaguerreHankel hN a hb hu]
  have hD (u : ℝ) (hu : 0 < u) : 0 < D u :=
    DistinguishedPainleve.deformedLaguerreHankel_pos N hb hu
  have hd : ContDiffOn ℝ 2 D (Ioi 0) :=
    (DistinguishedPainleve.contDiffOn_deformedLaguerreHankel_shift N b tilt hb).of_le (by simp)
  have hDiffD (u : ℝ) (hu : 0 < u) : DifferentiableAt ℝ D u :=
    (hd.contDiffAt (Ioi_mem_nhds hu)).differentiableAt (by norm_num)
  have hLog : ContDiffOn ℝ 2 (fun u => Real.log (D u)) (Ioi 0) :=
    hd.log (fun u hu => (hD u hu).ne')
  have hH : ContDiffOn ℝ 1 H (Ioi 0) :=
    contDiff_id.contDiffOn.mul (hLog.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num))
  have hHDiff (u : ℝ) (hu : 0 < u) : DifferentiableAt ℝ H u :=
    (hH.contDiffAt (Ioi_mem_nhds hu)).differentiableAt (by norm_num)
  have hShift (u : ℝ) (hu : 0 < u) :
      jacobiSigma N a b u = H u + n * (a + n) - n * u :=
    sigma_eq_shift_of_laplace_transform hZ hD hDiffD hTransform hu
  have hEq := DistinguishedPainleve.proposition2_3 N b tilt t hN hb ht
  exact jacobiSigma_eq_of_laguerreSigmaShift ht hShift hHDiff hEq

/-- The full-range Jacobi sigma-PV input to the hard-edge degeneration. -/
theorem jacobiPainleveVAllRange : JacobiPainleveVAllRange :=
  jacobi_painleveV

/-- Equation (9) for the shifted inverse Bessel statistic, by the Jacobi limit
in Section 6. The RH coefficient identification is a separate step. -/
theorem besselLimitSigma_equation {a : ℝ} (ha : -1 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) :
    SigmaIIIEquation a (besselLimitSigma ν) :=
  besselLimitSigma_equation_of_jacobi jacobiPainleveVAllRange ha
    (show -1 < (0 : ℝ) by norm_num) hν

/-- Equation (19) on the full Jacobi shape range. In particular the integral
at zero exists even when the unscaled inverse first mean is infinite. -/
theorem jacobiUnscaledLaplace_eq_sigmaTau (N : ℕ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => jacobiSigma N a b u / u) volume 0 t ∧
      sigmaTau (jacobiSigma N a b) t = laplace (jacobiLaw N a b) (finitePowerSum 1) t := by
  let _ : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  rcases ht.eq_or_lt with he | hp
  · subst t
    simp [sigmaTau, sigmaIntegral, laplace, measureReal_def]
  have hnonneg : 0 ≤ᵐ[jacobiLaw N a b] finitePowerSum 1 := by
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
    exact nonneg_finitePowerSum 1 x fun j => (hx.2 j).le
  exact laplace_reconstruct_from_sigma (measurable_finitePowerSum N 1) hnonneg hp

end
end PainleveOrthogonalSymplectic
