import SymplecticOrthogonal.BesselPortfolio
import SymplecticOrthogonal.LaguerreTodaLimit
import DistinguishedPainleve.Section3BesselLaplaceBounds
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The pinned Laguerre approximation from Distinguished Painlevé supplies
the analytic inputs to Proposition 4.2. The finite Toda identity uses the
singular Laguerre weight with the same time (t/N). -/

open Filter MeasureTheory Set
open scoped Topology

namespace SymplecticOrthogonal

noncomputable section

private theorem laguerreTodaHankel_eq_distinguished (n : ℕ) (a t : ℝ) :
    laguerreTodaHankel n a t = DistinguishedPainleve.singularLaguerreHankel n a t := by
  unfold laguerreTodaHankel DistinguishedPainleve.singularLaguerreHankel
    DistinguishedPainleve.weightedLaguerreHankel
  congr 1
  ext i j
  simp only [Matrix.of_apply, laguerreTodaEntry]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [div_eq_mul_inv]
    ring

private theorem laguerreTodaLaplace_eq_distinguished {n : ℕ} (hn : 0 < n)
    {a t : ℝ} (ha : -1 < a) (ht : 0 ≤ t) :
    laguerreTodaLaplace n a t = DistinguishedPainleve.finiteBesselLaplace n a t := by
  rw [laguerreTodaLaplace, DistinguishedPainleve.finiteBesselLaplace_eq_singularLaguerreHankel hn ha ht,
    DistinguishedPainleve.deformedLaguerreHankel_zero_tilt_eq_normProduct a ha n,
    laguerreTodaHankel_eq_distinguished]

private theorem tendsto_laguerreTodaLaplace_moving {a : ℝ}
    {ν : ProbabilityMeasure InverseWishart.Omega} (ha : -1 < a) (hν : IsBesselLaw a ν)
    {t : ℝ} (ht : 0 < t) (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => laguerreTodaLaplace (n + 1) a (u n)) atTop (𝓝 (besselLaplace ν t)) := by
  have hν' : DistinguishedPainleve.IsBesselInversePointLaw a ν := hν
  have hC := DistinguishedPainleve.tendstoLocallyUniformlyOn_finiteBesselLaplaceComplex ha hν'
  have htC : (t : ℂ) ∈ DistinguishedPainleve.rightHalfPlane := by
    simpa [DistinguishedPainleve.rightHalfPlane] using ht
  have huPos : ∀ᶠ n in atTop, 0 < u n := hu.eventually (Ioi_mem_nhds ht)
  have huC : Tendsto (fun n => (u n : ℂ)) atTop
      (𝓝[DistinguishedPainleve.rightHalfPlane] (t : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.tendsto t).comp hu, ?_⟩
    exact huPos.mono fun _ hn => by simpa [DistinguishedPainleve.rightHalfPlane] using hn
  have h := hC.tendsto_comp
    ((DistinguishedPainleve.analyticOnNhd_besselLaplaceComplex ν _ htC).continuousAt.continuousWithinAt)
    htC huC
  have hR : Tendsto (fun n => DistinguishedPainleve.finiteBesselLaplace (n + 1) a (u n))
      atTop (𝓝 (besselLaplace ν t)) := by
    have hre := (Complex.continuous_re.tendsto _).comp h
    simpa only [Function.comp_def, DistinguishedPainleve.finiteBesselLaplaceComplex_ofReal,
      DistinguishedPainleve.besselLaplaceComplex_ofReal, Complex.ofReal_re,
      ← besselLaplace_eq_distinguished ha hν] using hre
  refine hR.congr' ?_
  exact huPos.mono fun n hn =>
    (laguerreTodaLaplace_eq_distinguished (Nat.succ_pos n) ha hn.le).symm

private theorem tendsto_iteratedDeriv_laguerreTodaLaplace {a : ℝ}
    {ν : ProbabilityMeasure InverseWishart.Omega} (ha : -1 < a) (hν : IsBesselLaw a ν)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => iteratedDeriv m (laguerreTodaLaplace (n + 1) a) t)
      atTop (𝓝 (iteratedDeriv m (besselLaplace ν) t)) := by
  have hν' : DistinguishedPainleve.IsBesselInversePointLaw a ν := hν
  have h := DistinguishedPainleve.tendsto_iteratedDeriv_finiteBesselLaplace ha hν' m ht
  rw [← besselLaplace_eq_distinguished ha hν] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have he : DistinguishedPainleve.finiteBesselLaplace (n + 1) a =ᶠ[𝓝 t]
      laguerreTodaLaplace (n + 1) a := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact (laguerreTodaLaplace_eq_distinguished (Nat.succ_pos n) ha hu.le).symm
  exact (he.iteratedDeriv m).eq_of_nhds

/-- Proposition 4.2 for all three quarter-scale Bessel laws, with the first
two time derivatives taken from the right at zero. -/
theorem proposition4_2 : Proposition4_2 :=
  proposition4_2_of_laguerre_laplace_limits tendsto_laguerreTodaLaplace_moving
    tendsto_iteratedDeriv_laguerreTodaLaplace

end
end SymplecticOrthogonal
