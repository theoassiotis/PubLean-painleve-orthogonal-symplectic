import SymplecticOrthogonal.LaguerreBoundaryStatistics
import SymplecticOrthogonal.BesselOrderedLaw
import ISDE.InverseWishartBoundaryIdentification
import ISDE.InverseWishartFiniteRowTests
import InverseWishart.ReciprocalDensity

/-! The normalized native Laguerre corners converge jointly in elementary
statistics to the quarter-scale Bessel law. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace SymplecticOrthogonal

noncomputable section

/-- Weak convergence of the native scale-two inverse-Laguerre rows
in elementary statistics, with the additional factor of one half. -/
theorem tendsto_inverseLaguerre_elementaryVector (a : ℝ) (ha : -1 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    (m : ℕ) (f : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f (scaledInverseLaguerreElementaryVector m x)
      ∂InverseWishart.inverseLaguerreEigenvalueLaw a (n + 1)) atTop
      (𝓝 (∫ ω, f (fun k => besselElementary (k.val + 1) ω) ∂ν.toMeasure)) := by
  let η : OV.Ensembles.ILParameter := ⟨a, ha⟩
  let r (n : ℕ) := ISDE.nativeInverseLaguerrePositiveRow η (n + 1)
  let μ := ISDE.nativeInverseLaguerrePositiveBoundary η
  let κ := ISDE.nativeInverseWishartBoundaryCoordinates η
  have hκ : IsBesselLaw a κ :=
    ISDE.nativeInverseWishartBoundary_hasDeterminantalPositiveSpectrum η
  have hweak := tendsto_laguerreBoundaryElementaryVector_of_weak r μ
    (ISDE.tendsto_nativeInverseLaguerrePositiveRow_embedUnscaled η) m f
  have hRow (n : ℕ) :
      (∫ x, f (scaledInverseLaguerreElementaryVector m x)
        ∂InverseWishart.inverseLaguerreEigenvalueLaw a (n + 1)) =
        ∫ x : ISDE.WFin (n + 1), f (scaledInverseLaguerreElementaryVector m x.val) ∂(r n).toMeasure := by
    rw [← ISDE.nativeInverseLaguerrePositiveRow_map_val_eq a ha (n + 1)]
    exact integral_map measurable_subtype_coe.aemeasurable
      (f.continuous.comp (continuous_scaledInverseLaguerreElementaryVector m (n + 1))).aestronglyMeasurable
  have hκmap : κ.toMeasure = μ.toMeasure.map ISDE.inverseWishartPositiveState := by
    simp only [κ, μ, ISDE.nativeInverseWishartBoundaryCoordinates, ProbabilityMeasure.toMeasure_map]
  have hposκ : ∀ᵐ ω ∂κ.toMeasure, ∀ j, 0 < besselPoint ω j :=
    ((bessel_orderedLaw a κ ha hκ).1).mono fun _ h => h.2.1
  rw [hκmap] at hposκ
  have hposμ := ae_of_ae_map ISDE.measurable_inverseWishartPositiveState.aemeasurable hposκ
  have hEnd :
      (∫ x, f (laguerreBoundaryElementaryVector m x) ∂μ.toMeasure) =
        ∫ ω, f (fun k => besselElementary (k.val + 1) ω) ∂κ.toMeasure := by
    have hf : Measurable (fun ω => f (fun k : Fin m => besselElementary (k.val + 1) ω)) :=
      f.continuous.measurable.comp (Measurable.of_eval fun i => measurable_besselElementary (i.val + 1))
    rw [hκmap, integral_map ISDE.measurable_inverseWishartPositiveState.aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hposμ, ISDE.ae_exactMass_nativeInverseLaguerrePositiveBoundary η] with x hx hm
    rw [laguerreBoundaryElementaryVector_eq_bessel m x (ISDE.inverseWishartPositiveState x) hm rfl hx]
  have hEnd' := integral_besselElementaryVector_eq_of_map
    (besselPoint_map_eq_of_isBesselLaw ha hκ hν) m f
  rw [hEnd, hEnd'] at hweak
  simp only [hRow]
  unfold scaledInverseLaguerreElementaryVector
  exact hweak

/-- The same joint limit in the ordinary Laguerre variables. Their inverse
coordinates are divided by the rank, without any further factor. -/
theorem tendsto_laguerre_elementaryVector (a : ℝ) (ha : -1 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    (m : ℕ) (f : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f (scaledLaguerreElementaryVector m x)
      ∂InverseWishart.laguerreEigenvalueLaw a (n + 1)) atTop
      (𝓝 (∫ ω, f (fun k => besselElementary (k.val + 1) ω) ∂ν.toMeasure)) := by
  have hRow (n : ℕ) :
      (∫ x, f (scaledInverseLaguerreElementaryVector m x)
        ∂InverseWishart.inverseLaguerreEigenvalueLaw a (n + 1)) =
        ∫ x, f (scaledLaguerreElementaryVector m x)
          ∂InverseWishart.laguerreEigenvalueLaw a (n + 1) := by
    have hf : Continuous (fun x : Fin (n + 1) → ℝ => f (scaledInverseLaguerreElementaryVector m x)) :=
      f.continuous.comp (continuous_scaledInverseLaguerreElementaryVector m (n + 1))
    rw [← InverseWishart.laguerreEigenvalueLaw_map_reciprocalReverse a (Nat.succ_pos n),
      integral_map (InverseWishart.measurable_reciprocalReverse (n + 1) 2).aemeasurable
        hf.aestronglyMeasurable]
    simp only [scaledInverseLaguerreElementaryVector_reciprocalReverse]
  simpa only [hRow] using tendsto_inverseLaguerre_elementaryVector a ha hν m f

/-- Transport the finite unnormalized elementary moment in Proposition 1.4
from the native inverse-Laguerre row to the ordinary Laguerre row. -/
theorem integral_inverseLaguerre_elementaryMoment_half_eq_laguerre {m N : ℕ}
    (a : ℝ) (hN : 0 < N) (h : Fin m → ℕ) :
    (∫ y, ∏ k, finiteElementary (k.val + 1) (fun j => y j / 2) ^ h k
      ∂InverseWishart.inverseLaguerreEigenvalueLaw a N) =
      ∫ x, elementaryMoment h x ∂InverseWishart.laguerreEigenvalueLaw a N := by
  have hf : Continuous (fun y : Fin N → ℝ =>
      ∏ k, finiteElementary (k.val + 1) (fun j => y j / 2) ^ h k) := by
    unfold finiteElementary
    exact continuous_finsetProd _ fun i _ =>
      (continuous_finsetSum _ fun S _ =>
        continuous_finsetProd _ fun j _ => (continuous_apply j).div_const _).pow _
  rw [← InverseWishart.laguerreEigenvalueLaw_map_reciprocalReverse a hN,
    integral_map (InverseWishart.measurable_reciprocalReverse N 2).aemeasurable
      hf.aestronglyMeasurable]
  simp only [elementaryMoment_half_reciprocalReverse]

end

end SymplecticOrthogonal
