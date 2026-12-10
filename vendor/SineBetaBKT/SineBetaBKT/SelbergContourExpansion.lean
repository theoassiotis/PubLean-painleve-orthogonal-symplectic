module

public import SineBetaBKT.SelbergContourDeformation
public import SineBetaBKT.SelbergContourCorners
public import SineBetaBKT.SelbergContourRayCellIntegral

/-! The terminal rectangle yields the exact ray contributions and the
decaying connector contribution for the actual centered Selberg integral. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SineBetaBKT.Selberg.Contour

theorem centeredFourier_eq_connector_add_rays {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    (normalization m:ℂ)*centeredFourier m x = connectorIntegral m x +
      ∑ k ∈ Finset.range (2*m+1), ((2*m).choose k:ℂ)*Rays.localRayIntegral m k x := by
  rw [← contourIntegral_rectangle hm]
  exact contourIntegral_one_eq_connector_add_rays (by omega) x
    (fun k hk => integral_canonicalCornerCell_eq m k hk x)

/-- The oscillatory contour decomposition with the actual Selberg profile,
the usual binomial multiplicities, and an error against its power-law
envelope. The rectangle has height one. -/
theorem hasRotatedCornerDecomposition : Corners.HasRotatedCornerDecomposition :=
  hasRotatedCornerDecomposition_of_integral
    (fun _ hm x _ => centeredFourier_eq_connector_add_rays (by omega) x)

/-- The leading oscillatory asymptotic now uses only the real Selberg
and Laguerre mass evaluations. -/
theorem hasForresterEvenLeadingTerm_of_masses
    (hS : Corners.HasClassicalSelbergEvaluation) (hL : Corners.HasLaguerreEndpointMasses) :
    HasForresterEvenLeadingTerm evenProfile :=
  Corners.forresterLeadingTerm_of_selberg_and_corners hS
    (Corners.endpoint_expansion_of_rotated_corners hasRotatedCornerDecomposition hL)

end SineBetaBKT.Selberg.Contour
