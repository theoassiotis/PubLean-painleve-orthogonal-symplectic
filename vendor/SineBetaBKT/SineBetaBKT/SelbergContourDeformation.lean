module

public import SineBetaBKT.SelbergContourContinuity
public import SineBetaBKT.SelbergContourDerivative
public import SineBetaBKT.SelbergContourRealAxis
public import SineBetaBKT.SelbergContourBoundsFTC
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue

/-! Differentiating the fixed-cube contour integral and integrating
the coordinate fluxes with zero endpoint terms. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Contour

private theorem hasDerivAt_contourIntegral_of_domination {m : ℕ} (hm : 0 < m)
    {s : ℝ} (hs : s ∈ Ioo 0 1) (x : ℝ) {S : ℝ} (hS : s < S) (hS' : S < 1)
    (hmeas : AEStronglyMeasurable (contourShapeDerivative m s x)
      ((productVolume m).restrict (openUnitCube m)))
    {B : EvenCoordinates m → ℝ}
    (hB : IntegrableOn B (openUnitCube m) (productVolume m))
    (hbound : ∀ᵐ t ∂(productVolume m).restrict (openUnitCube m),
      ∀ a ∈ Ioo 0 S, ‖contourShapeDerivative m a x t‖ ≤ B t) :
    HasDerivAt (fun a => contourIntegral m a x)
      (∫ t in openUnitCube m, contourShapeDerivative m s x t ∂productVolume m) s := by
  have hmem : Ioo 0 S ∈ 𝓝 s := Ioo_mem_nhds hs.1 hS
  have hdiff : ∀ᵐ t ∂(productVolume m).restrict (openUnitCube m), ∀ a ∈ Ioo 0 S,
      HasDerivAt (fun b => contourIntegrand m b x t) (contourShapeDerivative m a x t) a := by
    filter_upwards [ae_restrict_mem (isOpen_openUnitCube m).measurableSet] with t ht a ha
    exact hasDerivAt_contourIntegrand_shape_on_cube hm a x t ⟨ha.1,ha.2.trans hS'⟩ ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hmem
    (Eventually.of_forall (fun a => (measurable_contourIntegrand m a x).aestronglyMeasurable))
    (integrableOn_contourIntegrand hm (Ioo_subset_Icc_self hs) x) hmeas hbound hB hdiff).2

theorem hasDerivAt_contourIntegral {m : ℕ} (hm : 2 ≤ m)
    {s : ℝ} (hs : s ∈ Ioo 0 1) (x : ℝ) :
    HasDerivAt (fun a => contourIntegral m a x)
      (∫ t in openUnitCube m, contourShapeDerivative m s x t ∂productVolume m) s := by
  let S := (1+s)/2
  have hS : s < S := by dsimp [S]; linarith [hs.2]
  have hS' : S < 1 := by dsimp [S]; linarith [hs.2]
  refine hasDerivAt_contourIntegral_of_domination (by omega) hs x hS hS'
    (measurable_contourShapeDerivative m s x).aestronglyMeasurable
    (integrableOn_shapeDerivativeMajorant (by omega) S x) ?_
  filter_upwards [ae_restrict_mem (isOpen_openUnitCube m).measurableSet] with t ht a ha
  exact norm_contourShapeDerivative_le hm ha.1.le ha.2.le hS' x ht

private theorem contourIntegral_one_eq_zeroSide_of_hasDeriv_zero {m : ℕ} (hm : 0 < m) (x : ℝ)
    (hd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun a => contourIntegral m a x) 0 s) :
    contourIntegral m 1 x = contourIntegral m 0 x := by
  obtain ⟨v,hv⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) 1).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv)
  have heq : EqOn (fun a => contourIntegral m a x) (fun _ => v) (Icc 0 1) := by
    apply (show EqOn (fun a => contourIntegral m a x) (fun _ => v) (Ioo 0 1) from hv).of_subset_closure
      (continuousOn_contourIntegral hm x) continuousOn_const Ioo_subset_Icc_self
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  exact (heq (right_mem_Icc.mpr zero_le_one)).trans
    (heq (left_mem_Icc.mpr zero_le_one)).symm

/-- Deform every real coordinate to the unit-height rectangle, with
ordered principal powers on the same fixed parameter cube. -/
theorem contourIntegral_rectangle {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    contourIntegral m 1 x = (normalization m:ℂ) * centeredFourier m x := by
  rw [← contourIntegral_zero (by omega) x]
  apply contourIntegral_one_eq_zeroSide_of_hasDeriv_zero (by omega)
  intro s hs
  simpa only [integral_contourShapeDerivative_eq_zero hm hs x] using
    (hasDerivAt_contourIntegral hm hs x)

end SineBetaBKT.Selberg.Contour
