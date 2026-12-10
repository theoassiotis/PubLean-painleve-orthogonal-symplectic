module

public import SineBetaBKT.SelbergContourBoundsIntegrand
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Continuity through the two closed endpoints of the contour
homotopy, with the same integrable majorant throughout. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Contour

theorem re_gap_nonneg {s t u : ℝ} (hs : s ∈ Set.Icc 0 1) : 0 ≤ (gap s t u).re := by
  simp only [gap, Complex.sub_re, contourPoint_re]
  have h : min t u ≤ max t u := (min_le_left t u).trans (le_max_left t u)
  exact sub_nonneg.mpr (add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left (rectangleReal_monotone h) hs.1))

theorem continuousAt_contourPoint_shape (s t : ℝ) :
    ContinuousAt (fun a => contourPoint a t) s :=
  (hasDerivAt_contourPoint_shape s t).continuousAt

theorem continuousAt_contourGapFactor_shape {m : ℕ} (hm : 0 < m)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (t u : ℝ) :
    ContinuousAt (fun a => contourGapFactor m a t u) s := by
  have hg : ContinuousAt (fun a => gap a t u) s :=
    (continuousAt_contourPoint_shape s (max t u)).sub (continuousAt_contourPoint_shape s (min t u))
  have hex : 0 < (differenceExponent m:ℂ).re := by
    simp only [Complex.ofReal_re, differenceExponent]
    positivity
  change ContinuousAt (fun a => gap a t u^(differenceExponent m:ℂ)) s
  have hc : ContinuousAt (fun z : ℂ => z^(differenceExponent m:ℂ)) (gap s t u) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (re_gap_nonneg hs)) hex
  exact ContinuousAt.comp (f := fun a : ℝ => gap a t u) hc hg

theorem continuousAt_contourEndpointFactor_shape (m : ℕ)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Ioo 0 1) :
    ContinuousAt (fun a => contourEndpointFactor m a t) s := by
  obtain ⟨h₀,h₁⟩ := contourEndpoints_slit hs ht
  have hg := continuousAt_contourPoint_shape s t
  exact (hg.cpow continuousAt_const h₀).mul
    ((continuousAt_const.sub hg).cpow continuousAt_const h₁)

theorem continuousAt_contourIntegrand_shape {m : ℕ} (hm : 0 < m)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (x : ℝ) {t : EvenCoordinates m}
    (ht : t ∈ openUnitCube m) :
    ContinuousAt (fun a => contourIntegrand m a x t) s := by
  have hz (j : Fin (2*m)) := continuousAt_contourPoint_shape s (t j)
  have he : ContinuousAt (fun a : ℝ =>
      Complex.exp (Complex.I*(x:ℂ)*((∑ j, contourPoint a (t j))-(m:ℂ)))) s := by
    have hsum : ContinuousAt (fun a => ∑ j, contourPoint a (t j)) s :=
      tendsto_finsetSum _ (fun j _ => (hz j).tendsto)
    exact Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (hsum.sub continuousAt_const))
  have hb (j : Fin (2*m)) := continuousAt_contourEndpointFactor_shape m hs (mem_openUnitCube.mp ht j)
  have hg (p : Fin (2*m) × Fin (2*m)) := continuousAt_contourGapFactor_shape hm hs (t p.1) (t p.2)
  have hv (j : Fin (2*m)) := (hasDerivAt_contourTangent_shape s (t j)).continuousAt
  have hprodB : ContinuousAt (fun a => ∏ j, contourEndpointFactor m a (t j)) s :=
    tendsto_finsetProd _ (fun j _ => (hb j).tendsto)
  have hprodG : ContinuousAt
      (fun a => ∏ p ∈ orderedPairs (2*m), contourGapFactor m a (t p.1) (t p.2)) s :=
    tendsto_finsetProd _ (fun p _ => (hg p).tendsto)
  have hprodV : ContinuousAt (fun a => ∏ j, contourTangent a (t j)) s :=
    tendsto_finsetProd _ (fun j _ => (hv j).tendsto)
  exact ((he.mul hprodB).mul hprodG).mul hprodV

theorem continuousOn_contourIntegral {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ContinuousOn (fun s => contourIntegral m s x) (Set.Icc 0 1) := by
  apply continuousOn_of_dominated (bound := fun t => contourIntegrandBound m x*betaProduct m t)
  · intro s _
    exact (measurable_contourIntegrand m s x).aestronglyMeasurable
  · intro s hs
    filter_upwards [ae_restrict_mem (isOpen_openUnitCube m).measurableSet] with t ht
    exact norm_contourIntegrand_le hm hs x ht
  · exact (integrableOn_betaProduct hm).const_mul _
  · filter_upwards [ae_restrict_mem (isOpen_openUnitCube m).measurableSet] with t ht
    intro s hs
    exact (continuousAt_contourIntegrand_shape hm hs x ht).continuousWithinAt

end SineBetaBKT.Selberg.Contour
