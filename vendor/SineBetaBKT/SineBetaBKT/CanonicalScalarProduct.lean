module

public import SineBetaBKT.ItoParameterDifferentiation
public import MatrixBougerol.ContinuousFiniteDriverItoProduct
public import MatrixBougerol.MatrixProcessItoProduct

/-! A scalar-data wrapper for the checked shared-driver Itô product rule. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousFiniteDriverItoProduct MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.MatrixProcessItoProduct

namespace SineBetaBKT.ItoParameterDifferentiation.ScalarData

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

def product (X Y : ScalarData P ℱ) : ScalarData P ℱ where
  state t w := X.state t w * Y.state t w
  drift t w := X.state t w * Y.drift t w + Y.state t w * X.drift t w +
    ∑ j, X.noise j t w * Y.noise j t w
  noise j t w := X.state t w * Y.noise j t w + Y.state t w * X.noise j t w
  state_adapted t := (X.state_adapted t).mul (Y.state_adapted t)
  drift_adapted t := (((X.state_adapted t).mul (Y.drift_adapted t)).add
    ((Y.state_adapted t).mul (X.drift_adapted t))).add
    (Finset.stronglyMeasurable_fun_sum _ fun j _ => (X.noise_adapted j t).mul (Y.noise_adapted j t))
  noise_adapted j t := ((X.state_adapted t).mul (Y.noise_adapted j t)).add
    ((Y.state_adapted t).mul (X.noise_adapted j t))
  state_continuous := (X.state_continuous.and Y.state_continuous).mono fun _ h => h.1.mul h.2
  drift_continuous := by
    filter_upwards [X.state_continuous, Y.state_continuous, X.drift_continuous, Y.drift_continuous,
      ae_all_iff.mpr X.noise_continuous, ae_all_iff.mpr Y.noise_continuous] with w hx hy hd he hk hl
    exact ((hx.mul he).add (hy.mul hd)).add (continuous_finsetSum _ (fun j _ => (hk j).mul (hl j)))
  noise_continuous j := by
    filter_upwards [X.state_continuous, Y.state_continuous, X.noise_continuous j, Y.noise_continuous j]
      with w hx hy hk hl
    exact (hx.mul hl).add (hy.mul hk)

variable [IsProbabilityMeasure P]
variable (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun w => B j t w - B j s w) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun w => B i t w - B i s w) (fun w => B j t w - B j s w) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun w => (B i t w - B i s w, B j t w - B j s w)) inferInstance) (ℱ s) P)

include hcross hjoint in
/-- The product of two actual adapted scalar equations has the canonical
product drift and noise, on one event for all times. -/
theorem product_equation (X Y : ScalarData P ℱ)
    (hX : SatisfiesEquation B hB hBa hind X) (hY : SatisfiesEquation B hB hBa hind Y) :
    SatisfiesEquation B hB hBa hind (X.product Y) := by
  have hD (Z : ScalarData P ℱ) : ∀ᵐ w ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => Z.drift r.toNNReal w) volume s t := by
    filter_upwards [Z.drift_continuous] with w hw s t
    exact (hw.comp continuous_real_toNNReal).intervalIntegrable s t
  have hI := continuous_finite_driver_product_ito B hB ℱ hBa hind hcross hjoint
    X.state Y.state X.drift Y.drift X.state_adapted Y.state_adapted
    X.state_continuous Y.state_continuous (hD X) (hD Y)
    X.noise Y.noise X.noise_adapted Y.noise_adapted X.noise_continuous Y.noise_continuous
    (fun t => hX.mono fun _ hw => hw t) (fun t => hY.mono fun _ hw => hw t)
  have hA (j : Fin 2) : ∀ᵐ w ∂P, ∀ t, (X.product Y).ito B hB hBa hind j t w =
      weightedLocalIto (hB j) ℱ (hBa j) (hind j) X.state (Y.noise j)
        X.state_adapted (Y.noise_adapted j) X.state_continuous (Y.noise_continuous j) t w +
      weightedLocalIto (hB j) ℱ (hBa j) (hind j) Y.state (X.noise j)
        Y.state_adapted (X.noise_adapted j) Y.state_continuous (X.noise_continuous j) t w :=
    continuousLocalIto_add (hB j) ℱ (hBa j) (hind j) _ _
      (fun t => (X.state_adapted t).mul (Y.noise_adapted j t))
      (fun t => (Y.state_adapted t).mul (X.noise_adapted j t))
      ((X.state_continuous.and (Y.noise_continuous j)).mono fun _ h => h.1.mul h.2)
      ((Y.state_continuous.and (X.noise_continuous j)).mono fun _ h => h.1.mul h.2)
  filter_upwards [hI, ae_all_iff.mpr hA] with w hw ha t
  change X.state t w * Y.state t w - X.state 0 w * Y.state 0 w -
    (∫ r in Ioc (0 : ℝ) (t : ℝ), (X.product Y).drift r.toNNReal w) =
    ∑ j, (X.product Y).ito B hB hBa hind j t w
  simp_rw [ha, Finset.sum_add_distrib]
  have he := hw t
  change X.state t w * Y.state t w - X.state 0 w * Y.state 0 w =
    (∫ r in Ioc (0 : ℝ) (t : ℝ), (X.product Y).drift r.toNNReal w) + _ + _ at he
  linarith only [he]

end SineBetaBKT.ItoParameterDifferentiation.ScalarData
