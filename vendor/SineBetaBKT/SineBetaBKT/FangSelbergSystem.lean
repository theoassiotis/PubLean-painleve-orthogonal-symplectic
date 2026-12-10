module

public import SineBetaBKT.FangSelbergDivergence
public import SineBetaBKT.FangSelbergFluxIntegral
public import Mathlib.Analysis.Analytic.Constructions

/-! The actual centered Selberg trace solves Fang's finite system.
All integration-by-parts, collision, and product-integrability obligations
are discharged by the imported checked flux and finite-algebra proofs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Fang
open Selberg

/-- The actual source weight satisfies the centered summed IBP identity,
with no retained integration-by-parts or asymptotic assumption. -/
theorem hasCenteredSelbergIBP {m : ℕ} (hm : 0 < m) : HasCenteredSelbergIBP m :=
  hasCenteredSelbergIBP_of_coordinate_integrals hm
    (fun r x i => integrable_coordinateDivergenceKernel hm r x i)
    (fun r x i => integral_coordinateDivergenceKernel_eq_zero hm r x i)

/-- Fang (52), proved for the actual normalized centered Selberg integral. -/
theorem hasTraceODE_selbergTrace {m : ℕ} (hm : 0 < m) :
    HasTraceODE m ((m : ℝ)+1) 0 (selbergTrace m) :=
  hasTraceODE_selbergTrace_of_ibp hm (hasCenteredSelbergIBP hm)

/-- Real analyticity is inherited from the proved entire complex extension. -/
theorem analyticAt_selbergTrace {m : ℕ} (hm : 0 < m) (r : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun t => selbergTrace m t r) x := by
  have hc : AnalyticAt ℂ (fun z => complexSelbergTrace m z r) (x : ℂ) :=
    analyticOnNhd_complexSelbergTrace hm r (x : ℂ) (Set.mem_univ _)
  have hr : AnalyticAt ℝ (fun z => complexSelbergTrace m z r) (x : ℂ) := hc.restrictScalars
  exact hr.comp (Complex.ofRealCLM.analyticAt x)

/-- A checked exact-type consumer for the source Selberg family: it solves
the finite ODE, has its genuine analytic entrance, and its first coordinate
is the original normalized centered Fourier integral with K₀(0)=1. -/
theorem actual_selbergTrace {m : ℕ} (hm : 0 < m) :
    HasTraceODE m ((m : ℝ)+1) 0 (selbergTrace m) ∧
      HasTraceEntrance m (selbergTrace m) (selbergTrace m 0) ∧
      selbergTrace m 0 0=1 ∧
      (∀ x : ℝ, selbergTrace m x 0=centeredFourier m x) ∧
      (∀ r : ℕ, AnalyticAt ℝ (fun x => selbergTrace m x r) 0) :=
  ⟨hasTraceODE_selbergTrace hm,selbergTrace_right_entrance hm,selbergTrace_zero_zero hm,
    selbergTrace_zero_eq_centeredFourier m,fun r => analyticAt_selbergTrace hm r 0⟩

end SineBetaBKT.Fang
