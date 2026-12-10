module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! Transversal and unique local circle crossings for regular inverse-ray germs. -/
open Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- A regular `C¹` arc leaving zero has positive radial velocity on a short
positive interval, and its squared radius is strictly increasing there. -/
theorem exists_strictMonoOn_norm_sq_of_regular_arc
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f v : ℝ → E} (hf : ∀ t, HasDerivAt f (v t) t)
    (h0 : f 0=0) (hv : ContinuousAt v 0) (hne : v 0 ≠ 0) :
    ∃ δ > (0:ℝ),
      (∀ t ∈ Ioo 0 δ, 0 < ⟪f t,v t⟫_ℝ) ∧
      StrictMonoOn (fun t => ‖f t‖^2) (Icc 0 δ) := by
  have hSlope : Tendsto (fun t : ℝ => t⁻¹ • f t) (𝓝[>] (0:ℝ)) (𝓝 (v 0)) := by
    simpa only [zero_add,h0,sub_zero] using (hf 0).tendsto_slope_zero_right
  have hVel : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (v 0)) := hv.tendsto.mono_left nhdsWithin_le_nhds
  have hLim : Tendsto (fun t : ℝ => ⟪t⁻¹ • f t,v t⟫_ℝ) (𝓝[>] (0:ℝ)) (𝓝 (‖v 0‖^2)) := by
    simpa only [real_inner_self_eq_norm_sq] using Filter.Tendsto.inner (𝕜 := ℝ) hSlope hVel
  have hPos : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ), 0 < ⟪f t,v t⟫_ℝ := by
    filter_upwards [hLim.eventually (Ioi_mem_nhds (sq_pos_of_pos (norm_pos_iff.mpr hne))),
      self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht htpos
    change 0 < t at htpos
    change 0 < ⟪t⁻¹ • f t,v t⟫_ℝ at ht
    rw [real_inner_smul_left] at ht
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr htpos)).mp ht
  obtain ⟨ε,hε,hεP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hPos)
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hBound (t : ℝ) (ht : t ∈ Ioo 0 δ) : 0 < ⟪f t,v t⟫_ℝ := by
    apply hεP
    · rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
      dsimp [δ] at ht
      linarith [ht.2]
    · exact ht.1
  refine ⟨δ,hδ,hBound,?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 δ)
  · exact ((continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).norm.pow 2).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hf t).norm_sq.deriv]
    exact mul_pos (by norm_num) (hBound t ht)

/-- Consequently a regular local arc meets each sufficiently small circle
at most once on the chosen positive parameter interval. -/
theorem exists_unique_norm_crossing_interval
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f v : ℝ → E} (hf : ∀ t, HasDerivAt f (v t) t)
    (h0 : f 0=0) (hv : ContinuousAt v 0) (hne : v 0 ≠ 0) :
    ∃ δ > (0:ℝ), ∀ x ∈ Icc 0 δ, ∀ y ∈ Icc 0 δ, ‖f x‖=‖f y‖ → x=y := by
  obtain ⟨δ,hδ,_,hMono⟩ := exists_strictMonoOn_norm_sq_of_regular_arc hf h0 hv hne
  refine ⟨δ,hδ,fun x hx y hy hEq => hMono.injOn hx hy ?_⟩
  rw [hEq]

end PainleveOrthogonalSymplectic
