module

public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Order.DenselyOrdered

/-!
Passage from full one-sided real-axis limits to continuous extensions on the
closed upper and lower half-planes, away from the unassigned origin.
-/

open Filter Set
open scoped Topology

public section

namespace PainleveOrthogonalSymplectic

private def openRealSide (upper : Bool) : Set ℂ :=
  if upper then {z | 0 < z.im} else {z | z.im < 0}

private def closedRealSide (upper : Bool) : Set ℂ :=
  if upper then {z | 0 ≤ z.im} else {z | z.im ≤ 0}

private theorem closure_openRealSide (upper : Bool) :
    closure (openRealSide upper) = closedRealSide upper := by
  cases upper
  · change closure (Complex.im ⁻¹' Iio 0) = Complex.im ⁻¹' Iic 0
    rw [Complex.closure_preimage_im, closure_Iio]
  · change closure (Complex.im ⁻¹' Ioi 0) = Complex.im ⁻¹' Ici 0
    rw [Complex.closure_preimage_im, closure_Ioi]

/-- The closure of the open upper half-plane is the closed upper half-plane. -/
theorem closure_open_upperHalfPlane :
    closure {z : ℂ | 0 < z.im} = {z : ℂ | 0 ≤ z.im} :=
  closure_openRealSide true

/-- The closure of the open lower half-plane is the closed lower half-plane. -/
theorem closure_open_lowerHalfPlane :
    closure {z : ℂ | z.im < 0} = {z : ℂ | z.im ≤ 0} :=
  closure_openRealSide false

theorem nhdsWithin_upper_real_neBot (x : ℝ) :
    (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [closure_open_upperHalfPlane]
  simp

theorem nhdsWithin_lower_real_neBot (x : ℝ) :
    (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [closure_open_lowerHalfPlane]
  simp

private theorem tendsto_vertical_at_real (x : ℝ) {l : Filter ℝ}
    (h : Tendsto id l (𝓝 (0 : ℝ))) :
    Tendsto (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) l (𝓝 (x : ℂ)) := by
  have hcont : Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  simpa only [Function.comp_def, id_eq, Complex.ofReal_zero, zero_mul, add_zero] using
    (hcont.continuousAt (x := (0 : ℝ))).tendsto.comp h

/-- Vertical approach from above along the full upper-side trace filter. -/
theorem tendsto_vertical_upper_real (x : ℝ) :
    Tendsto (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_vertical_at_real x (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
  simpa [Complex.mul_im] using hy

/-- Vertical approach from below along the full lower-side trace filter. -/
theorem tendsto_vertical_lower_real (x : ℝ) :
    Tendsto (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (𝓝[<] (0 : ℝ))
      (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_vertical_at_real x (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with y hy
  simpa [Complex.mul_im] using hy

/-- Assign the real-axis trace to a complex function. -/
@[expose] noncomputable def rhRealTraceExtension {Y : Type*} (f : ℂ → Y) (bnd : ℝ → Y) (z : ℂ) : Y :=
  if z.im = 0 then bnd z.re else f z

@[simp] theorem rhRealTraceExtension_ofReal {Y : Type*} (f : ℂ → Y) (bnd : ℝ → Y) (x : ℝ) :
    rhRealTraceExtension f bnd (x : ℂ) = bnd x := by
  simp [rhRealTraceExtension]

theorem rhRealTraceExtension_of_im_ne_zero {Y : Type*} (f : ℂ → Y) (bnd : ℝ → Y)
    {z : ℂ} (hz : z.im ≠ 0) :
    rhRealTraceExtension f bnd z = f z := by
  simp [rhRealTraceExtension, hz]

private theorem mem_openRealSide_of_mem_closed_of_im_ne_zero {upper : Bool} {z : ℂ}
    (hz : z ∈ closedRealSide upper) (hi : z.im ≠ 0) : z ∈ openRealSide upper := by
  cases upper
  · exact lt_of_le_of_ne hz hi
  · exact lt_of_le_of_ne hz hi.symm

private theorem continuousOn_rhRealTraceExtension_side {Y : Type*} [TopologicalSpace Y]
    [T3Space Y] (upper : Bool) {f : ℂ → Y} {bnd : ℝ → Y}
    (hf : ContinuousOn f (openRealSide upper))
    (hTrace : ∀ x : ℝ, x ≠ 0 → Tendsto f (𝓝[openRealSide upper] (x : ℂ)) (𝓝 (bnd x))) :
    ContinuousOn (rhRealTraceExtension f bnd) ((closedRealSide upper) ∩ ({0}ᶜ : Set ℂ)) := by
  have hSubset : (closedRealSide upper) ∩ ({0}ᶜ : Set ℂ) ⊆ closure (openRealSide upper) := by
    rw [closure_openRealSide]
    exact inter_subset_left
  have hAtReal (z : ℂ) (hz : z ≠ 0) (hi : z.im = 0) :
      Tendsto f (𝓝[openRealSide upper] z) (𝓝 (bnd z.re)) := by
    have hEq : (z.re : ℂ) = z := by
      simpa only [hi, Complex.ofReal_zero, zero_mul, add_zero] using Complex.re_add_im z
    have hx : z.re ≠ 0 := by
      intro hx
      apply hz
      rw [← hEq, hx, Complex.ofReal_zero]
    rw [← hEq]
    simpa only [Complex.ofReal_re] using hTrace z.re hx
  have hLim :
      ∀ z ∈ (closedRealSide upper) ∩ ({0}ᶜ : Set ℂ),
        ∃ v, Tendsto f (𝓝[openRealSide upper] z) (𝓝 v) := by
    intro z hz
    by_cases hi : z.im = 0
    · exact ⟨_, hAtReal z hz.2 hi⟩
    · exact ⟨_, hf z (mem_openRealSide_of_mem_closed_of_im_ne_zero hz.1 hi)⟩
  apply (continuousOn_extendFrom hSubset hLim).congr
  intro z hz
  by_cases hi : z.im = 0
  · simp only [rhRealTraceExtension, hi, ite_true]
    exact (extendFrom_eq (hSubset hz) (hAtReal z hz.2 hi)).symm
  · rw [rhRealTraceExtension_of_im_ne_zero f bnd hi]
    exact (extendFrom_extends hf z (mem_openRealSide_of_mem_closed_of_im_ne_zero hz.1 hi)).symm

/-- Full pointwise upper traces determine a continuous extension on the closed
upper half-plane away from zero. The trace function is automatically
continuous on the punctured real axis. -/
theorem continuousOn_rhRealTraceExtension_upper {Y : Type*} [TopologicalSpace Y] [T3Space Y]
    {f : ℂ → Y} {bnd : ℝ → Y}
    (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hTrace : ∀ x : ℝ, x ≠ 0 → Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (bnd x))) :
    ContinuousOn (rhRealTraceExtension f bnd) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} :=
  continuousOn_rhRealTraceExtension_side true hf hTrace

/-- Full pointwise lower traces determine a continuous extension on the closed
lower half-plane away from zero. -/
theorem continuousOn_rhRealTraceExtension_lower {Y : Type*} [TopologicalSpace Y] [T3Space Y]
    {f : ℂ → Y} {bnd : ℝ → Y}
    (hf : ContinuousOn f {z : ℂ | z.im < 0})
    (hTrace : ∀ x : ℝ, x ≠ 0 → Tendsto f (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (bnd x))) :
    ContinuousOn (rhRealTraceExtension f bnd) {z : ℂ | z.im ≤ 0 ∧ z ≠ 0} :=
  continuousOn_rhRealTraceExtension_side false hf hTrace

/-- The upper one-sided trace is continuous along the punctured real axis. -/
theorem continuousOn_realTrace_upper {Y : Type*} [TopologicalSpace Y] [T3Space Y]
    {f : ℂ → Y} {bnd : ℝ → Y}
    (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hTrace : ∀ x : ℝ, x ≠ 0 → Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (bnd x))) :
    ContinuousOn bnd ({0}ᶜ : Set ℝ) := by
  have h := (continuousOn_rhRealTraceExtension_upper hf hTrace).comp (s := ({0}ᶜ : Set ℝ))
    Complex.continuous_ofReal.continuousOn (fun x hx =>
      ⟨by simp, Complex.ofReal_ne_zero.mpr (by simpa using hx)⟩)
  simpa only [Function.comp_def, rhRealTraceExtension_ofReal] using h

/-- The lower one-sided trace is continuous along the punctured real axis. -/
theorem continuousOn_realTrace_lower {Y : Type*} [TopologicalSpace Y] [T3Space Y]
    {f : ℂ → Y} {bnd : ℝ → Y}
    (hf : ContinuousOn f {z : ℂ | z.im < 0})
    (hTrace : ∀ x : ℝ, x ≠ 0 → Tendsto f (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (bnd x))) :
    ContinuousOn bnd ({0}ᶜ : Set ℝ) := by
  have h := (continuousOn_rhRealTraceExtension_lower hf hTrace).comp (s := ({0}ᶜ : Set ℝ))
    Complex.continuous_ofReal.continuousOn (fun x hx =>
      ⟨by simp, Complex.ofReal_ne_zero.mpr (by simpa using hx)⟩)
  simpa only [Function.comp_def, rhRealTraceExtension_ofReal] using h

end PainleveOrthogonalSymplectic
