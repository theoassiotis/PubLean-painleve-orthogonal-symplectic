module

public import PainleveOrthogonalSymplectic.RHCircleGluing
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.ExtendFrom
import Mathlib.Tactic.FunProp

/-! Ordinary side traces and isolated vertices for finite-contour reconstruction. -/

open Filter Set
open scoped Asymptotics Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem exists_analyticOnNhd_of_matching_zero_traces
    {f : ℂ → E} {U : Set ℂ} {s : ℂ → ℝ} (hU : IsOpen U) (hs : Continuous s)
    (hDense : Dense {w | s w ≠ 0})
    (hMorera : ∀ F : ℂ → E, ContinuousOn F U →
      (∀ z ∈ U, s z ≠ 0 → DifferentiableAt ℂ F z) → DifferentiableOn ℂ F U)
    (hf : ∀ z ∈ U, s z ≠ 0 → AnalyticAt ℂ f z)
    (hTrace : ∀ z ∈ U, s z = 0 → ∃ A : E,
      Tendsto f (𝓝[{w | 0 < s w}] z) (𝓝 A) ∧
      Tendsto f (𝓝[{w | s w < 0}] z) (𝓝 A)) :
    ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧
      (∀ z ∈ U, s z ≠ 0 → F z = f z) ∧
      ∀ z ∈ U, s z = 0 →
        Tendsto f (𝓝[{w | 0 < s w}] z) (𝓝 (F z)) ∧
        Tendsto f (𝓝[{w | s w < 0}] z) (𝓝 (F z)) := by
  let V : Set ℂ := {w | s w ≠ 0}
  let W := U ∩ V
  have hW : IsOpen W := hU.inter (isOpen_ne_fun hs continuous_const)
  have hFilters (z : ℂ) (hz : z ∈ U) : 𝓝[W] z = 𝓝[V] z :=
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hU.mem_nhds hz))
  have hClosure : U ⊆ closure W := by
    intro z hz
    rw [mem_closure_iff_nhdsWithin_neBot, hFilters z hz]
    exact mem_closure_iff_nhdsWithin_neBot.mp (hDense z)
  have hUnion : {w | 0 < s w} ∪ {w | s w < 0} = V := by
    ext w
    change (0 < s w ∨ s w < 0) ↔ s w ≠ 0
    exact or_comm.trans ne_iff_lt_or_gt.symm
  have hLimit (z : ℂ) (hz : z ∈ U) (A : E)
      (hP : Tendsto f (𝓝[{w | 0 < s w}] z) (𝓝 A))
      (hN : Tendsto f (𝓝[{w | s w < 0}] z) (𝓝 A)) :
      Tendsto f (𝓝[W] z) (𝓝 A) := by
    rw [hFilters z hz, ← hUnion, nhdsWithin_union, tendsto_sup]
    exact ⟨hP, hN⟩
  have hLim (z : ℂ) (hz : z ∈ U) : ∃ A, Tendsto f (𝓝[W] z) (𝓝 A) := by
    by_cases he : s z = 0
    · obtain ⟨A, hP, hN⟩ := hTrace z hz he
      exact ⟨A, hLimit z hz A hP hN⟩
    · exact ⟨f z, (hf z hz he).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  let F := extendFrom W f
  have hFc : ContinuousOn F U := continuousOn_extendFrom hClosure hLim
  have hEq (z : ℂ) (hz : z ∈ U) (hne : s z ≠ 0) : F z = f z :=
    extendFrom_eq (hClosure hz) ((hf z hz hne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨F, ?_, hEq, ?_⟩
  · apply (hMorera F hFc ?_).analyticOnNhd hU
    intro z hz hne
    apply (hf z hz hne).differentiableAt.congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds (show z ∈ W from ⟨hz, hne⟩)] with w hw
    exact hEq w hw.1 hw.2
  · intro z hz he
    obtain ⟨A, hP, hN⟩ := hTrace z hz he
    have hA : F z = A := extendFrom_eq (hClosure hz) (hLimit z hz A hP hN)
    rw [hA]
    exact ⟨hP, hN⟩

/-- A continuous function holomorphic off a circle of arbitrary center is
holomorphic across the circle. -/
theorem differentiableOn_of_continuousOn_off_centered_circle
    {f : ℂ → E} {U : Set ℂ} {p : ℂ} {r : ℝ} (hr : 0 < r) (hU : IsOpen U)
    (hc : ContinuousOn f U)
    (hf : ∀ z ∈ U, ‖z - p‖ ≠ r → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  let T : ℂ → ℂ := fun z => z + p
  let S : ℂ → ℂ := fun z => z - p
  have hT : Differentiable ℂ T := differentiable_id.add_const p
  have hS : Differentiable ℂ S := differentiable_id.sub_const p
  have hOpen : IsOpen (T ⁻¹' U) := hU.preimage hT.continuous
  have hF : DifferentiableOn ℂ (f ∘ T) (T ⁻¹' U) :=
    differentiableOn_of_continuousOn_off_sphere hr hOpen
      (hc.comp hT.continuous.continuousOn (fun _ hz => hz)) (by
        intro z hz hn
        exact (hf (T z) hz (by simpa [T] using hn)).comp z (hT z))
  intro z hz
  have hTS (w : ℂ) : T (S w) = w := sub_add_cancel w p
  have hPoint : S z ∈ T ⁻¹' U := by simpa [hTS, mem_preimage] using hz
  have hD := (hF.differentiableAt (hOpen.mem_nhds hPoint)).comp z (hS z)
  exact (by simpa [Function.comp_def, hTS] using hD : DifferentiableAt ℂ f z).differentiableWithinAt

/-- Common full one-sided limits give a holomorphic extension across an
arbitrary positive-radius circle. -/
theorem exists_analyticOnNhd_of_matching_circle_traces
    {f : ℂ → E} {U : Set ℂ} {p : ℂ} {r : ℝ} (hr : 0 < r) (hU : IsOpen U)
    (hf : ∀ z ∈ U, ‖z - p‖ ≠ r → AnalyticAt ℂ f z)
    (hTrace : ∀ z ∈ U, ‖z - p‖ = r → ∃ A : E,
      Tendsto f (𝓝[{w | r < ‖w - p‖}] z) (𝓝 A) ∧
      Tendsto f (𝓝[{w | ‖w - p‖ < r}] z) (𝓝 A)) :
    ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧
      (∀ z ∈ U, ‖z - p‖ ≠ r → F z = f z) ∧
      ∀ z ∈ U, ‖z - p‖ = r →
        Tendsto f (𝓝[{w | r < ‖w - p‖}] z) (𝓝 (F z)) ∧
        Tendsto f (𝓝[{w | ‖w - p‖ < r}] z) (𝓝 (F z)) := by
  have hDense : Dense {w : ℂ | ‖w - p‖ - r ≠ 0} := by
    have hSet : {w : ℂ | ‖w - p‖ - r ≠ 0} = (Metric.sphere p r)ᶜ := by
      ext w
      simp [sub_ne_zero]
    exact hSet ▸ interior_eq_empty_iff_dense_compl.mp (interior_sphere p hr.ne')
  simpa only [sub_ne_zero, sub_eq_zero, sub_pos, sub_neg] using
    exists_analyticOnNhd_of_matching_zero_traces (s := fun w => ‖w - p‖ - r)
    hU (by fun_prop) hDense
    (fun F hc hd => differentiableOn_of_continuousOn_off_centered_circle hr hU hc
      (fun z hz hn => hd z hz (sub_ne_zero.mpr hn)))
    (fun z hz hn => hf z hz (sub_ne_zero.mp hn))
    (by simpa only [sub_eq_zero, sub_pos, sub_neg] using hTrace)

/-- Common full one-sided limits give a holomorphic extension across the
real-affine line parametrized by `p + d * t`. -/
theorem exists_analyticOnNhd_of_matching_affine_line_traces
    {f : ℂ → E} {U : Set ℂ} {p d : ℂ} (hd : d ≠ 0) (hU : IsOpen U)
    (hf : ∀ z ∈ U, ((z - p) / d).im ≠ 0 → AnalyticAt ℂ f z)
    (hTrace : ∀ z ∈ U, ((z - p) / d).im = 0 → ∃ A : E,
      Tendsto f (𝓝[{w | 0 < ((w - p) / d).im}] z) (𝓝 A) ∧
      Tendsto f (𝓝[{w | ((w - p) / d).im < 0}] z) (𝓝 A)) :
    ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧
      (∀ z ∈ U, ((z - p) / d).im ≠ 0 → F z = f z) ∧
      ∀ z ∈ U, ((z - p) / d).im = 0 →
        Tendsto f (𝓝[{w | 0 < ((w - p) / d).im}] z) (𝓝 (F z)) ∧
        Tendsto f (𝓝[{w | ((w - p) / d).im < 0}] z) (𝓝 (F z)) := by
  have hDense : Dense {w : ℂ | ((w - p) / d).im ≠ 0} := by
    have hMap : IsOpenMap (fun w : ℂ => ((w - p) / d).im) :=
      Complex.isOpenMap_im.comp (by
        simpa only [Function.comp_def, Homeomorph.coe_mulRight₀, div_eq_mul_inv]
          using ((Homeomorph.mulRight₀ d⁻¹ (inv_ne_zero hd)).isOpenMap.comp
            (isOpenMap_sub_right p)))
    exact (dense_compl_singleton (0 : ℝ)).preimage hMap
  exact exists_analyticOnNhd_of_matching_zero_traces hU (by fun_prop) hDense
    (fun F hc hF => differentiableOn_of_continuousOn_off_affine_line hU hc p d hd hF) hf hTrace

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- If a function is continuous on an open set, a finite limit along a
dense restriction holds along the whole open set. The limit point need
not belong to the open set. -/
theorem tendsto_nhdsWithin_of_dense_restriction {F : ℂ → E} {S U : Set ℂ}
    {p : ℂ} {A : E} (hS : Dense S) (hU : IsOpen U) (hF : ContinuousOn F U)
    (hLimit : Tendsto F (𝓝[S] p) (𝓝 A)) :
    Tendsto F (𝓝[U] p) (𝓝 A) := by
  rw [Metric.tendsto_nhds] at hLimit ⊢
  intro ε hε
  obtain ⟨W, ⟨hpW, hW⟩, hBound⟩ :=
    (nhdsWithin_basis_open p S).eventually_iff.mp (hLimit (ε / 2) (half_pos hε))
  have hMemW : W ∈ 𝓝[U] p := mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hpW)
  filter_upwards [hMemW, self_mem_nhdsWithin] with z hzW hzU
  have hzcl : z ∈ closure ((W ∩ U) ∩ S) :=
    hS.open_subset_closure_inter (hW.inter hU) ⟨hzW, hzU⟩
  have hDist : ContinuousAt (fun w => dist (F w) A) z :=
    ((hF z hzU).continuousAt (hU.mem_nhds hzU)).dist continuousAt_const
  have hle : dist (F z) A ≤ ε / 2 :=
    ContinuousWithinAt.closure_le hzcl hDist.continuousWithinAt continuousWithinAt_const
      (fun w hw => (hBound ⟨hw.1.1, hw.2⟩).le)
  exact hle.trans_lt (half_lt_self hε)

omit [CompleteSpace E] in
private theorem isLittleO_sub_self_inv_of_tendsto_smul_zero {f : ℂ → E} {p : ℂ}
    (h : Tendsto (fun z => (z - p) • f z) (𝓝[≠] p) (𝓝 0)) :
    (fun z => f z - f p) =o[𝓝[≠] p] fun z => (z - p)⁻¹ := by
  have hc : Tendsto (fun z => (z - p) • f p) (𝓝[≠] p) (𝓝 0) := by
    have ht : ContinuousAt (fun z : ℂ => (z - p) • f p) p := by fun_prop
    simpa only [sub_self, zero_smul] using ht.continuousWithinAt.tendsto
  have hg : (fun z => (z - p) • (f z - f p)) =o[𝓝[≠] p] (fun _ => (1 : ℂ)) := by
    apply (Asymptotics.isLittleO_one_iff ℂ).mpr
    simpa only [smul_sub, sub_zero] using h.sub hc
  refine ((Asymptotics.isBigO_refl (fun z : ℂ => (z - p)⁻¹) (𝓝[≠] p)).smul_isLittleO hg).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hz), one_smul]
  · exact Filter.Eventually.of_forall fun z => smul_eq_mul _ _ |>.trans (mul_one _)

/-- Isolated vertices are removable if multiplying by the distance coordinate
makes the punctured limit zero. The extension changes values only at the
specified finite set. -/
theorem exists_analyticOnNhd_of_removable_vertices
    {f : ℂ → E} {U P : Set ℂ} (hU : IsOpen U) (hP : P.Finite)
    (hf : AnalyticOnNhd ℂ f (U \ P))
    (hVertex : ∀ p ∈ U ∩ P,
      Tendsto (fun z => (z - p) • f z) (𝓝[≠] p) (𝓝 0)) :
    ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧ EqOn F f (U \ P) := by
  classical
  let F := fun z : ℂ => if z ∈ P then limUnder (𝓝[≠] z) f else f z
  have hEq : EqOn F f (U \ P) := fun _ hz => ite_eq_right hz.2
  refine ⟨F, ?_, hEq⟩
  intro z hz
  by_cases hzP : z ∈ P
  · let V := U \ (P \ {z})
    have hV : IsOpen V := hU.sdiff (hP.sdiff.isClosed)
    have hzV : z ∈ V := ⟨hz, fun h => h.2 rfl⟩
    have hSub : V \ {z} ⊆ U \ P := by
      intro w hw
      exact ⟨hw.1.1, fun h => hw.1.2 ⟨h, hw.2⟩⟩
    have hD := Complex.differentiableOn_update_limUnder_of_isLittleO
      (hV.mem_nhds hzV) (hf.differentiableOn.mono hSub)
      (isLittleO_sub_self_inv_of_tendsto_smul_zero (hVertex z ⟨hz, hzP⟩))
    apply ((hD.analyticOnNhd hV) z hzV).congr
    filter_upwards [hV.mem_nhds hzV] with w hw
    by_cases h : w = z
    · subst w
      simp [F, hzP]
    · have hwP : w ∉ P := fun hP => hw.2 ⟨hP, h⟩
      simp [F, hwP, Function.update_of_ne h]
  · apply (hf z ⟨hz, hzP⟩).congr
    filter_upwards [(hU.sdiff hP.isClosed).mem_nhds (show z ∈ U \ P from ⟨hz, hzP⟩)]
      with w hw
    exact (hEq hw).symm

omit [CompleteSpace E] in
/-- Local holomorphic extensions of a function on a dense set patch to a
single holomorphic extension on the open set covered by their neighborhoods. -/
theorem exists_analyticOnNhd_of_local_dense_extensions {f : ℂ → E} {U D : Set ℂ}
    (hD : Dense D)
    (hLocal : ∀ z ∈ U, ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧
      ∃ G : ℂ → E, AnalyticOnNhd ℂ G W ∧ EqOn G f (W ∩ D)) :
    ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧ EqOn F f (U ∩ D) := by
  let F := extendFrom D f
  have hAgree (W : Set ℂ) (hW : IsOpen W) (G : ℂ → E)
      (hG : AnalyticOnNhd ℂ G W) (hEq : EqOn G f (W ∩ D)) :
      EqOn F G W := by
    intro z hz
    apply extendFrom_eq (hD z)
    apply ((hG z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hz),
      self_mem_nhdsWithin] with w hwW hwD
    exact hEq ⟨hwW, hwD⟩
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    obtain ⟨W, hW, hzW, G, hG, hEq⟩ := hLocal z hz
    refine (hG z hzW).congr ?_
    filter_upwards [hW.mem_nhds hzW] with w hw
    exact (hAgree W hW G hG hEq hw).symm
  · intro z hz
    obtain ⟨W, hW, hzW, G, hG, hEq⟩ := hLocal z hz.1
    exact (hAgree W hW G hG hEq hzW).trans (hEq ⟨hzW, hz.2⟩)

/-- Local holomorphic extensions away from finitely many vertices and
sub-pole growth at each vertex suffice for a global entire extension. Growth
is checked on the dense contour complement, where the input function lives. -/
theorem exists_entire_of_local_dense_extensions {f : ℂ → E} {D P : Set ℂ}
    (hD : Dense D) (hP : P.Finite) (hDP : D ⊆ Pᶜ)
    (hLocal : ∀ z ∈ Pᶜ, ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧
      ∃ G : ℂ → E, AnalyticOnNhd ℂ G W ∧ EqOn G f (W ∩ D))
    (hVertex : ∀ p ∈ P, Tendsto (fun z => (z - p) • f z) (𝓝[D] p) (𝓝 0)) :
    ∃ F : ℂ → E, AnalyticOnNhd ℂ F univ ∧ EqOn F f D := by
  obtain ⟨g, hg, hEq⟩ := exists_analyticOnNhd_of_local_dense_extensions hD hLocal
  have hV (p : ℂ) (hp : p ∈ P) : Tendsto (fun z => (z - p) • g z) (𝓝[≠] p) (𝓝 0) := by
    have hG : ContinuousOn (fun z => (z - p) • g z) Pᶜ :=
      ((continuous_id.sub continuous_const).continuousOn).smul hg.continuousOn
    have hLimit : Tendsto (fun z => (z - p) • g z) (𝓝[D] p) (𝓝 0) := by
      apply (hVertex p hp).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hEq (show z ∈ Pᶜ ∩ D from ⟨hDP hz, hz⟩)]
    have hDeq : 𝓝[Pᶜ] p = 𝓝[≠] p := by
      have hOpen : IsOpen (P \ {p})ᶜ := hP.sdiff.isClosed.isOpen_compl
      have hMem : (P \ {p})ᶜ ∈ 𝓝 p := hOpen.mem_nhds (by simp)
      have hSet : Pᶜ = (P \ {p})ᶜ ∩ {p}ᶜ := by
        ext z
        simp only [mem_compl_iff, mem_inter_iff, Set.mem_sdiff, mem_singleton_iff]
        aesop
      rw [hSet, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hMem)]
    rw [← hDeq]
    exact tendsto_nhdsWithin_of_dense_restriction hD hP.isClosed.isOpen_compl hG hLimit
  obtain ⟨F, hF, hFg⟩ := exists_analyticOnNhd_of_removable_vertices isOpen_univ hP
    (fun z hz => hg z hz.2) (fun p hp => hV p hp.2)
  exact ⟨F, hF, fun z hz => (hFg ⟨mem_univ z, hDP hz⟩).trans (hEq ⟨hDP hz, hz⟩)⟩

/-- Liouville uniqueness from local contour removal, sub-pole vertex growth
and a prescribed limit at infinity on the dense contour complement. Apply to
the difference of an RH solution and its proposed Cauchy representation. -/
theorem eqOn_const_of_local_dense_extensions {f : ℂ → E} {D P : Set ℂ} {A : E}
    (hD : Dense D) (hP : P.Finite) (hDP : D ⊆ Pᶜ)
    (hLocal : ∀ z ∈ Pᶜ, ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧
      ∃ G : ℂ → E, AnalyticOnNhd ℂ G W ∧ EqOn G f (W ∩ D))
    (hVertex : ∀ p ∈ P, Tendsto (fun z => (z - p) • f z) (𝓝[D] p) (𝓝 0))
    (hInfinity : Tendsto f (cocompact ℂ ⊓ 𝓟 D) (𝓝 A)) :
    EqOn f (fun _ => A) D := by
  obtain ⟨F, hF, hEq⟩ := exists_entire_of_local_dense_extensions hD hP hDP hLocal hVertex
  have hDiff : Differentiable ℂ F := fun z => (hF z trivial).differentiableAt
  have hLim : Tendsto F (cocompact ℂ ⊓ 𝓟 D) (𝓝 A) := by
    apply hInfinity.congr'
    filter_upwards [show D ∈ cocompact ℂ ⊓ 𝓟 D from
      mem_inf_of_right (mem_principal_self D)]
      with z hz
    exact (hEq hz).symm
  have hConst := hDiff.eq_const_of_tendsto_cocompact
    (tendsto_cocompact_of_dense_restriction hD hDiff.continuous hLim)
  intro z hz
  rw [← hEq hz, hConst]
  rfl

end PainleveOrthogonalSymplectic
