import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyVertexGrowth

/-! Full ordinary circle traces of the literal six-piece Cauchy transform. -/

open Complex Filter MeasureTheory Metric Set
open scoped Topology Matrix Matrix.Norms.Operator

namespace PainleveOrthogonalSymplectic.JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

local notation "ErrL2" => FiniteErrorContourL2 (Fin 2) Piece P.length
local notation "Chart" => AddCircle (2 * Real.pi)
local notation "μC" => (@AddCircle.haarAddCircle (2 * Real.pi) _)

include P in
/-- The translated scalar circle chart has full side limits with the
clockwise exterior-minus-interior jump. -/
theorem circleValue_traces_of_local_analytic (j : Fin 2) (f : CircleL2 (2 * Real.pi))
    {p : ℂ} (hp : ‖p - center j‖ = r) {g H : ℂ → ℂ}
    (hRep : f =ᵐ[μC] fun x : Chart => g (circleRadialPoint r x))
    (hH : AnalyticAt ℂ H (p - center j))
    (hEq : g =ᶠ[𝓝[sphere 0 r] (p - center j)] H) :
    ∃ Cout Cin : ℂ,
      Tendsto (circleValue r j f) (𝓝[{z : ℂ | r < ‖z - center j‖}] p) (𝓝 Cout) ∧
      Tendsto (circleValue r j f) (𝓝[{z : ℂ | ‖z - center j‖ < r}] p) (𝓝 Cin) ∧
      Cout - Cin = g (p - center j) := by
  have hr := P.upper.radius_pos
  obtain ⟨u, l, hu, hl, hJ⟩ := clockwiseCircleTransform_ordinary_traces_of_local_analytic
    hr hp (circleIntegrable_of_ae_circleDensity hr f hRep) hH hEq
  let d := center j
  have hC : Continuous (fun z : ℂ => z - d) := continuous_id.sub continuous_const
  have hMap (S : Set ℂ) : Tendsto (fun z => z - d) (𝓝[(fun z => z - d) ⁻¹' S] p) (𝓝[S] (p - d)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hC.continuousAt.continuousWithinAt.tendsto, self_mem_nhdsWithin⟩
  have hEval (z : ℂ) (hz : ‖z - d‖ ≠ r) :
      clockwiseCircleTransform r g (z - d) = circleValue r j f z := by
    rw [circleValue_eq_eval_of_norm hr j hz, circleCauchyEvaluationCLM_eq_contour hr hz f g hRep]
  refine ⟨u, l, ?_, ?_, hJ⟩
  · apply (hu.comp (hMap {z : ℂ | r < ‖z‖})).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hEval z (show r < ‖z - d‖ from hz).ne'
  · apply (hl.comp (hMap {z : ℂ | ‖z‖ < r})).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hEval z (show ‖z - d‖ < r from hz).ne

set_option maxHeartbeats 300000 in
/-- On the regular part of a clockwise matching circle, the full six-piece
Cauchy transform has ordinary matrix traces. Their additive jump is the
physical representative evaluated at the point of the circle. -/
theorem literalCauchy_circleTraces_of_local_analytic
    (f : ErrL2) (j : Fin 2) {p : ℂ} (hp : ‖p - center j‖ = r)
    (hv : p ∉ P.errorVertices) {G H : ℂ → RHMatrix}
    (hRep : ∀ i l : Fin 2, ((if j = 0 then f.1.1 else f.1.2) i l) =ᵐ[μC]
      (fun x : Chart => G (center j + circleRadialPoint r x) i l))
    (hH : AnalyticAt ℂ H p) (hEq : G =ᶠ[𝓝[sphere (center j) r] p] H) :
    ∃ Cout Cin : RHMatrix,
      Tendsto (P.literalCauchy f) (𝓝[{z : ℂ | r < ‖z - center j‖}] p) (𝓝 Cout) ∧
      Tendsto (P.literalCauchy f) (𝓝[{z : ℂ | ‖z - center j‖ < r}] p) (𝓝 Cin) ∧
      Cout - Cin = G p := by
  let d := center j
  have hSphere : p ∈ sphere d r := by simpa only [mem_sphere, dist_eq_norm] using hp
  have hOff (i : Sum (Fin 2) Piece) (hi : i ≠ Sum.inl j) : p ∉ P.errorPieceSupport i :=
    fun h => hi (P.eq_errorPieces_of_mem_of_notMem_vertices h hSphere hv)
  have hseg (k : Piece) : p ∉ P.segmentSupport k :=
    hOff (.inr k) (by simp)
  let j' : Fin 2 := if j = 0 then 1 else 0
  have hj' : j' ≠ j := by
    fin_cases j <;> decide
  have hn : ‖p - center j'‖ ≠ r := by
    intro he
    exact hOff (.inl j') (by simpa using hj')
      (by change p ∈ sphere (center j') r; simpa only [mem_sphere, dist_eq_norm] using he)
  have hSum (i l : Fin 2) :
      ∃ Cout Cin : ℂ,
        Tendsto (fun z => P.literalCauchy f z i l) (𝓝[{z : ℂ | r < ‖z - d‖}] p) (𝓝 Cout) ∧
        Tendsto (fun z => P.literalCauchy f z i l) (𝓝[{z : ℂ | ‖z - d‖ < r}] p) (𝓝 Cin) ∧
        Cout - Cin = G p i l := by
    let f₀ := (if j = 0 then f.1.1 else f.1.2) i l
    let f₁ := (if j' = 0 then f.1.1 else f.1.2) i l
    let g := fun z => G (d + z) i l
    let h := fun z => H (d + z) i l
    have hBase : d + (p - d) = p := by ring
    have hShift : Tendsto (fun z : ℂ => d + z) (𝓝[sphere 0 r] (p - d)) (𝓝[sphere d r] p) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hC : Continuous (fun z : ℂ => d + z) := continuous_const.add continuous_id
        have hT := hC.continuousAt.continuousWithinAt.tendsto (s := sphere (0 : ℂ) r) (x := p - d)
        simpa only [hBase] using hT
      · filter_upwards [self_mem_nhdsWithin] with z hz
        change dist (d + z) d = r
        rw [dist_eq_norm, add_sub_cancel_left]
        simpa only [mem_sphere, dist_eq_norm, sub_zero] using hz
    have hh₀ : AnalyticAt ℂ (fun z => H z i l) p :=
      ((rhEntryCLM i l).analyticAt _).comp hH
    have hA : AnalyticAt ℂ (fun z : ℂ => d + z) (p - d) := analyticAt_const.add analyticAt_id
    have hhA : AnalyticAt ℂ (fun z => H z i l) (d + (p - d)) := by rwa [hBase]
    have hh : AnalyticAt ℂ h (p - d) := hhA.comp hA
    have hRepr : g =ᶠ[𝓝[sphere 0 r] (p - d)] h := by
      have hNear : G ∘ (fun z => d + z) =ᶠ[𝓝[sphere 0 r] (p - d)] H ∘ (fun z => d + z) :=
        hEq.comp_tendsto hShift
      filter_upwards [hNear] with z hz
      change G (d + z) i l = H (d + z) i l
      change G (d + z) = H (d + z) at hz
      exact congrArg (fun A : RHMatrix => A i l) hz
    obtain ⟨u, l', hu, hl, hJ⟩ :=
      P.circleValue_traces_of_local_analytic j f₀ hp (g := g) (H := h) (hRep i l) hh hRepr
    let B : ℂ → ℂ := fun z => circleValue r j' f₁ z + ∑ k, P.segmentValue k (f.2 k i l) z
    have hB₀ : ContinuousAt (circleValue r j' f₁) p :=
      (P.analyticAt_circleValue j' f₁ hn).continuousAt
    have hB₁ : AnalyticAt ℂ (fun z => ∑ k, P.segmentValue k (f.2 k i l) z) p :=
      Finset.analyticAt_fun_sum _ (fun k _ => P.analyticAt_segmentValue k (f.2 k i l) (hseg k))
    have hB : ContinuousAt B p := hB₀.add hB₁.continuousAt
    have hFormula (z : ℂ) : circleValue r j f₀ z + B z = P.literalCauchy f z i l := by
      fin_cases j <;> simp [B, f₀, f₁, j', literalCauchy, add_assoc, add_left_comm, add_comm]
    refine ⟨u + B p, l' + B p, ?_, ?_, ?_⟩
    · apply (hu.add hB.continuousWithinAt.tendsto).congr'
      exact Eventually.of_forall hFormula
    · apply (hl.add hB.continuousWithinAt.tendsto).congr'
      exact Eventually.of_forall hFormula
    · have h' : g (p - center j) = G p i l := by simpa only [g, d] using congrArg (fun z => G z i l) hBase
      rw [add_sub_add_right_eq_sub, hJ, h']
  choose u l hu hl hjump using hSum
  refine ⟨u, l, ?_, ?_, ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_pi_nhds.mpr (hu i)
  · apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_pi_nhds.mpr (hl i)
  · ext i l
    exact hjump i l

end PainleveOrthogonalSymplectic.JacobiExteriorContour
