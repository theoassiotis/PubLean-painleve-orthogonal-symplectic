import PainleveOrthogonalSymplectic.JacobiPhysicalContourGeometry
import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyAnalytic
import PainleveOrthogonalSymplectic.RHFiniteCircleOrdinaryTraces
import PainleveOrthogonalSymplectic.RHFiniteSegmentOrdinaryTraces

/-! Sub-pole growth of the literal physical Cauchy transform at contour junctions. -/

open Complex Filter MeasureTheory Metric Set
open scoped Topology Asymptotics Matrix Matrix.Norms.Operator

namespace PainleveOrthogonalSymplectic.JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

open private point_notMem_circle_of_pos
  from PainleveOrthogonalSymplectic.JacobiPhysicalContourGeometry

/-- Strictly interior points of each physical arm avoid every attachment
and both bridges. -/
theorem point_notMem_errorVertices_of_strict_parameter (k : Piece) {s : ℝ}
    (hs : s ∈ Ioo 0 (P.length k)) : P.point k s ∉ P.errorVertices := by
  rintro (⟨l, h⟩ | ⟨l, h⟩)
  · have hSphere : P.attachment l ∈ sphere (center l.2) r := by
      simpa only [mem_sphere, dist_eq_norm] using P.attachment_radius l
    exact point_notMem_circle_of_pos P k l.2 ⟨hs.1, hs.2.le⟩ (h ▸ hSphere)
  · by_cases hLip : k.1 = l.1
    · have hEq : P.point k s = P.point k (P.length k) :=
        h.symm.trans ((P.same_bridge hLip).symm.trans (P.point_length k).symm)
      have hCoord := congrArg (fun z => (z - P.attachment k) / P.direction k) hEq
      simp only [P.point_affine_coordinate, Complex.ofReal_inj] at hCoord
      exact hs.2.ne hCoord
    · have hSep := P.cross_lip_separation k l hLip
        (show P.length l ∈ Ioc 0 (P.length l) from ⟨P.length_pos l, le_rfl⟩)
        (show s ∈ Ioc 0 (P.length k) from ⟨hs.1, hs.2.le⟩)
      rw [P.point_length, h, sub_self, norm_zero] at hSep
      exact P.verticalGap_pos.not_ge hSep

local notation "ErrL2" => FiniteErrorContourL2 (Fin 2) Piece P.length
local notation "Chart" => AddCircle (2 * Real.pi)
local notation "μC" => (@AddCircle.haarAddCircle (2 * Real.pi) _)

include P in
/-- The actual circle evaluation has sub-pole growth for two analytic angular
germs of its propagating density at the target point. -/
theorem tendsto_sub_mul_circleValue_of_angular_germs
    (j : Fin 2) (f : CircleL2 (2 * Real.pi)) {p : ℂ} (t : ℝ)
    (hp : p - center j = circleMap 0 r t)
    {g Hl Hr : ℂ → ℂ} (hg : CircleIntegrable g 0 r)
    (hRep : f =ᵐ[μC] fun x : Chart => g (circleRadialPoint r x))
    (hl : AnalyticAt ℂ Hl (p - center j)) (hr : AnalyticAt ℂ Hr (p - center j))
    {e : ℝ} (he : 0 < e)
    (hLeft : ∀ s ∈ Ioo (t - e) t, g (circleMap 0 r s) = Hl (circleMap 0 r s))
    (hRight : ∀ s ∈ Ioo t (t + e), g (circleMap 0 r s) = Hr (circleMap 0 r s)) :
    Tendsto (fun z => (z - p) * circleValue r j f z)
      (𝓝[(sphere (center j) r)ᶜ] p) (𝓝 0) := by
  let d := center j
  have hMap : Tendsto (fun z : ℂ => z - d) (𝓝[(sphere d r)ᶜ] p)
      (𝓝[(sphere 0 r)ᶜ] (p - d)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_id.sub continuous_const).continuousAt.continuousWithinAt.tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [mem_compl_iff, mem_sphere, dist_eq_norm, sub_zero] using hz
  have hT : Tendsto (fun z => (z - (p - d)) * clockwiseCircleTransform r g z)
      (𝓝[(sphere 0 r)ᶜ] (p - d)) (𝓝 0) := by
    unfold clockwiseCircleTransform
    rw [show p - d = circleMap 0 r t from hp]
    exact tendsto_sub_mul_circleIntegral_clockwise_of_angular_germs P.upper.radius_pos
      t hg (hp ▸ hl) (hp ▸ hr) he hLeft hRight
  apply (hT.comp hMap).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hNorm : ‖z - center j‖ ≠ r := by
    simpa only [mem_compl_iff, mem_sphere, dist_eq_norm] using hz
  change (z - d - (p - d)) * clockwiseCircleTransform r g (z - d) =
    (z - p) * circleValue r j f z
  rw [circleValue_eq_eval_of_norm P.upper.radius_pos j hNorm,
    circleCauchyEvaluationCLM_eq_contour P.upper.radius_pos hNorm f g hRep]
  congr 1
  ring

/-- The literal segment value is the physical affine Cauchy transform of
any representative, with the sign from the contour orientation. -/
theorem segmentValue_eq_signed_affine (k : Piece) (f : FiniteSegmentL2 (P.length k))
    {g : ℝ → ℂ} (hg : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (P.length k))] g) (z : ℂ) :
    P.segmentValue k f z = (if P.outward k then 1 else -1) *
      affineSegmentCauchy (P.attachment k) (P.direction k) 0 (P.length k) g z := by
  rw [P.segmentValue_eq_eval, finiteSegmentCauchyIntegral, affineSegmentCauchy]
  congr 1
  rw [div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hg] with s hs
  have he : P.attachment k + P.direction k * (s : ℂ) - z =
      P.direction k * (s : ℂ) - (z - P.attachment k) := by ring
  rw [hs, he]
  ring

private theorem segmentSupport_compl_eq_affineDomain (k : Piece) :
    (P.segmentSupport k)ᶜ = affineSegmentDomain (P.attachment k) (P.direction k) 0 (P.length k) := by
  ext z
  constructor
  · intro hz s hs h
    exact hz ⟨s, hs, h.symm⟩
  · rintro hz ⟨s, hs, rfl⟩
    exact hz s hs rfl

/-- An analytically represented physical segment gives the needed zero
limit at both of its endpoints, from its full complement. -/
theorem tendsto_sub_mul_segmentValue_of_analytic_density_endpoints
    (k : Piece) (f : FiniteSegmentL2 (P.length k)) {G : ℂ → ℂ}
    (hRep : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (P.length k))] (fun s => G (P.point k s)))
    (hG : ∀ s ∈ Icc 0 (P.length k), AnalyticAt ℂ G (P.point k s)) :
    ∀ s : ℝ, s = 0 ∨ s = P.length k →
      Tendsto (fun z => (z - P.point k s) * P.segmentValue k f z)
        (𝓝[(P.segmentSupport k)ᶜ] (P.point k s)) (𝓝 0) := by
  intro s hs
  let C := affineSegmentCauchy (P.attachment k) (P.direction k) 0 (P.length k)
    (fun t => G (P.point k t))
  let S := (P.segmentSupport k)ᶜ
  have hG' : ∀ t ∈ Icc 0 (P.length k),
      AnalyticAt ℂ G (P.attachment k + P.direction k * (t : ℂ)) := hG
  have hg (z : ℂ) : P.segmentValue k f z = (if P.outward k then 1 else -1) * C z :=
    P.segmentValue_eq_signed_affine k f hRep z
  have hLittle : C =o[𝓝[S] (P.point k s)] (fun z => (z - P.point k s)⁻¹) := by
    rw [show S = _ from P.segmentSupport_compl_eq_affineDomain k]
    rcases hs with rfl | rfl
    · exact (affineSegmentCauchy_isLittleO_endpoints_of_analytic_density
        (P.attachment k) (P.direction_ne_zero k) (P.length_pos k) hG').1
    · exact (affineSegmentCauchy_isLittleO_endpoints_of_analytic_density
        (P.attachment k) (P.direction_ne_zero k) (P.length_pos k) hG').2
  have hT : Tendsto (fun z => (z - P.point k s) * C z) (𝓝[S] (P.point k s)) (𝓝 0) := by
    simpa only [inv_inv, smul_eq_mul] using hLittle.tendsto_inv_smul_nhds_zero
  have hT' := hT.const_mul (if P.outward k then (1 : ℂ) else -1)
  rw [mul_zero] at hT'
  apply hT'.congr'
  apply Eventually.of_forall
  intro z
  change _ = (z - P.point k s) * P.segmentValue k f z
  rw [hg]
  ring

/-- A physical segment with an analytic density has sub-pole growth at
every point of its closed support. Strict interior points have finite
ordinary side traces, and the endpoints satisfy the logarithmic estimate. -/
theorem tendsto_sub_mul_segmentValue_of_analytic_density
    (k : Piece) (f : FiniteSegmentL2 (P.length k)) {G : ℂ → ℂ}
    (hRep : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (P.length k))] (fun s => G (P.point k s)))
    (hG : ∀ s ∈ Icc 0 (P.length k), AnalyticAt ℂ G (P.point k s))
    {p : ℂ} (hp : p ∈ P.segmentSupport k) :
    Tendsto (fun z => (z - p) * P.segmentValue k f z)
      (𝓝[(P.segmentSupport k)ᶜ] p) (𝓝 0) := by
  obtain ⟨s, hs, rfl⟩ := hp
  by_cases hEnd : s = 0 ∨ s = P.length k
  · exact P.tendsto_sub_mul_segmentValue_of_analytic_density_endpoints k f hRep hG s hEnd
  have hs' : s ∈ Ioo 0 (P.length k) :=
    ⟨lt_of_le_of_ne hs.1 (fun he => hEnd (Or.inl he.symm)),
      lt_of_le_of_ne hs.2 (fun he => hEnd (Or.inr he))⟩
  let p := P.point k s
  let d := P.direction k
  let b := P.attachment k
  let U := {z : ℂ | 0 < ((z - b) / d).im}
  let L := {z : ℂ | ((z - b) / d).im < 0}
  let F := fun z => (z - p) * P.segmentValue k f z
  obtain ⟨u, l, hu, hl, _⟩ := affineSegmentCauchy_ordinary_traces_of_analytic_density
    b (P.direction_ne_zero k) hs' (fun t ht => hG t ht)
  have hScale (D : Set ℂ) (v : ℂ) (hLim : Tendsto
      (affineSegmentCauchy b d 0 (P.length k) (fun t => G (P.point k t))) (𝓝[D] p) (𝓝 v)) :
      Tendsto F (𝓝[D] p) (𝓝 0) := by
    have hC : ContinuousAt (fun z : ℂ => z - p) p := continuousAt_id.sub continuousAt_const
    have hcoord : Tendsto (fun z : ℂ => z - p) (𝓝[D] p) (𝓝 0) := by
      simpa only [sub_self] using hC.continuousWithinAt.tendsto (s := D)
    have hT := (hcoord.mul hLim).const_mul (if P.outward k then (1 : ℂ) else -1)
    simp only [zero_mul, mul_zero] at hT
    apply hT.congr'
    apply Eventually.of_forall
    intro z
    change _ = (z - p) * P.segmentValue k f z
    rw [P.segmentValue_eq_signed_affine k f hRep]
    ring
  have hBoth : Tendsto F (𝓝[U ∪ L] p) (𝓝 0) := by
    rw [nhdsWithin_union, tendsto_sup]
    exact ⟨hScale U u hu, hScale L l hl⟩
  apply hBoth.mono_left
  apply le_inf nhdsWithin_le_nhds
  apply le_principal_iff.mpr
  have hCoord : Continuous (fun z : ℂ => ((z - b) / d).re) := by fun_prop
  have hAt : ((p - b) / d).re ∈ Ioo 0 (P.length k) := by
    simpa only [p, b, d, P.point_affine_coordinate, Complex.ofReal_re] using hs'
  have hN := (isOpen_Ioo.preimage hCoord).mem_nhds hAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with z hz hzS
  change ((z - b) / d).re ∈ Ioo 0 (P.length k) at hz
  have hne : ((z - b) / d).im ≠ 0 := by
    intro he
    exact hzS ⟨_, Ioo_subset_Icc_self hz, P.point_of_affine_coordinate he⟩
  exact or_comm.mp (ne_iff_lt_or_gt.mp hne)

private theorem tendsto_sub_mul_of_continuousAt {F : ℂ → ℂ} {D : Set ℂ} {p : ℂ}
    (hF : ContinuousAt F p) : Tendsto (fun z => (z - p) * F z) (𝓝[D] p) (𝓝 0) := by
  have hT : ContinuousAt (fun z : ℂ => z - p) p := continuousAt_id.sub continuousAt_const
  have h := hT.tendsto.mul hF.tendsto
  simpa only [sub_self, zero_mul] using h.mono_left (nhdsWithin_le_nhds (s := D))

/-- Assemble the six scalar chart limits into the matrix vertex limit of
the actual finite-contour integral. Every chart whose support misses the
vertex supplies its limit by analyticity at that point. -/
theorem tendsto_sub_smul_literalCauchy_of_component_growth (f : ErrL2) (p : ℂ)
    (hCircle : ∀ j : Fin 2, ∀ i l : Fin 2, p ∈ sphere (center j) r →
      Tendsto (fun z => (z - p) * circleValue r j
        ((if j = 0 then f.1.1 else f.1.2) i l) z) (𝓝[(sphere (center j) r)ᶜ] p) (𝓝 0))
    (hSegment : ∀ k : Piece, ∀ i l : Fin 2, p ∈ P.segmentSupport k →
      Tendsto (fun z => (z - p) * P.segmentValue k (f.2 k i l) z)
        (𝓝[(P.segmentSupport k)ᶜ] p) (𝓝 0)) :
    Tendsto (fun z => (z - p) • P.literalCauchy f z) (𝓝[P.errorContourᶜ] p) (𝓝 0) := by
  have hIncl (i : Sum (Fin 2) Piece) : P.errorContourᶜ ⊆ (P.errorPieceSupport i)ᶜ := by
    intro z hz hi
    exact hz (P.errorContour_eq_iUnion_pieceSupport.symm ▸ mem_iUnion.mpr ⟨i, hi⟩)
  have hC (j : Fin 2) (i l : Fin 2) : Tendsto (fun z => (z - p) *
      circleValue r j ((if j = 0 then f.1.1 else f.1.2) i l) z)
      (𝓝[P.errorContourᶜ] p) (𝓝 0) := by
    by_cases hp : p ∈ sphere (center j) r
    · exact (hCircle j i l hp).mono_left (nhdsWithin_mono _ (hIncl (.inl j)))
    · have hn : ‖p - center j‖ ≠ r := by simpa only [mem_sphere, dist_eq_norm] using hp
      exact tendsto_sub_mul_of_continuousAt (P.analyticAt_circleValue j _ hn).continuousAt
  have hS (k : Piece) (i l : Fin 2) : Tendsto (fun z => (z - p) *
      P.segmentValue k (f.2 k i l) z) (𝓝[P.errorContourᶜ] p) (𝓝 0) := by
    by_cases hp : p ∈ P.segmentSupport k
    · exact (hSegment k i l hp).mono_left (nhdsWithin_mono _ (hIncl (.inr k)))
    · exact tendsto_sub_mul_of_continuousAt (P.analyticAt_segmentValue k _ hp).continuousAt
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h0 := hC 0 i j
  have h1 := hC 1 i j
  have hsum : Tendsto (fun z => ∑ k : Piece, (z - p) * P.segmentValue k (f.2 k i j) z)
      (𝓝[P.errorContourᶜ] p) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.univ : Finset Piece) fun k _ => hS k i j)
  simpa only [ite_true, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), zero_add, literalCauchy,
    Matrix.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, Matrix.zero_apply] using
      (h0.add h1).add hsum

/-- Almost-everywhere angular representation of the (L²) datum already
supplies integrability of the density itself on the circle. -/
theorem circleIntegrable_of_ae_circleDensity (hR : 0 < r) (f : CircleL2 (2 * Real.pi))
    {g : ℂ → ℂ} (hRep : f =ᵐ[μC] fun x : Chart => g (circleRadialPoint r x)) :
    CircleIntegrable g 0 r := by
  have h₀ : ‖(0 : ℂ)‖ ≠ r := by simpa only [norm_zero] using hR.ne
  have hi := circleIntegrable_circleCauchy_density hR h₀ f g hRep
  have hm : CircleIntegrable (fun w : ℂ => w * (g w / (w - 0))) 0 r :=
    hi.continuousOn_mul continuous_id.continuousOn
  refine (circleIntegrable_congr ?_).mp hm
  intro w hw
  have hNorm : ‖w‖ = r := by
    simpa only [mem_sphere, dist_eq_norm, sub_zero, abs_of_pos hR] using hw
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (hNorm ▸ hR.ne')
  change w * (g w / (w - 0)) = g w
  rw [sub_zero, mul_div_cancel₀ _ hn]

/-- The literal matrix Cauchy transform has the vertex limit needed for
removability whenever its active angular densities have analytic one-sided
germs and its active straight densities have analytic representatives. -/
theorem tendsto_sub_smul_literalCauchy_of_component_germs (f : ErrL2) (p : ℂ)
    (hCircle : ∀ j i l : Fin 2, p ∈ sphere (center j) r →
      ∃ t e : ℝ, ∃ g Hl Hr : ℂ → ℂ,
        p - center j = circleMap 0 r t ∧ 0 < e ∧
        ((if j = 0 then f.1.1 else f.1.2) i l : CircleL2 (2 * Real.pi)) =ᵐ[μC]
          (fun x : Chart => g (circleRadialPoint r x)) ∧
        AnalyticAt ℂ Hl (p - center j) ∧ AnalyticAt ℂ Hr (p - center j) ∧
        (∀ s ∈ Ioo (t - e) t, g (circleMap 0 r s) = Hl (circleMap 0 r s)) ∧
        (∀ s ∈ Ioo t (t + e), g (circleMap 0 r s) = Hr (circleMap 0 r s)))
    (hSegment : ∀ (k : Piece) (i l : Fin 2), p ∈ P.segmentSupport k →
      ∃ G : ℂ → ℂ,
        (f.2 k i l : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (P.length k))]
          (fun s => G (P.point k s)) ∧
        ∀ s ∈ Icc 0 (P.length k), AnalyticAt ℂ G (P.point k s)) :
    Tendsto (fun z => (z - p) • P.literalCauchy f z) (𝓝[P.errorContourᶜ] p) (𝓝 0) := by
  apply P.tendsto_sub_smul_literalCauchy_of_component_growth f p
  · intro j i l hp
    obtain ⟨t, e, g, Hl, Hr, ht, he, hRep, hl, hr, hL, hR⟩ := hCircle j i l hp
    exact P.tendsto_sub_mul_circleValue_of_angular_germs j _ t ht
      (circleIntegrable_of_ae_circleDensity P.upper.radius_pos _ hRep) hRep hl hr he hL hR
  · intro k i l hp
    obtain ⟨G, hRep, hG⟩ := hSegment k i l hp
    exact P.tendsto_sub_mul_segmentValue_of_analytic_density k _ hRep hG hp

end PainleveOrthogonalSymplectic.JacobiExteriorContour
