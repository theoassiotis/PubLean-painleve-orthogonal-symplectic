import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyVertexGrowth

/-! Full ordinary traces of the literal physical Cauchy transform on open arms. -/

open Complex Filter MeasureTheory Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic.JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)
local notation "Data" => FiniteErrorContourL2 (Fin 2) Piece P.length

/-- The contributions of all pieces other than a chosen arm. -/
def segmentCauchyRemainder (f : Data) (k : Piece) (i j : Fin 2) (z : ℂ) : ℂ :=
  circleValue r 0 (f.1.1 i j) z + circleValue r 1 (f.1.2 i j) z +
    ∑ q ∈ Finset.univ.erase k, P.segmentValue q (f.2 q i j) z

theorem literalCauchy_eq_segment_add_remainder (f : Data) (k : Piece)
    (i j : Fin 2) (z : ℂ) :
    P.literalCauchy f z i j = P.segmentValue k (f.2 k i j) z +
      P.segmentCauchyRemainder f k i j z := by
  unfold literalCauchy segmentCauchyRemainder
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  abel

/-- Every other contour contribution is analytic at a strict interior arm point. -/
theorem analyticAt_segmentCauchyRemainder (f : Data) (k : Piece) (i j : Fin 2)
    {s : ℝ} (hs : s ∈ Ioo 0 (P.length k)) :
    AnalyticAt ℂ (P.segmentCauchyRemainder f k i j) (P.point k s) := by
  have hz : P.point k s ∈ P.segmentSupport k :=
    mem_image_of_mem _ (Ioo_subset_Icc_self hs)
  have hv := P.point_notMem_errorVertices_of_strict_parameter k hs
  have hCircle (q : Fin 2) : ‖P.point k s-center q‖ ≠ r := by
    intro h
    have hS : P.point k s ∈ Metric.sphere (center q) r := by
      simpa only [Metric.mem_sphere, dist_eq_norm]
    have he := P.eq_errorPieces_of_mem_of_notMem_vertices
      (i := Sum.inr k) (j := Sum.inl q) hz hS hv
    simp at he
  apply ((P.analyticAt_circleValue 0 (f.1.1 i j) (hCircle 0)).add
    (P.analyticAt_circleValue 1 (f.1.2 i j) (hCircle 1))).add
  apply Finset.analyticAt_fun_sum _ (fun q hq => P.analyticAt_segmentValue q (f.2 q i j) ?_)
  intro h
  have he := P.eq_errorPieces_of_mem_of_notMem_vertices
    (i := Sum.inr k) (j := Sum.inr q) hz h hv
  exact (Finset.mem_erase.mp hq).1 (Sum.inr.inj he).symm

/-- The full literal transform has ordinary upper and lower coordinate traces.
The coordinate jump records the actual orientation of the selected arm. -/
theorem literalCauchy_segment_coordinate_traces (f : Data) (k : Piece) (i j : Fin 2)
    {s : ℝ} (hs : s ∈ Ioo 0 (P.length k)) {G : ℂ → ℂ}
    (hRep : (f.2 k i j : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (P.length k))]
      (fun t => G (P.point k t)))
    (hG : ∀ t ∈ Icc 0 (P.length k), AnalyticAt ℂ G (P.point k t)) :
    ∃ U L : ℂ,
      Tendsto (fun z => P.literalCauchy f z i j)
        (𝓝[affineSegmentSide (P.attachment k) (P.direction k) true] (P.point k s)) (𝓝 U) ∧
      Tendsto (fun z => P.literalCauchy f z i j)
        (𝓝[affineSegmentSide (P.attachment k) (P.direction k) false] (P.point k s)) (𝓝 L) ∧
      U-L = (if P.outward k then 1 else -1) * G (P.point k s) := by
  obtain ⟨U,L,hU,hL,hJump⟩ := affineSegmentCauchy_ordinary_traces_of_analytic_density
    (P.attachment k) (P.direction_ne_zero k) hs hG
  let c : ℂ := if P.outward k then 1 else -1
  let H := P.segmentCauchyRemainder f k i j
  have hH := (P.analyticAt_segmentCauchyRemainder f k i j hs).continuousAt
  refine ⟨c*U + H (P.point k s), c*L + H (P.point k s), ?_, ?_, ?_⟩
  · have h := (hU.const_mul c).add (hH.tendsto.mono_left nhdsWithin_le_nhds)
    apply h.congr'
    exact Eventually.of_forall fun z => by
      change c * affineSegmentCauchy (P.attachment k) (P.direction k) 0 (P.length k)
        (fun t => G (P.point k t)) z + H z = P.literalCauchy f z i j
      rw [P.literalCauchy_eq_segment_add_remainder f k i j z,
        P.segmentValue_eq_signed_affine k (f.2 k i j) hRep z]
  · have h := (hL.const_mul c).add (hH.tendsto.mono_left nhdsWithin_le_nhds)
    apply h.congr'
    exact Eventually.of_forall fun z => by
      change c * affineSegmentCauchy (P.attachment k) (P.direction k) 0 (P.length k)
        (fun t => G (P.point k t)) z + H z = P.literalCauchy f z i j
      rw [P.literalCauchy_eq_segment_add_remainder f k i j z,
        P.segmentValue_eq_signed_affine k (f.2 k i j) hRep z]
  · change c*U + H (P.point k s) - (c*L + H (P.point k s)) = c * G (P.point k s)
    rw [show c*U + H (P.point k s) - (c*L + H (P.point k s)) = c*(U-L) by ring, hJump]
    rfl

/-- The physical plus-minus jump of the full literal transform is the density,
on both outward and inward oriented arms. The limits are full one-sided limits. -/
theorem literalCauchy_segment_oriented_traces (f : Data) (k : Piece) (i j : Fin 2)
    {s : ℝ} (hs : s ∈ Ioo 0 (P.length k)) {G : ℂ → ℂ}
    (hRep : (f.2 k i j : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (P.length k))]
      (fun t => G (P.point k t)))
    (hG : ∀ t ∈ Icc 0 (P.length k), AnalyticAt ℂ G (P.point k t)) :
    ∃ A B : ℂ,
      Tendsto (fun z => P.literalCauchy f z i j)
        (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (P.outward k)] (P.point k s)) (𝓝 A) ∧
      Tendsto (fun z => P.literalCauchy f z i j)
        (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (!P.outward k)] (P.point k s)) (𝓝 B) ∧
      A-B = G (P.point k s) := by
  obtain ⟨U,L,hU,hL,hJump⟩ := P.literalCauchy_segment_coordinate_traces f k i j hs hRep hG
  cases h : P.outward k
  · refine ⟨L,U,?_,?_,?_⟩
    · simpa only [h] using hL
    · simpa only [h, Bool.not_false] using hU
    · simp only [h, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hJump
      linear_combination -hJump
  · refine ⟨U,L,?_,?_,?_⟩
    · simpa only [h] using hU
    · simpa only [h, Bool.not_true] using hL
    · simpa only [h, ↓reduceIte, one_mul] using hJump

/-- Matrix-valued full ordinary physical traces and exact Plemelj jump on
an open physical arm, from analytic representatives of its four entries. -/
theorem literalCauchy_segment_matrix_oriented_traces (f : Data) (k : Piece)
    {s : ℝ} (hs : s ∈ Ioo 0 (P.length k)) {G : ℂ → RHMatrix}
    (hRep : ∀ i j : Fin 2, (f.2 k i j : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioc 0 (P.length k))] (fun t => G (P.point k t) i j))
    (hG : ∀ i j : Fin 2, ∀ t ∈ Icc 0 (P.length k),
      AnalyticAt ℂ (fun z => G z i j) (P.point k t)) :
    ∃ A B : RHMatrix,
      Tendsto (P.literalCauchy f)
        (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (P.outward k)] (P.point k s)) (𝓝 A) ∧
      Tendsto (P.literalCauchy f)
        (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (!P.outward k)] (P.point k s)) (𝓝 B) ∧
      A-B = G (P.point k s) := by
  choose A B hA hB hJump using fun i j : Fin 2 =>
    P.literalCauchy_segment_oriented_traces f k i j hs (hRep i j) (hG i j)
  refine ⟨A,B,?_,?_,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_pi_nhds.mpr (hA i)
  · apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_pi_nhds.mpr (hB i)
  · ext i j
    exact hJump i j

end PainleveOrthogonalSymplectic.JacobiExteriorContour
