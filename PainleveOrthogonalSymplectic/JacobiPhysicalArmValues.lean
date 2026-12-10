import PainleveOrthogonalSymplectic.JacobiPhysicalContourChoice
import PainleveOrthogonalSymplectic.JacobiExteriorDensity
import PainleveOrthogonalSymplectic.RHFiniteSegmentOrdinaryTraces

/-! Transport the polygon-side traces to the oriented unit-speed charts used
by the finite Cauchy operators. -/

open Complex Filter Set
open scoped Topology ComplexConjugate Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

private def edgeParameter (k : Piece) (s : ℝ) : ℝ :=
  if k.2 = 0 then s / P.length k else 1 - s / P.length k

private def edgeDirection (k : Piece) : ℂ :=
  if k.1 then jacobiPolygonLensEdgeDirection r 1 P.upperLeft P.upperRight k.2
  else jacobiPolygonLensEdgeDirection r (-1) P.lowerLeft P.lowerRight k.2

private theorem edgeParameter_mem (k : Piece) {s : ℝ} (hs : s ∈ Ioo 0 (P.length k)) :
    P.edgeParameter k s ∈ Ioo 0 1 := by
  have hp := div_pos hs.1 (P.length_pos k)
  have hq := (div_lt_one₀ (P.length_pos k)).mpr hs.2
  unfold edgeParameter
  split
  · exact ⟨hp,hq⟩
  · exact ⟨by linarith,by linarith⟩

private theorem point_eq_polygonEdge (k : Piece) (s : ℝ) :
    P.point k s = if k.1 then
      jacobiPolygonLensEdge r 1 P.upperLeft P.upperRight k.2 (P.edgeParameter k s)
    else jacobiPolygonLensEdge r (-1) P.lowerLeft P.lowerRight k.2 (P.edgeParameter k s) := by
  rw [P.point_eq_segment]
  rcases k with ⟨b,i⟩
  cases b <;> fin_cases i <;>
    simp [attachment,bridge,edgeParameter,jacobiPolygonLensEdge,jacobiLensSegment] <;>
    ring

private theorem edgeDirection_eq (k : Piece) :
    P.edgeDirection k = if P.outward k then (P.length k : ℂ) * P.direction k
      else -((P.length k : ℂ) * P.direction k) := by
  have hn : (P.length k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (P.length_pos k).ne'
  have h : (P.length k : ℂ) * P.direction k = P.bridge k - P.attachment k := by
    rw [direction,jacobiLensUnitDirection,div_eq_mul_inv]
    change (P.length k : ℂ) * ((P.bridge k - P.attachment k) * (P.length k : ℂ)⁻¹) = _
    rw [mul_left_comm,mul_inv_cancel₀ hn,mul_one]
  rw [h]
  rcases k with ⟨b,i⟩
  cases b <;> fin_cases i <;>
    simp [edgeDirection,outward,bridge,attachment,jacobiPolygonLensEdgeDirection] <;> ring

private theorem edgeSide_eq_affineSegmentSide (k : Piece) (s : ℝ) (inside : Bool) :
    jacobiPolygonLensEdgeSide (if k.1 then 1 else -1) (P.edgeDirection k) (P.point k s) inside =
      affineSegmentSide (P.attachment k) (P.direction k)
        (if inside = k.1 then !P.outward k else P.outward k) := by
  have hd := P.direction_ne_zero k
  have hL := P.length_pos k
  have hShift (z : ℂ) : ((z-P.point k s) / P.direction k).im =
      ((z-P.attachment k) / P.direction k).im := by
    have h : (z-P.point k s) / P.direction k =
        (z-P.attachment k) / P.direction k - (s:ℂ) := by
      rw [point]
      field_simp
      ring
    simp [h]
  ext z
  simp only [jacobiPolygonLensEdgeSide,affineSegmentSide,edgeDirection_eq]
  have hPos : (conj ((P.length k : ℂ) * P.direction k) * (z-P.point k s)).im =
      P.length k * ((z-P.attachment k) / P.direction k).im := by
    rw [map_mul,Complex.conj_ofReal,mul_assoc,← Complex.inv_eq_conj (P.norm_direction k),
      mul_comm ((P.direction k)⁻¹),←div_eq_mul_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,hShift]
  have hNeg : (conj (-((P.length k : ℂ) * P.direction k)) * (z-P.point k s)).im =
      -(P.length k * ((z-P.attachment k) / P.direction k).im) := by
    rw [map_neg,neg_mul,Complex.neg_im,hPos]
  have hMulNeg (x : ℝ) : P.length k * x < 0 ↔ x < 0 := by
    simpa only [mul_zero] using
      (mul_lt_mul_iff_of_pos_left hL : P.length k * x < P.length k * 0 ↔ x < 0)
  generalize k.1 = upper
  generalize P.outward k = out
  cases upper <;> cases out <;> cases inside <;>
    simp only [ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      mem_ofPred_eq, hPos, hNeg, one_mul, neg_one_mul, neg_neg, neg_lt_zero, neg_pos,
      mul_pos_iff_of_pos_left hL,hMulNeg]

/-- The actual arm traces on the exact half-planes used by the Cauchy
assembly, including the reversed right-arm arclength parametrizations. -/
theorem actual_arm_values {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (Ψ : ℂ → RHMatrix) (k : Piece) {s : ℝ} (hs : s ∈ Ioo 0 (P.length k)) :
    let z := P.point k s
    let R := jacobiFiniteErrorMatrix ha hb ht n r Ψ (P.upperLens (n+1)) (P.lowerLens (n+1))
    let B := jacobiExteriorMinus ha hb ht n k.1 z
    let A := jacobiExteriorPlus ha hb ht n k.1 z
    Tendsto R (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (!P.outward k)] z) (𝓝 B) ∧
    Tendsto R (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (P.outward k)] z) (𝓝 A) ∧
    A = B * (1 + P.lensDefect (n+1) a b k s) ∧
    jacobiExteriorDensity ha hb ht n k.1 z = A - B := by
  have hp := P.point_mem_outerDomain k (Ioo_subset_Icc_self hs)
  have hpt := P.point_eq_polygonEdge k s
  have ht' := P.edgeParameter_mem k hs
  have hInside := P.edgeSide_eq_affineSegmentSide k s true
  have hOutside := P.edgeSide_eq_affineSegmentSide k s false
  rcases k with ⟨b',i⟩
  cases b'
  · simp only [Bool.false_eq_true,ite_false] at hpt
    have he := eventually_jacobiPolygonLensEdge_outer P.lower i ht'
    have hg := jacobiPolygonLenses_lower_edge_filters (u₀ := P.upperLeft) (u₁ := P.upperRight)
      (n+1) P.lower i ht'
    have ho := P.polygon_subset_exteriorAnalyticDomain
      (P.point_mem_full_polygon (false,i) (Ioo_subset_Icc_self hs))
    have hl := @jacobiExterior_actual_traces a b t ha hb ht n r Ψ
      (P.upperLens (n+1)) (P.lowerLens (n+1)) (P.point (false,i) s) ho
        (𝓝[jacobiPolygonLensEdgeSide (-1) (P.edgeDirection (false,i)) (P.point (false,i) s) true]
          (P.point (false,i) s))
        (𝓝[jacobiPolygonLensEdgeSide (-1) (P.edgeDirection (false,i)) (P.point (false,i) s) false]
          (P.point (false,i) s))
      nhdsWithin_le_nhds nhdsWithin_le_nhds false
      (by simpa [hpt,edgeDirection,upperLens,lowerLens] using hg.1)
      (by simpa [hpt,edgeDirection,upperLens,lowerLens] using hg.2)
      ((hpt ▸ he).filter_mono nhdsWithin_le_nhds) ((hpt ▸ he).filter_mono nhdsWithin_le_nhds)
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [Bool.false_eq_true,ite_false] using (hOutside ▸ hl.1)
    · simpa only [Bool.false_eq_true,ite_false] using (hInside ▸ hl.2.1)
    · simpa [lensDefect] using jacobiExteriorPlus_eq_minus_mul_jump ha hb ht n false hp
    · exact hl.2.2
  · simp only [ite_true] at hpt
    have he := eventually_jacobiPolygonLensEdge_outer P.upper i ht'
    have hg := jacobiPolygonLenses_upper_edge_filters (l₀ := P.lowerLeft) (l₁ := P.lowerRight)
      (n+1) P.upper i ht'
    have ho := P.polygon_subset_exteriorAnalyticDomain
      (P.point_mem_full_polygon (true,i) (Ioo_subset_Icc_self hs))
    have hl := @jacobiExterior_actual_traces a b t ha hb ht n r Ψ
      (P.upperLens (n+1)) (P.lowerLens (n+1)) (P.point (true,i) s) ho
        (𝓝[jacobiPolygonLensEdgeSide 1 (P.edgeDirection (true,i)) (P.point (true,i) s) true]
          (P.point (true,i) s))
        (𝓝[jacobiPolygonLensEdgeSide 1 (P.edgeDirection (true,i)) (P.point (true,i) s) false]
          (P.point (true,i) s))
      nhdsWithin_le_nhds nhdsWithin_le_nhds true
      (by simpa [hpt,edgeDirection,upperLens,lowerLens] using hg.1)
      (by simpa [hpt,edgeDirection,upperLens,lowerLens] using hg.2)
      ((hpt ▸ he).filter_mono nhdsWithin_le_nhds) ((hpt ▸ he).filter_mono nhdsWithin_le_nhds)
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [ite_true] using (hInside ▸ hl.1)
    · simpa only [ite_true] using (hOutside ▸ hl.2.1)
    · simpa [lensDefect] using jacobiExteriorPlus_eq_minus_mul_jump ha hb ht n true hp
    · exact hl.2.2

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
