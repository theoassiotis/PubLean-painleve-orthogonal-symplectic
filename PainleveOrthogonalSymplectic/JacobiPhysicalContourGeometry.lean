import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyEvaluation
import PainleveOrthogonalSymplectic.RHFiniteContourHolomorphicGlue
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Baire.Lemmas

/-! The supports and local charts of the physical Jacobi error contour. -/

open Complex Filter Metric Set
open scoped Topology

namespace PainleveOrthogonalSymplectic.JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

/-- Closed support of the physical segment parametrized by arclength. -/
def segmentSupport (k : Piece) : Set ℂ := P.point k '' Icc 0 (P.length k)

/-- The attachment and common-bridge endpoints of the four straight pieces. -/
def errorVertices : Set ℂ := range P.attachment ∪ range P.bridge

/-- The two matching circles and the four exterior segments. -/
def errorPieceSupport : Sum (Fin 2) Piece → Set ℂ
  | .inl j => sphere (center j) r
  | .inr k => P.segmentSupport k

theorem isCompact_segmentSupport (k : Piece) : IsCompact (P.segmentSupport k) := by
  apply isCompact_Icc.image
  unfold point
  fun_prop

theorem isCompact_errorPieceSupport (i : Sum (Fin 2) Piece) :
    IsCompact (P.errorPieceSupport i) := by
  cases i with
  | inl j => exact isCompact_sphere _ _
  | inr k => exact P.isCompact_segmentSupport k

theorem finite_errorVertices : P.errorVertices.Finite :=
  (finite_range _).union (finite_range _)

private theorem lensSegment_mem_segmentSupport (k : Piece) {t : ℝ} (ht : t ∈ Icc 0 1) :
    jacobiLensSegment (P.attachment k) (P.bridge k) t ∈ P.segmentSupport k := by
  refine ⟨P.length k * t, ⟨mul_nonneg (P.length_pos k).le ht.1, ?_⟩, ?_⟩
  · exact mul_le_of_le_one_right (P.length_pos k).le ht.2
  · rw [P.point_eq_segment, mul_div_cancel_left₀ _ (P.length_pos k).ne']

theorem polygon_eq_iUnion_segmentSupport : P.polygon = ⋃ k, P.segmentSupport k := by
  apply Subset.antisymm
  · intro z hz
    rcases hz with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact mem_iUnion.mpr ⟨(true, 0), P.lensSegment_mem_segmentSupport (true, 0) ht⟩
    · exact mem_iUnion.mpr ⟨(true, 1), P.lensSegment_mem_segmentSupport (true, 1) ht⟩
    · exact mem_iUnion.mpr ⟨(false, 0), P.lensSegment_mem_segmentSupport (false, 0) ht⟩
    · exact mem_iUnion.mpr ⟨(false, 1), P.lensSegment_mem_segmentSupport (false, 1) ht⟩
  · intro z hz
    obtain ⟨k, s, hs, rfl⟩ := mem_iUnion.mp hz
    exact P.point_mem_full_polygon k hs

theorem errorContour_eq_iUnion_pieceSupport :
    P.errorContour = ⋃ i, P.errorPieceSupport i := by
  ext z
  simp only [errorContour, P.polygon_eq_iUnion_segmentSupport, mem_union, mem_iUnion]
  constructor
  · rintro ((h | h) | ⟨k, hk⟩)
    · exact ⟨Sum.inl 0, h⟩
    · exact ⟨Sum.inl 1, by simpa [errorPieceSupport] using h⟩
    · exact ⟨Sum.inr k, hk⟩
  · rintro ⟨i, hi⟩
    cases i with
    | inl j =>
        fin_cases j
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr (by simpa [errorPieceSupport] using hi))
    | inr k => exact Or.inr ⟨k, hi⟩

theorem direction_ne_zero (k : Piece) : P.direction k ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [P.norm_direction]; exact one_ne_zero)

theorem point_affine_coordinate (k : Piece) (s : ℝ) :
    (P.point k s - P.attachment k) / P.direction k = (s : ℂ) := by
  rw [point, add_sub_cancel_left, mul_div_cancel_left₀ _ (P.direction_ne_zero k)]

theorem point_of_affine_coordinate {k : Piece} {z : ℂ}
    (hz : ((z - P.attachment k) / P.direction k).im = 0) :
    P.point k ((z - P.attachment k) / P.direction k).re = z := by
  have hReal : (((z - P.attachment k) / P.direction k).re : ℂ) =
      (z - P.attachment k) / P.direction k :=
    Complex.ext (by simp) (by simpa using hz.symm)
  rw [point, hReal, mul_div_cancel₀ _ (P.direction_ne_zero k)]
  ring

theorem dense_compl_errorContour : Dense P.errorContourᶜ := by
  rw [P.errorContour_eq_iUnion_pieceSupport, compl_iUnion]
  apply dense_iInter_of_isOpen (fun i => (P.isCompact_errorPieceSupport i).isClosed.isOpen_compl)
  intro i
  cases i with
  | inl j =>
      exact interior_eq_empty_iff_dense_compl.mp (interior_sphere (center j) P.upper.radius_pos.ne')
  | inr k =>
      have hMap : IsOpenMap (fun z : ℂ => ((z - P.attachment k) / P.direction k).im) :=
        Complex.isOpenMap_im.comp (by
          simpa only [Function.comp_def, Homeomorph.coe_mulRight₀, div_eq_mul_inv] using
            (Homeomorph.mulRight₀ (P.direction k)⁻¹ (inv_ne_zero (P.direction_ne_zero k))).isOpenMap.comp
              (isOpenMap_sub_right (P.attachment k)))
      apply ((dense_compl_singleton (0 : ℝ)).preimage hMap).mono
      rintro z hz ⟨s, hs, rfl⟩
      apply hz
      change ((P.point k s - P.attachment k) / P.direction k).im = 0
      rw [P.point_affine_coordinate, Complex.ofReal_im]

theorem errorVertices_subset_errorContour : P.errorVertices ⊆ P.errorContour := by
  intro z hz
  rw [P.errorContour_eq_iUnion_pieceSupport]
  rcases hz with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine mem_iUnion.mpr ⟨Sum.inr k, 0, ⟨le_rfl, (P.length_pos k).le⟩, ?_⟩
    simp [point]
  · exact mem_iUnion.mpr ⟨Sum.inr k, P.length k, ⟨(P.length_pos k).le, le_rfl⟩, P.point_length k⟩

theorem strict_parameter_of_point_notMem_errorVertices (k : Piece)
    {s : ℝ} (hs : s ∈ Icc 0 (P.length k)) (hv : P.point k s ∉ P.errorVertices) :
    s ∈ Ioo 0 (P.length k) := by
  refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
  · intro h
    apply hv
    rw [← h]
    exact Or.inl ⟨k, by simp [point]⟩
  · intro h
    apply hv
    rw [h, P.point_length]
    exact Or.inr ⟨k, rfl⟩

private theorem norm_point_sub_own_center_gt (k : Piece) {s : ℝ} (hs : 0 < s) :
    r < ‖P.point k s - center k.2‖ := by
  have ht := div_pos hs (P.length_pos k)
  rw [P.point_eq_segment]
  rcases k with ⟨b, j⟩
  cases b <;> fin_cases j
  · simpa [attachment, bridge] using (P.lower.outside_own_circles ht).1
  · simpa [attachment, bridge] using (P.lower.outside_own_circles ht).2
  · simpa [attachment, bridge] using (P.upper.outside_own_circles ht).1
  · simpa [attachment, bridge] using (P.upper.outside_own_circles ht).2

private theorem point_notMem_circle_of_pos (k : Piece) (j : Fin 2)
    {s : ℝ} (hs : s ∈ Ioc 0 (P.length k)) :
    P.point k s ∉ sphere (center j) r := by
  intro hz
  have hnorm : ‖P.point k s - center j‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hz
  by_cases h : j = k.2
  · subst j
    exact (P.norm_point_sub_own_center_gt k hs.1).ne' hnorm
  · have hsep := P.opposite_separation k j h (Ioc_subset_Icc_self hs) hnorm
    have he : (P.attachment k - center j) + P.direction k * (s : ℂ) -
        (P.point k s - center j) = 0 := by unfold point; ring
    rw [he, norm_zero] at hsep
    linarith [P.upper.radius_lt_half]

private theorem eq_piece_of_point_eq {k l : Piece} {s t : ℝ}
    (hs : s ∈ Ioo 0 (P.length k)) (ht : t ∈ Ioo 0 (P.length l))
    (he : P.point k s = P.point l t) : k = l := by
  have hLip : k.1 = l.1 := by
    by_contra h
    have hsep := P.cross_lip_separation k l h ⟨ht.1, ht.2.le⟩ ⟨hs.1, hs.2.le⟩
    rw [he, sub_self, norm_zero] at hsep
    exact P.verticalGap_pos.not_ge hsep
  have hs' : s / P.length k ∈ Icc 0 1 :=
    ⟨div_nonneg hs.1.le (P.length_pos k).le, (div_le_one₀ (P.length_pos k)).mpr hs.2.le⟩
  have ht' : t / P.length l ∈ Icc 0 1 :=
    ⟨div_nonneg ht.1.le (P.length_pos l).le, (div_le_one₀ (P.length_pos l)).mpr ht.2.le⟩
  have hsn : s / P.length k ≠ 1 := ((div_lt_one₀ (P.length_pos k)).mpr hs.2).ne
  have htn : t / P.length l ≠ 1 := ((div_lt_one₀ (P.length_pos l)).mpr ht.2).ne
  rw [P.point_eq_segment, P.point_eq_segment] at he
  rcases k with ⟨b, i⟩
  rcases l with ⟨b', j⟩
  change b = b' at hLip
  subst b'
  cases b <;> fin_cases i <;> fin_cases j
  · rfl
  · exact (hsn (P.lower.segments_meet_only_bridge hs' ht'
      (by simpa [attachment, bridge, Fin.ext_iff] using he)).1).elim
  · exact (htn (P.lower.segments_meet_only_bridge ht' hs'
      (by simpa [attachment, bridge, Fin.ext_iff] using he.symm)).1).elim
  · rfl
  · rfl
  · exact (hsn (P.upper.segments_meet_only_bridge hs' ht'
      (by simpa [attachment, bridge, Fin.ext_iff] using he)).1).elim
  · exact (htn (P.upper.segments_meet_only_bridge ht' hs'
      (by simpa [attachment, bridge, Fin.ext_iff] using he.symm)).1).elim
  · rfl

private theorem eq_circle_piece_of_mem_spheres (hr : r < 1/2) {i j : Fin 2} {z : ℂ}
    (hi : z ∈ sphere (center i) r) (hj : z ∈ sphere (center j) r) : i = j := by
  have hi' : ‖z - center i‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hi
  have hj' : ‖z - center j‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hj
  have h := norm_sub_le (z - center i) (z - center j)
  rw [hi', hj', show z - center i - (z - center j) = center j - center i by ring] at h
  fin_cases i <;> fin_cases j
  · rfl
  · change ‖center 1 - center 0‖ ≤ r + r at h
    have hn : ‖center 1 - center 0‖ = 1 := by simp
    rw [hn] at h
    linarith
  · change ‖center 0 - center 1‖ ≤ r + r at h
    have hn : ‖center 0 - center 1‖ = 1 := by simp
    rw [hn] at h
    linarith
  · rfl

theorem eq_errorPieces_of_mem_of_notMem_vertices
    {i j : Sum (Fin 2) Piece} {z : ℂ} (hi : z ∈ P.errorPieceSupport i)
    (hj : z ∈ P.errorPieceSupport j) (hv : z ∉ P.errorVertices) : i = j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (eq_circle_piece_of_mem_spheres P.upper.radius_lt_half hi hj)
    | inr j =>
      obtain ⟨t, ht, rfl⟩ := hj
      exact (P.point_notMem_circle_of_pos j i
        (Ioo_subset_Ioc_self (P.strict_parameter_of_point_notMem_errorVertices j ht hv)) hi).elim
  | inr i =>
    cases j with
    | inl j =>
      obtain ⟨s, hs, rfl⟩ := hi
      exact (P.point_notMem_circle_of_pos i j
        (Ioo_subset_Ioc_self (P.strict_parameter_of_point_notMem_errorVertices i hs hv)) hj).elim
    | inr j =>
      obtain ⟨s, hs, hsEq⟩ := hi
      obtain ⟨t, ht, htEq⟩ := hj
      exact congrArg Sum.inr (P.eq_piece_of_point_eq
        (P.strict_parameter_of_point_notMem_errorVertices i hs (hsEq ▸ hv))
        (P.strict_parameter_of_point_notMem_errorVertices j ht (htEq ▸ hv))
        (hsEq.trans htEq.symm))

/-- Away from the vertices, the other closed contour supports can be removed
in a full open neighborhood of the point. -/
theorem exists_isOpen_errorContour_iff_pieceSupport
    {i : Sum (Fin 2) Piece} {z : ℂ} (hi : z ∈ P.errorPieceSupport i)
    (hv : z ∉ P.errorVertices) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, w ∈ P.errorContour ↔ w ∈ P.errorPieceSupport i := by
  let K := ⋃ j : {j : Sum (Fin 2) Piece // j ≠ i}, P.errorPieceSupport j.1
  have hc : IsClosed K := isClosed_iUnion_of_finite fun j =>
    (P.isCompact_errorPieceSupport j.1).isClosed
  refine ⟨Kᶜ, hc.isOpen_compl, ?_, ?_⟩
  · intro hzK
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzK
    exact j.2 (P.eq_errorPieces_of_mem_of_notMem_vertices hj hi hv)
  · intro w hw
    rw [P.errorContour_eq_iUnion_pieceSupport]
    constructor
    · intro hwG
      obtain ⟨j, hj⟩ := mem_iUnion.mp hwG
      by_cases h : j = i
      · exact h ▸ hj
      · exact (hw (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)).elim
    · exact fun h => mem_iUnion.mpr ⟨i, h⟩

theorem exists_isOpen_errorContour_iff_sphere {j : Fin 2} {z : ℂ}
    (hz : z ∈ sphere (center j) r) (hv : z ∉ P.errorVertices) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, w ∈ P.errorContour ↔ w ∈ sphere (center j) r :=
  P.exists_isOpen_errorContour_iff_pieceSupport (i := Sum.inl j) hz hv

/-- A straight piece agrees locally with its full supporting affine line,
with strict arclength coordinates throughout the chosen neighborhood. -/
theorem exists_isOpen_errorContour_iff_affine_line {k : Piece} {z : ℂ}
    (hz : z ∈ P.segmentSupport k) (hv : z ∉ P.errorVertices) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, (w ∈ P.errorContour ↔ ((w - P.attachment k) / P.direction k).im = 0) ∧
        ((w - P.attachment k) / P.direction k).re ∈ Ioo 0 (P.length k) := by
  obtain ⟨U, hU, hzU, hUeq⟩ := P.exists_isOpen_errorContour_iff_pieceSupport (i := Sum.inr k) hz hv
  let f : ℂ → ℝ := fun w => ((w - P.attachment k) / P.direction k).re
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hzf : f z ∈ Ioo 0 (P.length k) := by
    obtain ⟨s, hs, rfl⟩ := hz
    simpa only [f, P.point_affine_coordinate, Complex.ofReal_re] using
      P.strict_parameter_of_point_notMem_errorVertices k hs hv
  refine ⟨U ∩ f ⁻¹' Ioo 0 (P.length k), hU.inter (isOpen_Ioo.preimage hf), ⟨hzU, hzf⟩, ?_⟩
  intro w hw
  refine ⟨(hUeq w hw.1).trans ?_, hw.2⟩
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [P.point_affine_coordinate, Complex.ofReal_im]
  · intro h
    exact ⟨f w, Ioo_subset_Icc_self hw.2, P.point_of_affine_coordinate h⟩

end PainleveOrthogonalSymplectic.JacobiExteriorContour
