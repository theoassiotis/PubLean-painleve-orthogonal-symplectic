import PainleveOrthogonalSymplectic.JacobiFiniteLensGeometry
import PainleveOrthogonalSymplectic.JacobiLeftLensSectorGeometry
import PainleveOrthogonalSymplectic.JacobiRightIntervalTrace
import PainleveOrthogonalSymplectic.JacobiPhysicalCircleTraces
import Mathlib.Tactic

/-! The actual graph regions below the exterior polygonal Jacobi lips.
The finite endpoint disks are removed only in `jacobiPolygonLensRegion`;
`jacobiPolygonLensStrip` records the untruncated graph region. -/
open Complex Filter Set Metric
open scoped Real Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace PainleveOrthogonalSymplectic

/-- Affine height through two points with distinct real projections. -/
def jacobiPolygonLineHeight (p q : ℂ) (x : ℝ) : ℝ :=
  p.im + (x-p.re)*(q.im-p.im)/(q.re-p.re)

/-- The graph of the actual two polygon edges, joined at the common bridge. -/
def jacobiPolygonLensHeight (r σ : ℝ) (z₀ z₁ : ℂ) (x : ℝ) : ℝ :=
  if x ≤ 1/2 then jacobiPolygonLineHeight z₀ (jacobiLensBridge r σ) x
  else jacobiPolygonLineHeight (jacobiLensBridge r σ) z₁ x

/-- The bounded open strip between the interval and the polygon graph. -/
def jacobiPolygonLensStrip (r σ : ℝ) (z₀ z₁ : ℂ) : Set ℂ :=
  {z | z₀.re < z.re ∧ z.re < z₁.re ∧ 0 < σ*z.im ∧
    σ*z.im < σ*jacobiPolygonLensHeight r σ z₀ z₁ z.re}

/-- The exterior part of the actual graph strip, outside both closed disks. -/
def jacobiPolygonLensRegion (r σ : ℝ) (z₀ z₁ : ℂ) : Set ℂ :=
  jacobiPolygonLensStrip r σ z₀ z₁ ∩ {z | r < ‖z‖ ∧ r < ‖z-1‖}

/-- Both polygon edges are parameterized from left to right. -/
def jacobiPolygonLensEdge (r σ : ℝ) (z₀ z₁ : ℂ) (i : Fin 2) (t : ℝ) : ℂ :=
  if i=0 then jacobiLensSegment z₀ (jacobiLensBridge r σ) t
  else jacobiLensSegment (jacobiLensBridge r σ) z₁ t

/-- Left-to-right edge direction. -/
def jacobiPolygonLensEdgeDirection (r σ : ℝ) (z₀ z₁ : ℂ) (i : Fin 2) : ℂ :=
  if i=0 then jacobiLensBridge r σ-z₀ else z₁-jacobiLensBridge r σ

/-- Interior/exterior Euclidean half-planes of an oriented polygon edge.
The upper interior is its right side; the lower interior its left side. -/
def jacobiPolygonLensEdgeSide (σ : ℝ) (d ζ : ℂ) (inside : Bool) : Set ℂ :=
  {z | if inside then σ*(conj d*(z-ζ)).im < 0 else 0 < σ*(conj d*(z-ζ)).im}

private theorem lineHeight_at_segment {p q : ℂ} (hpq : p.re ≠ q.re) (t : ℝ) :
    jacobiPolygonLineHeight p q (jacobiLensSegment p q t).re =
      (jacobiLensSegment p q t).im := by
  simp only [jacobiPolygonLineHeight,jacobiLensSegment,add_re,mul_re,sub_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_im,mul_im,sub_im,zero_add]
  field_simp
  <;> ring

private theorem lineHeight_cross {p q ζ z : ℂ} (hpq : p.re ≠ q.re)
    (hζ : jacobiPolygonLineHeight p q ζ.re = ζ.im) :
    (conj (q-p)*(z-ζ)).im = (q.re-p.re)*(z.im-jacobiPolygonLineHeight p q z.re) := by
  simp only [jacobiPolygonLineHeight] at hζ ⊢
  simp only [mul_im,conj_re,conj_im,sub_re,sub_im]
  field_simp at hζ ⊢
  nlinarith

private theorem lineHeight_continuous (p q : ℂ) : Continuous (jacobiPolygonLineHeight p q) := by
  unfold jacobiPolygonLineHeight
  fun_prop

private theorem bridge_lineHeight {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) :
    jacobiPolygonLineHeight z₀ (jacobiLensBridge r σ) (1/2) = σ*(r+1) ∧
    jacobiPolygonLineHeight (jacobiLensBridge r σ) z₁ (1/2) = σ*(r+1) := by
  have hh : z₀.re ≠ (jacobiLensBridge r σ).re := by
    rw [jacobiLensBridge_re]; linarith [h.left_re_lt,h.radius_lt_half]
  constructor
  · simpa using lineHeight_at_segment hh 1
  · simp [jacobiPolygonLineHeight]

theorem continuous_jacobiPolygonLensHeight {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) :
    Continuous (jacobiPolygonLensHeight r σ z₀ z₁) := by
  unfold jacobiPolygonLensHeight
  apply Continuous.if_le (lineHeight_continuous _ _) (lineHeight_continuous _ _)
    continuous_id continuous_const
  intro x hx
  simp only [id_eq] at hx
  rw [hx, (bridge_lineHeight h).1, (bridge_lineHeight h).2]

theorem isOpen_jacobiPolygonLensStrip {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) : IsOpen (jacobiPolygonLensStrip r σ z₀ z₁) := by
  unfold jacobiPolygonLensStrip
  apply IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
  apply IsOpen.inter (isOpen_lt Complex.continuous_re continuous_const)
  apply IsOpen.inter (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  exact isOpen_lt (continuous_const.mul Complex.continuous_im)
    (continuous_const.mul (continuous_jacobiPolygonLensHeight h |>.comp Complex.continuous_re))

theorem isOpen_jacobiPolygonLensRegion {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) : IsOpen (jacobiPolygonLensRegion r σ z₀ z₁) :=
  (isOpen_jacobiPolygonLensStrip h).inter ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))

/-- The sign of every point in the strip is the selected physical half-plane. -/
theorem jacobiPolygonLensRegion_signed_im {r σ : ℝ} {z₀ z₁ z : ℂ}
    (hz : z ∈ jacobiPolygonLensRegion r σ z₀ z₁) : 0 < σ*z.im := hz.1.2.2.1

theorem disjoint_jacobiPolygonLensRegions (r : ℝ) (u₀ u₁ l₀ l₁ : ℂ) :
    Disjoint (jacobiPolygonLensRegion r 1 u₀ u₁) (jacobiPolygonLensRegion r (-1) l₀ l₁) := by
  apply Set.disjoint_left.mpr
  intro z hu hl
  have h1 := jacobiPolygonLensRegion_signed_im hu
  have h2 := jacobiPolygonLensRegion_signed_im hl
  norm_num at h1 h2
  linarith

/-- Strict constraints shared by both sides of each exterior edge. -/
def jacobiPolygonLensBase (r σ : ℝ) (z₀ z₁ : ℂ) : Set ℂ :=
  {z | z₀.re < z.re ∧ z.re < z₁.re ∧ 0 < σ*z.im ∧ r < ‖z‖ ∧ r < ‖z-1‖}

private theorem isOpen_polygonBase (r σ : ℝ) (z₀ z₁ : ℂ) :
    IsOpen (jacobiPolygonLensBase r σ z₀ z₁) := by
  unfold jacobiPolygonLensBase
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)).inter
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))))

private theorem segment_reverse (p q : ℂ) (t : ℝ) :
    jacobiLensSegment p q t = jacobiLensSegment q p (1-t) := by
  simp only [jacobiLensSegment,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem jacobiPolygonLensEdgeDirection_re_pos {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (i : Fin 2) :
    0 < (jacobiPolygonLensEdgeDirection r σ z₀ z₁ i).re := by
  fin_cases i <;> simp [jacobiPolygonLensEdgeDirection] <;>
    linarith [h.left_re_lt,h.right_re_gt,h.radius_lt_half]

theorem jacobiPolygonLensEdge_mem_base {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    jacobiPolygonLensEdge r σ z₀ z₁ i t ∈ jacobiPolygonLensBase r σ z₀ z₁ := by
  have hLeft : z₀.re < 1/2 := by linarith [h.left_re_lt,h.radius_lt_half]
  have hRight : 1/2 < z₁.re := by linarith [h.right_re_gt,h.radius_lt_half]
  have ht0 := ht.1
  have ht1 := ht.2
  fin_cases i
  · change jacobiLensSegment z₀ (jacobiLensBridge r σ) t ∈ jacobiPolygonLensBase r σ z₀ z₁
    dsimp only [jacobiPolygonLensBase,Set.mem_setOf_eq]
    have hside := h.real_sides ⟨ht.1.le,ht.2.le⟩
    have him := (h.signed_im_pos ⟨ht.1.le,ht.2.le⟩).1
    have hn := (h.outside_own_circles ht.1).1
    have hn' := (h.distance_other_center ⟨ht.1.le,ht.2.le⟩).1
    refine ⟨?_,by linarith [hside.1],him,hn,by linarith [h.radius_lt_half]⟩
    simp only [jacobiLensSegment,add_re,mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,sub_re,jacobiLensBridge_re]
    nlinarith
  · have ht' : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hside := h.real_sides ht'
    have him := (h.signed_im_pos ht').2
    have hn := (h.outside_own_circles (t := 1-t) (by linarith [ht.2])).2
    have hn' := (h.distance_other_center ht').2
    change jacobiLensSegment (jacobiLensBridge r σ) z₁ t ∈ _
    rw [segment_reverse]
    dsimp only [jacobiPolygonLensBase,Set.mem_setOf_eq]
    refine ⟨by linarith [hside.2],?_,him,by linarith [h.radius_lt_half],hn⟩
    simp only [jacobiLensSegment,add_re,mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,sub_re,jacobiLensBridge_re]
    nlinarith

/-- At every nonvertex point the actual graph coincides locally with its
single affine edge, and its signed height difference is the oriented cross product. -/
theorem eventually_jacobiPolygonLensHeight_cross {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r σ z₀ z₁ i t
    let d := jacobiPolygonLensEdgeDirection r σ z₀ z₁ i
    ∀ᶠ z in 𝓝 ζ,
      σ*(conj d*(z-ζ)).im = d.re*(σ*z.im-σ*jacobiPolygonLensHeight r σ z₀ z₁ z.re) := by
  have hLeft : z₀.re < 1/2 := by linarith [h.left_re_lt,h.radius_lt_half]
  have hRight : 1/2 < z₁.re := by linarith [h.right_re_gt,h.radius_lt_half]
  have ht0 := ht.1
  have ht1 := ht.2
  fin_cases i
  · have hζ : (jacobiLensSegment z₀ (jacobiLensBridge r σ) t).re < 1/2 := by
      simp only [jacobiLensSegment,add_re,mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,sub_re,jacobiLensBridge_re]
      nlinarith
    have he := Complex.continuous_re.continuousAt.tendsto.eventually (Iio_mem_nhds hζ)
    filter_upwards [he] with z hz
    change σ*(conj (jacobiLensBridge r σ-z₀)*(z-jacobiLensSegment z₀ (jacobiLensBridge r σ) t)).im = _
    rw [lineHeight_cross (by simpa using ne_of_lt hLeft) (lineHeight_at_segment (by simpa using ne_of_lt hLeft) t)]
    rw [show jacobiPolygonLensHeight r σ z₀ z₁ z.re =
      jacobiPolygonLineHeight z₀ (jacobiLensBridge r σ) z.re from if_pos hz.le]
    simp [jacobiPolygonLensEdgeDirection]
    ring
  · have hζ : 1/2 < (jacobiLensSegment (jacobiLensBridge r σ) z₁ t).re := by
      simp only [jacobiLensSegment,add_re,mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,sub_re,jacobiLensBridge_re]
      nlinarith
    have he := Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds hζ)
    filter_upwards [he] with z hz
    change σ*(conj (z₁-jacobiLensBridge r σ)*(z-jacobiLensSegment (jacobiLensBridge r σ) z₁ t)).im = _
    rw [lineHeight_cross (by simpa using ne_of_lt hRight) (lineHeight_at_segment (by simpa using ne_of_lt hRight) t)]
    rw [show jacobiPolygonLensHeight r σ z₀ z₁ z.re =
      jacobiPolygonLineHeight (jacobiLensBridge r σ) z₁ z.re from if_neg (not_le.mpr hz)]
    simp [jacobiPolygonLensEdgeDirection]
    ring

/-- Local side coherence for the graph region at every open polygon edge. -/
theorem eventually_mem_jacobiPolygonLensRegion_iff {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r σ z₀ z₁ i t
    let d := jacobiPolygonLensEdgeDirection r σ z₀ z₁ i
    ∀ᶠ z in 𝓝 ζ, z ∈ jacobiPolygonLensRegion r σ z₀ z₁ ↔
      z ∈ jacobiPolygonLensEdgeSide σ d ζ true := by
  have hd := jacobiPolygonLensEdgeDirection_re_pos h i
  filter_upwards [(isOpen_polygonBase r σ z₀ z₁).mem_nhds (jacobiPolygonLensEdge_mem_base h i ht),
    eventually_jacobiPolygonLensHeight_cross h i ht] with z hz hc
  rcases hz with ⟨h0,h1,h2,h3,h4⟩
  change (_ ∧ _) ↔ σ*(conj _*(z-_)).im < 0
  rw [hc]
  simp only [jacobiPolygonLensStrip,Set.mem_setOf_eq,h0,h1,h2,h3,h4,true_and,and_true]
  constructor <;> intro hh <;> nlinarith

/-- Exact interior-side eventual membership used by finite error traces. -/
theorem eventually_jacobiPolygonLensRegion_inside {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r σ z₀ z₁ i t
    let d := jacobiPolygonLensEdgeDirection r σ z₀ z₁ i
    ∀ᶠ z in 𝓝[jacobiPolygonLensEdgeSide σ d ζ true] ζ,
      z ∈ jacobiPolygonLensRegion r σ z₀ z₁ := by
  filter_upwards [(eventually_mem_jacobiPolygonLensRegion_iff h i ht).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hs
  exact hz.mpr hs

/-- Exact exterior-side eventual exclusion used by finite error traces. -/
theorem eventually_jacobiPolygonLensRegion_outside {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r σ z₀ z₁ i t
    let d := jacobiPolygonLensEdgeDirection r σ z₀ z₁ i
    ∀ᶠ z in 𝓝[jacobiPolygonLensEdgeSide σ d ζ false] ζ,
      z ∉ jacobiPolygonLensRegion r σ z₀ z₁ := by
  filter_upwards [(eventually_mem_jacobiPolygonLensRegion_iff h i ht).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hs
  intro hmem
  have hneg := hz.mp hmem
  simp [jacobiPolygonLensEdgeSide] at hneg hs
  linarith

private theorem lineHeight_signed_bounds {p q : ℂ} {σ x : ℝ}
    (hpq : p.re < q.re) (hx : x ∈ Icc p.re q.re) :
    min (σ*p.im) (σ*q.im) ≤ σ*jacobiPolygonLineHeight p q x ∧
    σ*jacobiPolygonLineHeight p q x ≤ max (σ*p.im) (σ*q.im) := by
  let u := (x-p.re)/(q.re-p.re)
  have hden : 0 < q.re-p.re := sub_pos.mpr hpq
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have hu1 : u ≤ 1 := (div_le_one hden).mpr (by linarith [hx.2])
  have he : σ*jacobiPolygonLineHeight p q x = (1-u)*(σ*p.im)+u*(σ*q.im) := by
    dsimp [jacobiPolygonLineHeight,u]
    field_simp
    ring
  rw [he]
  constructor
  · have h0 := mul_nonneg (sub_nonneg.mpr hu1)
      (sub_nonneg.mpr (min_le_left (σ*p.im) (σ*q.im)))
    have h1 := mul_nonneg hu0 (sub_nonneg.mpr (min_le_right (σ*p.im) (σ*q.im)))
    nlinarith
  · have h0 := mul_nonneg (sub_nonneg.mpr hu1)
      (sub_nonneg.mpr (le_max_left (σ*p.im) (σ*q.im)))
    have h1 := mul_nonneg hu0 (sub_nonneg.mpr (le_max_right (σ*p.im) (σ*q.im)))
    nlinarith

/-- Signed height is positive throughout the actual interval below the graph,
and uniformly bounded by the attachment and bridge heights. -/
theorem jacobiPolygonLensHeight_signed_bounds {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) {x : ℝ} (hx : x ∈ Icc z₀.re z₁.re) :
    0 < σ*jacobiPolygonLensHeight r σ z₀ z₁ x ∧
    σ*jacobiPolygonLensHeight r σ z₀ z₁ x ≤
      max (max (σ*z₀.im) (σ*z₁.im)) (r+1) := by
  have hLeft : z₀.re < (jacobiLensBridge r σ).re := by
    simp only [jacobiLensBridge_re]; linarith [h.left_re_lt,h.radius_lt_half]
  have hRight : (jacobiLensBridge r σ).re < z₁.re := by
    simp only [jacobiLensBridge_re]; linarith [h.right_re_gt,h.radius_lt_half]
  have hσ : σ^2 = 1 := by rw [←sq_abs,h.sign_abs]; norm_num
  have hB : σ*(jacobiLensBridge r σ).im = r+1 := by
    rw [jacobiLensBridge_im]
    calc σ*(σ*(r+1)) = σ^2*(r+1) := by ring
         _ = r+1 := by rw [hσ,one_mul]
  by_cases hh : x ≤ 1/2
  · rw [show jacobiPolygonLensHeight r σ z₀ z₁ x =
      jacobiPolygonLineHeight z₀ (jacobiLensBridge r σ) x from if_pos hh]
    have hb := lineHeight_signed_bounds (σ := σ) hLeft ⟨hx.1,by simpa using hh⟩
    rw [hB] at hb
    exact ⟨(lt_min h.left_signed_im_pos (by linarith [h.radius_pos])).trans_le hb.1,
      hb.2.trans (max_le_max (le_max_left _ _) le_rfl)⟩
  · rw [show jacobiPolygonLensHeight r σ z₀ z₁ x =
      jacobiPolygonLineHeight (jacobiLensBridge r σ) z₁ x from if_neg hh]
    have hb := lineHeight_signed_bounds (σ := σ) hRight ⟨by simpa using (not_le.mp hh).le,hx.2⟩
    rw [hB] at hb
    refine ⟨(lt_min (by linarith [h.radius_pos]) h.right_signed_im_pos).trans_le hb.1,?_⟩
    exact hb.2.trans (max_le (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _)))

/-- Exact interval-side membership away from the two matching disks. -/
theorem eventually_jacobiPolygonLensRegion_interval {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) {x : ℝ} (hx : x ∈ Ioo r (1-r)) :
    ∀ᶠ z in 𝓝[{z : ℂ | 0 < σ*z.im}] (x:ℂ),
      z ∈ jacobiPolygonLensRegion r σ z₀ z₁ := by
  have hx0 : 0 < x := h.radius_pos.trans hx.1
  have hx1 : x < 1 := by linarith [h.radius_pos,hx.2]
  have hxL : z₀.re < x := h.left_re_lt.trans hx.1
  have hxR : x < z₁.re := hx.2.trans h.right_re_gt
  have hg := (jacobiPolygonLensHeight_signed_bounds h ⟨hxL.le,hxR.le⟩).1
  let U : Set ℂ := {z | z₀.re < z.re ∧ z.re < z₁.re ∧
    σ*z.im < σ*jacobiPolygonLensHeight r σ z₀ z₁ z.re ∧ r < ‖z‖ ∧ r < ‖z-1‖}
  have hU : IsOpen U := by
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt (continuous_const.mul Complex.continuous_im)
          (continuous_const.mul ((continuous_jacobiPolygonLensHeight h).comp Complex.continuous_re))).inter
          ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))))
  have hxU : (x:ℂ) ∈ U := by
    refine ⟨hxL,hxR,?_,?_,?_⟩
    · simpa using hg
    · simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0] using hx.1
    · rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hx1)]
      linarith [hx.2]
  have heU : ∀ᶠ z in 𝓝 (x:ℂ), z ∈ U := hU.mem_nhds hxU
  filter_upwards [heU.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hs
  exact ⟨⟨hz.1,hz.2.1,hs,hz.2.2.1⟩,hz.2.2.2⟩

/-- The exact pair of full half-plane eventual sets consumed by finite
Jacobi interval jump cancellation and gluing. -/
theorem jacobiPolygonLensRegions_interval_filters {r : ℝ} {u₀ u₁ l₀ l₁ : ℂ}
    (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (hl : JacobiLensAttachmentPair r (-1) l₀ l₁)
    {x : ℝ} (hx : x ∈ Ioo r (1-r)) :
    (∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (x:ℂ), z ∈ jacobiPolygonLensRegion r 1 u₀ u₁) ∧
    (∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] (x:ℂ),
      z ∉ jacobiPolygonLensRegion r 1 u₀ u₁ ∧ z ∈ jacobiPolygonLensRegion r (-1) l₀ l₁) := by
  refine ⟨by simpa using eventually_jacobiPolygonLensRegion_interval hu hx,?_⟩
  have hh : ∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] (x:ℂ), z ∈ jacobiPolygonLensRegion r (-1) l₀ l₁ := by
    simpa using eventually_jacobiPolygonLensRegion_interval hl hx
  filter_upwards [hh,self_mem_nhdsWithin] with z hz hs
  refine ⟨?_,hz⟩
  intro hmem
  have hpos := jacobiPolygonLensRegion_signed_im hmem
  change z.im < 0 at hs
  simp only [one_mul] at hpos
  linarith

/-- The full graph region is bounded, an exact input to normalization of the
finite Jacobi error at infinity. -/
theorem isBounded_jacobiPolygonLensStrip {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) : Bornology.IsBounded (jacobiPolygonLensStrip r σ z₀ z₁) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨1+max (max (σ*z₀.im) (σ*z₁.im)) (r+1),fun z hz => ?_⟩
  have hre0 : 0 < z.re := h.left_re_pos.trans hz.1
  have hre1 : z.re < 1 := hz.2.1.trans h.right_re_lt_one
  have him : |z.im| = σ*z.im := by
    calc |z.im| = |σ*z.im| := by rw [abs_mul,h.sign_abs,one_mul]
         _ = σ*z.im := abs_of_pos hz.2.2.1
  calc
    ‖z‖ ≤ |z.re|+|z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ _ := by
      rw [abs_of_pos hre0,him]
      have hg := (jacobiPolygonLensHeight_signed_bounds h ⟨hz.1.le,hz.2.1.le⟩).2
      linarith [hz.2.2.2]

theorem isBounded_jacobiPolygonLensRegion {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) : Bornology.IsBounded (jacobiPolygonLensRegion r σ z₀ z₁) :=
  (isBounded_jacobiPolygonLensStrip h).subset inter_subset_left

/-- Both Euclidean half-plane filters used at an edge are nontrivial. -/
theorem nhdsWithin_jacobiPolygonLensEdgeSide_neBot {σ : ℝ} (hσ : σ ≠ 0)
    {d : ℂ} (hd : d ≠ 0) (ζ : ℂ) (inside : Bool) :
    (𝓝[jacobiPolygonLensEdgeSide σ d ζ inside] ζ).NeBot := by
  let v : ℂ := ((if inside then -σ else σ : ℝ):ℂ)*I*d
  let p : ℝ → ℂ := fun s => ζ+(s:ℂ)*v
  have hp : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 ζ) := by
    have hc : Continuous p := by dsimp [p]; fun_prop
    have hp0 : Tendsto p (𝓝 (0:ℝ)) (𝓝 (p 0)) := hc.continuousAt.tendsto
    simpa [p] using hp0.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hm : ∀ᶠ s in 𝓝[>] (0:ℝ), p s ∈ jacobiPolygonLensEdgeSide σ d ζ inside := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
    change 0 < s at hs
    have he : σ*(conj d*(p s-ζ)).im =
        (if inside then -s else s)*σ^2*Complex.normSq d := by
      cases inside <;> simp [p,v,mul_im,mul_re,Complex.normSq_apply] <;> ring
    have hpos : 0 < s*σ^2*Complex.normSq d :=
      mul_pos (mul_pos hs (sq_pos_of_ne_zero hσ)) (Complex.normSq_pos.mpr hd)
    unfold jacobiPolygonLensEdgeSide
    cases inside <;> simp only [Bool.false_eq_true,↓reduceIte,Set.mem_setOf_eq] at he ⊢ <;>
      rw [he] <;> nlinarith
  exact (tendsto_nhdsWithin_iff.mpr ⟨hp,hm⟩).neBot

/-- Nonvacuity specialized to the actual two polygon edges. -/
theorem jacobiPolygonLensEdgeSide_neBot {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (i : Fin 2) (t : ℝ) (inside : Bool) :
    (𝓝[jacobiPolygonLensEdgeSide σ (jacobiPolygonLensEdgeDirection r σ z₀ z₁ i)
      (jacobiPolygonLensEdge r σ z₀ z₁ i t) inside]
      (jacobiPolygonLensEdge r σ z₀ z₁ i t)).NeBot := by
  apply nhdsWithin_jacobiPolygonLensEdgeSide_neBot
  · intro he
    have hs := h.sign_abs
    simp [he] at hs
  · intro he
    have hp := jacobiPolygonLensEdgeDirection_re_pos h i
    simp [he] at hp

/-- Every edge point has a full neighborhood in the physical off-cut domain
and outside both matching disks, exactly as required by exterior error traces. -/
theorem eventually_jacobiPolygonLensEdge_outer {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∀ᶠ z in 𝓝 (jacobiPolygonLensEdge r σ z₀ z₁ i t),
      z ∈ jacobiOuterDomain ∧ z ∉ Metric.ball (0:ℂ) r ∧ z ∉ Metric.ball (1:ℂ) r := by
  have hb := jacobiPolygonLensEdge_mem_base h i ht
  have he : ∀ᶠ z in 𝓝 (jacobiPolygonLensEdge r σ z₀ z₁ i t),
      z ∈ jacobiPolygonLensBase r σ z₀ z₁ := (isOpen_polygonBase _ _ _ _).mem_nhds hb
  filter_upwards [he] with z hz
  refine ⟨Or.inl ?_,?_,?_⟩
  · intro hi; have hh := hz.2.2.1; simp [hi] at hh
  · simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hz.2.2.2.1.le
  · simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hz.2.2.2.2.le

private theorem eventually_not_opposite_region {r σ : ℝ} {q₀ q₁ ζ : ℂ}
    (hζ : 0 < σ*ζ.im) : ∀ᶠ z in 𝓝 ζ,
      z ∉ jacobiPolygonLensRegion r (-σ) q₀ q₁ := by
  have hc : Continuous (fun z : ℂ => σ*z.im) := continuous_const.mul Complex.continuous_im
  filter_upwards [hc.continuousAt.tendsto.eventually (Ioi_mem_nhds hζ)] with z hz
  intro hm
  have hh := jacobiPolygonLensRegion_signed_im hm
  nlinarith

/-- Both region inputs for an upper exterior edge, in the exact shape used
by `jacobiFiniteError_exterior_lens_traces`. -/
theorem jacobiPolygonLensRegions_upper_edge_filters {r : ℝ} {u₀ u₁ l₀ l₁ : ℂ}
    (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r 1 u₀ u₁ i t
    let d := jacobiPolygonLensEdgeDirection r 1 u₀ u₁ i
    (∀ᶠ z in 𝓝[jacobiPolygonLensEdgeSide 1 d ζ true] ζ,
      z ∈ jacobiPolygonLensRegion r 1 u₀ u₁) ∧
    (∀ᶠ z in 𝓝[jacobiPolygonLensEdgeSide 1 d ζ false] ζ,
      z ∉ jacobiPolygonLensRegion r 1 u₀ u₁ ∧ z ∉ jacobiPolygonLensRegion r (-1) l₀ l₁) := by
  refine ⟨eventually_jacobiPolygonLensRegion_inside hu i ht,?_⟩
  have hζ := (jacobiPolygonLensEdge_mem_base hu i ht).2.2.1
  have hn := eventually_not_opposite_region (r := r) (q₀ := l₀) (q₁ := l₁) hζ
  exact (eventually_jacobiPolygonLensRegion_outside hu i ht).and (hn.filter_mono nhdsWithin_le_nhds)

/-- Both region inputs for a lower exterior edge, with the actual lower-lip sign. -/
theorem jacobiPolygonLensRegions_lower_edge_filters {r : ℝ} {u₀ u₁ l₀ l₁ : ℂ}
    (hl : JacobiLensAttachmentPair r (-1) l₀ l₁) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r (-1) l₀ l₁ i t
    let d := jacobiPolygonLensEdgeDirection r (-1) l₀ l₁ i
    (∀ᶠ z in 𝓝[jacobiPolygonLensEdgeSide (-1) d ζ true] ζ,
      z ∉ jacobiPolygonLensRegion r 1 u₀ u₁ ∧ z ∈ jacobiPolygonLensRegion r (-1) l₀ l₁) ∧
    (∀ᶠ z in 𝓝[jacobiPolygonLensEdgeSide (-1) d ζ false] ζ,
      z ∉ jacobiPolygonLensRegion r 1 u₀ u₁ ∧ z ∉ jacobiPolygonLensRegion r (-1) l₀ l₁) := by
  have hζ := (jacobiPolygonLensEdge_mem_base hl i ht).2.2.1
  have hn : ∀ᶠ z in 𝓝 (jacobiPolygonLensEdge r (-1) l₀ l₁ i t),
      z ∉ jacobiPolygonLensRegion r 1 u₀ u₁ := by
    simpa using eventually_not_opposite_region (r := r) (q₀ := u₀) (q₁ := u₁) hζ
  exact ⟨(hn.filter_mono nhdsWithin_le_nhds).and (eventually_jacobiPolygonLensRegion_inside hl i ht),
    (hn.filter_mono nhdsWithin_le_nhds).and (eventually_jacobiPolygonLensRegion_outside hl i ht)⟩

private theorem circle_signed_height_lt {σ r : ℝ} (hσ : |σ| = 1) {p z : ℂ}
    (hp : ‖p‖=r) (hz : ‖z‖=r) (hpRe : 0 < p.re) (hRe : p.re < z.re)
    (hpIm : 0 < σ*p.im) (hzIm : 0 < σ*z.im) : σ*z.im < σ*p.im := by
  have hσsq : σ^2=1 := by rw [←sq_abs,hσ]; norm_num
  have hnorm : z.re^2+z.im^2=p.re^2+p.im^2 := by
    have hh : Complex.normSq z = Complex.normSq p := by
      rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hp,hz]
    simpa [Complex.normSq_apply,pow_two] using hh
  have hs1 : (σ*z.im)^2=z.im^2 := by rw [mul_pow,hσsq,one_mul]
  have hs2 : (σ*p.im)^2=p.im^2 := by rw [mul_pow,hσsq,one_mul]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hRe)]

private theorem attachment_signed_height_le_radius {r σ : ℝ} {p : ℂ}
    (hσ : |σ|=1) (hp : ‖p‖=r) : σ*p.im ≤ r := by
  calc σ*p.im ≤ |σ*p.im| := le_abs_self _
       _ = |p.im| := by rw [abs_mul,hσ,one_mul]
       _ ≤ ‖p‖ := Complex.abs_im_le_norm _
       _ = r := hp

/-- On the left matching circle, the actual polygon strip lies exactly on
the interval-facing side of its attachment. -/
theorem jacobiPolygonLensStrip_left_circle_iff {r σ : ℝ} {z₀ z₁ z : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (hz : ‖z‖=r) (him : 0 < σ*z.im) :
    z ∈ jacobiPolygonLensStrip r σ z₀ z₁ ↔ z₀.re < z.re := by
  refine ⟨fun hh => hh.1,fun hre => ?_⟩
  have hzr : z.re ≤ r := (Complex.re_le_norm _).trans_eq hz
  have hzhalf : z.re < 1/2 := hzr.trans_lt h.radius_lt_half
  have hzright : z.re < z₁.re := by linarith [h.right_re_gt,h.radius_lt_half]
  have himlt := circle_signed_height_lt h.sign_abs h.left_norm hz h.left_re_pos hre h.left_signed_im_pos him
  have himr := attachment_signed_height_le_radius h.sign_abs h.left_norm
  have hσsq : σ^2=1 := by rw [←sq_abs,h.sign_abs]; norm_num
  have hB : σ*(jacobiLensBridge r σ).im = r+1 := by
    rw [jacobiLensBridge_im]
    calc σ*(σ*(r+1))=σ^2*(r+1) := by ring
         _=r+1 := by rw [hσsq,one_mul]
  have hden : 0 < (jacobiLensBridge r σ).re-z₀.re := by
    rw [jacobiLensBridge_re]; linarith [h.left_re_lt,h.radius_lt_half]
  have hline : σ*z₀.im < σ*jacobiPolygonLineHeight z₀ (jacobiLensBridge r σ) z.re := by
    have he : σ*jacobiPolygonLineHeight z₀ (jacobiLensBridge r σ) z.re - σ*z₀.im =
        (z.re-z₀.re)*((r+1)-σ*z₀.im)/((jacobiLensBridge r σ).re-z₀.re) := by
      unfold jacobiPolygonLineHeight
      rw [←hB]
      ring
    have hp : 0 < (z.re-z₀.re)*((r+1)-σ*z₀.im)/((jacobiLensBridge r σ).re-z₀.re) :=
      div_pos (mul_pos (sub_pos.mpr hre) (by linarith)) hden
    linarith
  refine ⟨hre,hzright,him,?_⟩
  rw [show jacobiPolygonLensHeight r σ z₀ z₁ z.re =
    jacobiPolygonLineHeight z₀ (jacobiLensBridge r σ) z.re from if_pos hzhalf.le]
  exact himlt.trans hline

/-- The mirrored comparison on the right matching circle. -/
theorem jacobiPolygonLensStrip_right_circle_iff {r σ : ℝ} {z₀ z₁ z : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (hz : ‖z-1‖=r) (him : 0 < σ*z.im) :
    z ∈ jacobiPolygonLensStrip r σ z₀ z₁ ↔ z.re < z₁.re := by
  refine ⟨fun hh => hh.2.1,fun hre => ?_⟩
  have hzr : 1-r ≤ z.re := by
    have hh := (neg_le_abs (z-1).re).trans (Complex.abs_re_le_norm (z-1))
    rw [hz] at hh
    simp only [sub_re,one_re] at hh
    linarith
  have hzhalf : 1/2 < z.re := by linarith [h.radius_lt_half]
  have hzleft : z₀.re < z.re := by linarith [h.left_re_lt,h.radius_lt_half]
  have hnormp : ‖1-conj z₁‖=r := by
    rw [←norm_neg (1-conj z₁),neg_sub,←map_one (starRingEnd ℂ),←map_sub,norm_conj]
    exact h.right_norm
  have hnormz : ‖1-conj z‖=r := by
    rw [←norm_neg (1-conj z),neg_sub,←map_one (starRingEnd ℂ),←map_sub,norm_conj]
    exact hz
  have himlt := circle_signed_height_lt h.sign_abs hnormp hnormz
    (by simpa using sub_pos.mpr h.right_re_lt_one)
    (by simpa using sub_lt_sub_left hre 1)
    (by simpa using h.right_signed_im_pos) (by simpa using him)
  simp only [sub_im,one_im,conj_im,zero_sub,neg_neg] at himlt
  have himr : σ*z₁.im ≤ r := by
    simpa using attachment_signed_height_le_radius h.sign_abs h.right_norm
  have hσsq : σ^2=1 := by rw [←sq_abs,h.sign_abs]; norm_num
  have hB : σ*(jacobiLensBridge r σ).im = r+1 := by
    rw [jacobiLensBridge_im]
    calc σ*(σ*(r+1))=σ^2*(r+1) := by ring
         _=r+1 := by rw [hσsq,one_mul]
  have hden : 0 < z₁.re-(jacobiLensBridge r σ).re := by
    rw [jacobiLensBridge_re]; linarith [h.right_re_gt,h.radius_lt_half]
  have hline : σ*z₁.im < σ*jacobiPolygonLineHeight (jacobiLensBridge r σ) z₁ z.re := by
    have he : σ*jacobiPolygonLineHeight (jacobiLensBridge r σ) z₁ z.re - σ*z₁.im =
        (z₁.re-z.re)*((r+1)-σ*z₁.im)/(z₁.re-(jacobiLensBridge r σ).re) := by
      unfold jacobiPolygonLineHeight
      rw [←hB]
      field_simp
      ring
    have hp : 0 < (z₁.re-z.re)*((r+1)-σ*z₁.im)/(z₁.re-(jacobiLensBridge r σ).re) :=
      div_pos (mul_pos (sub_pos.mpr hre) (by linarith)) hden
    linarith
  refine ⟨hzleft,hre,him,?_⟩
  rw [show jacobiPolygonLensHeight r σ z₀ z₁ z.re =
    jacobiPolygonLineHeight (jacobiLensBridge r σ) z₁ z.re from if_neg (not_le.mpr hzhalf)]
  exact himlt.trans hline

/-- Away from an attachment, polygon membership is locally constant across
the matching circle before applying the exterior disk restriction. -/
theorem eventually_jacobiPolygonLensStrip_left_circle_iff {r σ : ℝ} {z₀ z₁ ζ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (hζ : ‖ζ‖=r)
    (him : 0 < σ*ζ.im) (hne : ζ.re ≠ z₀.re) :
    ∀ᶠ z in 𝓝 ζ, z ∈ jacobiPolygonLensStrip r σ z₀ z₁ ↔ z₀.re < ζ.re := by
  by_cases hh : z₀.re < ζ.re
  · have hm := (jacobiPolygonLensStrip_left_circle_iff h hζ him).mpr hh
    have he : ∀ᶠ z in 𝓝 ζ, z ∈ jacobiPolygonLensStrip r σ z₀ z₁ :=
      (isOpen_jacobiPolygonLensStrip h).mem_nhds hm
    filter_upwards [he] with z hz
    simp [hz,hh]
  · have hlt : ζ.re < z₀.re := lt_of_le_of_ne (not_lt.mp hh) hne
    have he := Complex.continuous_re.continuousAt.tendsto.eventually (Iio_mem_nhds hlt)
    filter_upwards [he] with z hz
    have hn : z ∉ jacobiPolygonLensStrip r σ z₀ z₁ := fun hm => (not_lt_of_ge hz.le) hm.1
    simp [hn,hh]

theorem eventually_jacobiPolygonLensStrip_right_circle_iff {r σ : ℝ} {z₀ z₁ ζ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (hζ : ‖ζ-1‖=r)
    (him : 0 < σ*ζ.im) (hne : ζ.re ≠ z₁.re) :
    ∀ᶠ z in 𝓝 ζ, z ∈ jacobiPolygonLensStrip r σ z₀ z₁ ↔ ζ.re < z₁.re := by
  by_cases hh : ζ.re < z₁.re
  · have hm := (jacobiPolygonLensStrip_right_circle_iff h hζ him).mpr hh
    have he : ∀ᶠ z in 𝓝 ζ, z ∈ jacobiPolygonLensStrip r σ z₀ z₁ :=
      (isOpen_jacobiPolygonLensStrip h).mem_nhds hm
    filter_upwards [he] with z hz
    simp [hz,hh]
  · have hlt : z₁.re < ζ.re := lt_of_le_of_ne (not_lt.mp hh) hne.symm
    have he := Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds hlt)
    filter_upwards [he] with z hz
    have hn : z ∉ jacobiPolygonLensStrip r σ z₀ z₁ := fun hm => (not_lt_of_ge hz.le) hm.2.1
    simp [hn,hh]

/-- Exterior-side lens classifier at the left circle, ready to splice to a
locally constant actual model-sector predicate inside the disk. -/
theorem eventually_jacobiPolygonLensRegion_left_circle_iff {r σ : ℝ} {z₀ z₁ ζ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (hζ : ‖ζ‖=r)
    (him : 0 < σ*ζ.im) (hne : ζ.re ≠ z₀.re) :
    ∀ᶠ z in 𝓝[{z : ℂ | r < ‖z‖}] ζ,
      z ∈ jacobiPolygonLensRegion r σ z₀ z₁ ↔ z₀.re < ζ.re := by
  have ho : r < ‖ζ-1‖ := by
    have hh := norm_sub_norm_le (1:ℂ) ζ
    rw [norm_one,hζ,norm_sub_rev] at hh
    linarith [h.radius_lt_half]
  have hc : Continuous (fun z : ℂ => ‖z-1‖) := (continuous_id.sub continuous_const).norm
  have he : ∀ᶠ z in 𝓝 ζ, r < ‖z-1‖ := hc.continuousAt.tendsto.eventually (Ioi_mem_nhds ho)
  filter_upwards [(eventually_jacobiPolygonLensStrip_left_circle_iff h hζ him hne).filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hother hs
  change (_ ∧ _) ↔ _
  simpa only [Set.mem_setOf_eq,hs,hother,and_true,true_and] using hz

/-- Exterior-side classifier at the right matching circle. -/
theorem eventually_jacobiPolygonLensRegion_right_circle_iff {r σ : ℝ} {z₀ z₁ ζ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (hζ : ‖ζ-1‖=r)
    (him : 0 < σ*ζ.im) (hne : ζ.re ≠ z₁.re) :
    ∀ᶠ z in 𝓝[{z : ℂ | r < ‖z-1‖}] ζ,
      z ∈ jacobiPolygonLensRegion r σ z₀ z₁ ↔ ζ.re < z₁.re := by
  have ho : r < ‖ζ‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (1-ζ)
    rw [norm_one,norm_sub_rev 1 ζ,hζ,sub_sub_cancel] at hh
    linarith [h.radius_lt_half]
  have he : ∀ᶠ z in 𝓝 ζ, r < ‖z‖ := continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds ho)
  filter_upwards [(eventually_jacobiPolygonLensStrip_right_circle_iff h hζ him hne).filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hother hs
  change (_ ∧ _) ↔ _
  simpa only [Set.mem_setOf_eq,hs,hother,and_true,true_and] using hz

/-- Equal real coordinates determine a point on a fixed signed semicircle. -/
theorem jacobiCircle_re_injective_on_signed_half {σ : ℝ} (hσ : σ ≠ 0)
    {p z : ℂ} (hn : ‖z‖=‖p‖) (hp : 0 < σ*p.im) (hz : 0 < σ*z.im)
    (hre : z.re=p.re) : z=p := by
  have hn' : z.re^2+z.im^2=p.re^2+p.im^2 := by
    have hh : Complex.normSq z=Complex.normSq p := by rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hn]
    simpa [Complex.normSq_apply,pow_two] using hh
  rw [hre] at hn'
  have himsq : z.im^2=p.im^2 := by linarith
  have hs : (σ*z.im)^2=(σ*p.im)^2 := by simp only [mul_pow,himsq]
  have he : σ*z.im=σ*p.im := by nlinarith
  exact Complex.ext hre (mul_left_cancel₀ hσ he)

/-- Full physical off-cut and slit-domain inputs for an exterior edge. -/
theorem jacobiPolygonLensEdge_domains {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r σ z₀ z₁ i t
    ζ ∈ jacobiOuterDomain ∧ ζ ∈ Complex.slitPlane ∧ 1-ζ ∈ Complex.slitPlane := by
  have hi : (jacobiPolygonLensEdge r σ z₀ z₁ i t).im ≠ 0 := by
    intro he
    have hh := (jacobiPolygonLensEdge_mem_base h i ht).2.2.1
    simp [he] at hh
  exact ⟨Or.inl hi,Or.inr hi,Or.inr (by simpa using neg_ne_zero.mpr hi)⟩

/-- A disk sector spliced to the actual exterior polygon on its left circle. -/
def jacobiPolygonLeftSplicedRegion (r σ : ℝ) (z₀ z₁ : ℂ) (sector : Set ℂ) : Set ℂ :=
  (Metric.ball (0:ℂ) r ∩ sector) ∪ jacobiPolygonLensRegion r σ z₀ z₁

/-- A disk sector spliced to the actual exterior polygon on its right circle. -/
def jacobiPolygonRightSplicedRegion (r σ : ℝ) (z₀ z₁ : ℂ) (sector : Set ℂ) : Set ℂ :=
  (Metric.ball (1:ℂ) r ∩ sector) ∪ jacobiPolygonLensRegion r σ z₀ z₁

/-- Exact circle seam adapter.  Only local constancy of the actual model
sector and its pointwise circle classifier remain as inputs. -/
theorem jacobiPolygonLeftSplicedRegion_circle_filters {r σ : ℝ} {z₀ z₁ ζ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (hζ : ‖ζ‖=r)
    (him : 0 < σ*ζ.im) (hne : ζ.re ≠ z₀.re) {sector : Set ℂ}
    (hsector : ∀ᶠ z in 𝓝 ζ, z ∈ sector ↔ ζ ∈ sector)
    (hclass : ζ ∈ sector ↔ z₀.re < ζ.re) :
    (∀ᶠ z in 𝓝[Metric.ball (0:ℂ) r] ζ,
      z ∈ jacobiPolygonLeftSplicedRegion r σ z₀ z₁ sector ↔ ζ ∈ sector) ∧
    (∀ᶠ z in 𝓝[{z : ℂ | r < ‖z‖}] ζ,
      z ∈ jacobiPolygonLeftSplicedRegion r σ z₀ z₁ sector ↔ ζ ∈ sector) := by
  constructor
  · filter_upwards [hsector.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hs
    have hn : ‖z‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hs
    have ho : z ∉ jacobiPolygonLensRegion r σ z₀ z₁ := by
      intro hm; exact (not_lt_of_ge hn.le) hm.2.1
    simpa only [jacobiPolygonLeftSplicedRegion,Set.mem_union,Set.mem_inter_iff,hs,true_and,ho,or_false] using hz
  · filter_upwards [eventually_jacobiPolygonLensRegion_left_circle_iff h hζ him hne,
      self_mem_nhdsWithin] with z hz hs
    have hn : z ∉ Metric.ball (0:ℂ) r := by
      simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hs.le
    simpa only [jacobiPolygonLeftSplicedRegion,Set.mem_union,Set.mem_inter_iff,hn,false_and,false_or]
      using hz.trans hclass.symm

/-- The corresponding exact right matching-circle seam. -/
theorem jacobiPolygonRightSplicedRegion_circle_filters {r σ : ℝ} {z₀ z₁ ζ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (hζ : ‖ζ-1‖=r)
    (him : 0 < σ*ζ.im) (hne : ζ.re ≠ z₁.re) {sector : Set ℂ}
    (hsector : ∀ᶠ z in 𝓝 ζ, z ∈ sector ↔ ζ ∈ sector)
    (hclass : ζ ∈ sector ↔ ζ.re < z₁.re) :
    (∀ᶠ z in 𝓝[Metric.ball (1:ℂ) r] ζ,
      z ∈ jacobiPolygonRightSplicedRegion r σ z₀ z₁ sector ↔ ζ ∈ sector) ∧
    (∀ᶠ z in 𝓝[{z : ℂ | r < ‖z-1‖}] ζ,
      z ∈ jacobiPolygonRightSplicedRegion r σ z₀ z₁ sector ↔ ζ ∈ sector) := by
  constructor
  · filter_upwards [hsector.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hs
    have hn : ‖z-1‖ < r := by simpa only [Metric.mem_ball,dist_eq_norm] using hs
    have ho : z ∉ jacobiPolygonLensRegion r σ z₀ z₁ := by
      intro hm; exact (not_lt_of_ge hn.le) hm.2.2
    simpa only [jacobiPolygonRightSplicedRegion,Set.mem_union,Set.mem_inter_iff,hs,true_and,ho,or_false] using hz
  · filter_upwards [eventually_jacobiPolygonLensRegion_right_circle_iff h hζ him hne,
      self_mem_nhdsWithin] with z hz hs
    have hn : z ∉ Metric.ball (1:ℂ) r := by
      simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hs.le
    simpa only [jacobiPolygonRightSplicedRegion,Set.mem_union,Set.mem_inter_iff,hn,false_and,false_or]
      using hz.trans hclass.symm

/-- The actual upper and lower left sectors splice to the actual exterior
polygon with identical membership limits on both sides of the circle. -/
theorem exists_jacobiLeftCircle_spliced_filters :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) δ, ∀ {N : ℕ}, 0 < N →
      (∀ {u₀ u₁ ζ : ℂ}, JacobiLensAttachmentPair r 1 u₀ u₁ → ‖ζ‖ = r →
        0 < ζ.im → ζ.re ≠ u₀.re → jacobiLocalCoordinate N u₀ ∈ rhRay 2 →
        jacobiLocalCoordinate N ζ ∈ rhDomain →
        (∀ᶠ z in 𝓝[Metric.ball (0 : ℂ) r] ζ,
          z ∈ jacobiPolygonLeftSplicedRegion r 1 u₀ u₁ (jacobiLeftLensUpperSector N) ↔
            ζ ∈ jacobiLeftLensUpperSector N) ∧
        (∀ᶠ z in 𝓝[{z : ℂ | r < ‖z‖}] ζ,
          z ∈ jacobiPolygonLeftSplicedRegion r 1 u₀ u₁ (jacobiLeftLensUpperSector N) ↔
            ζ ∈ jacobiLeftLensUpperSector N)) ∧
      (∀ {l₀ l₁ ζ : ℂ}, JacobiLensAttachmentPair r (-1) l₀ l₁ → ‖ζ‖ = r →
        ζ.im < 0 → ζ.re ≠ l₀.re → jacobiLocalCoordinate N l₀ ∈ rhRay 0 →
        jacobiLocalCoordinate N ζ ∈ rhDomain →
        (∀ᶠ z in 𝓝[Metric.ball (0 : ℂ) r] ζ,
          z ∈ jacobiPolygonLeftSplicedRegion r (-1) l₀ l₁ (jacobiLeftLensLowerSector N) ↔
            ζ ∈ jacobiLeftLensLowerSector N) ∧
        (∀ᶠ z in 𝓝[{z : ℂ | r < ‖z‖}] ζ,
          z ∈ jacobiPolygonLeftSplicedRegion r (-1) l₀ l₁ (jacobiLeftLensLowerSector N) ↔
            ζ ∈ jacobiLeftLensLowerSector N)) := by
  obtain ⟨δg, hδg, hg⟩ := exists_jacobiLeftCircle_sector_iff
  obtain ⟨δa, hδa, ha⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhase.eventually_analyticAt
  refine ⟨min δg δa, lt_min hδg hδa, fun r hr N hN => ?_⟩
  have hG := hg r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ hN
  have hS {z : ℂ} (hz : ‖z‖ = r) : z ∈ Metric.sphere (0 : ℂ) r := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hz
  have hC {z : ℂ} (hz : ‖z‖ = r) : ContinuousAt (jacobiLocalCoordinate N) z := by
    have hh := ha (y := z) (by simpa only [dist_zero_right, hz] using hr.2.trans_le (min_le_right _ _))
    exact (analyticAt_const.mul hh).continuousAt
  constructor
  · intro u₀ u₁ ζ h hζ hi hne hray hd
    have hlocal := (eventually_jacobiLeftLens_sectors (hC hζ) hd).1
    have hclass := hG.1 (hS h.left_norm) (hS hζ) (by simpa using h.left_signed_im_pos) hi hray
    refine jacobiPolygonLeftSplicedRegion_circle_filters h hζ (by simpa using hi) hne hlocal ?_
    simpa only [jacobiLeftLensUpperSector, mem_preimage, mem_inter_iff, mem_ofPred_eq,
      hd, true_and] using hclass
  · intro l₀ l₁ ζ h hζ hi hne hray hd
    have hlocal := (eventually_jacobiLeftLens_sectors (hC hζ) hd).2
    have hclass := hG.2 (hS h.left_norm) (hS hζ) (by simpa using h.left_signed_im_pos) hi hray
    refine jacobiPolygonLeftSplicedRegion_circle_filters h hζ (by simpa using hi) hne hlocal ?_
    simpa only [jacobiLeftLensLowerSector, mem_preimage, mem_inter_iff, mem_ofPred_eq,
      hd, true_and] using hclass

/-- The actual right model sectors and polygon have identical membership
limits on the two sides of their matching circle. -/
theorem exists_jacobiRightCircle_spliced_filters :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) δ, ∀ {N : ℕ}, 0 < N →
      (∀ {u₀ u₁ ζ : ℂ}, JacobiLensAttachmentPair r 1 u₀ u₁ → ‖ζ-1‖=r →
        0 < ζ.im → ζ.re ≠ u₁.re → jacobiRightCoordinate N u₁ ∈ rhRay 0 →
        jacobiRightCoordinate N ζ ∈ rhDomain →
        (∀ᶠ z in 𝓝[Metric.ball (1:ℂ) r] ζ,
          z ∈ jacobiPolygonRightSplicedRegion r 1 u₀ u₁ (jacobiRightUpperModelSector N) ↔
            ζ ∈ jacobiRightUpperModelSector N) ∧
        (∀ᶠ z in 𝓝[{z : ℂ | r < ‖z-1‖}] ζ,
          z ∈ jacobiPolygonRightSplicedRegion r 1 u₀ u₁ (jacobiRightUpperModelSector N) ↔
            ζ ∈ jacobiRightUpperModelSector N)) ∧
      (∀ {l₀ l₁ ζ : ℂ}, JacobiLensAttachmentPair r (-1) l₀ l₁ → ‖ζ-1‖=r →
        ζ.im < 0 → ζ.re ≠ l₁.re → jacobiRightCoordinate N l₁ ∈ rhRay 2 →
        jacobiRightCoordinate N ζ ∈ rhDomain →
        (∀ᶠ z in 𝓝[Metric.ball (1:ℂ) r] ζ,
          z ∈ jacobiPolygonRightSplicedRegion r (-1) l₀ l₁ (jacobiRightLowerModelSector N) ↔
            ζ ∈ jacobiRightLowerModelSector N) ∧
        (∀ᶠ z in 𝓝[{z : ℂ | r < ‖z-1‖}] ζ,
          z ∈ jacobiPolygonRightSplicedRegion r (-1) l₀ l₁ (jacobiRightLowerModelSector N) ↔
            ζ ∈ jacobiRightLowerModelSector N)) := by
  obtain ⟨δg,hδg,hg⟩ := exists_jacobiRightCircle_sector_iff
  obtain ⟨δa,hδa,ha⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhaseRight.eventually_analyticAt
  refine ⟨min δg δa,lt_min hδg hδa,fun r hr N hN => ?_⟩
  have hG := hg r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ hN
  have hS {z : ℂ} (hz : ‖z-1‖=r) : z ∈ Metric.sphere (1:ℂ) r := by
    simpa only [Metric.mem_sphere,dist_eq_norm] using hz
  have hC {z : ℂ} (hz : ‖z-1‖=r) : ContinuousAt (jacobiRightCoordinate N) z := by
    have hh := ha (y := z) (by simpa only [dist_eq_norm,hz] using hr.2.trans_le (min_le_right _ _))
    exact (analyticAt_const.mul hh).continuousAt
  constructor
  · intro u₀ u₁ ζ h hζ hi hne hray hd
    have hlocal := (eventually_jacobiRightModelSector_mem_iff (ne_of_gt hi) (hC hζ) hd).mono fun _ hw => hw.1
    have hclass := hG.1 (hS h.right_norm) (hS hζ) (by simpa using h.right_signed_im_pos) hi hray
    refine jacobiPolygonRightSplicedRegion_circle_filters h hζ (by simpa using hi) hne hlocal ?_
    simpa only [jacobiRightUpperModelSector,mem_ofPred_eq,hi,true_and] using hclass
  · intro l₀ l₁ ζ h hζ hi hne hray hd
    have hlocal := (eventually_jacobiRightModelSector_mem_iff (ne_of_lt hi) (hC hζ) hd).mono fun _ hw => hw.2
    have hclass := hG.2 (hS h.right_norm) (hS hζ) (by simpa using h.right_signed_im_pos) hi hray
    refine jacobiPolygonRightSplicedRegion_circle_filters h hζ (by simpa using hi) hne hlocal ?_
    simpa only [jacobiRightLowerModelSector,mem_ofPred_eq,hi,true_and] using hclass

/-- Actual finite-error jump traces on every upper open polygon edge; all
geometric eventual-set premises are discharged by the concrete graph regions. -/
theorem jacobiPolygonFiniteError_upper_edge_traces
    {a b t r : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    (Ψ : ℂ → RHMatrix) {u₀ u₁ l₀ l₁ : ℂ}
    (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (i : Fin 2) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r 1 u₀ u₁ i s
    let d := jacobiPolygonLensEdgeDirection r 1 u₀ u₁ i
    ∃ Rin Rout : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonLensRegion r 1 u₀ u₁) (jacobiPolygonLensRegion r (-1) l₀ l₁))
        (𝓝[jacobiPolygonLensEdgeSide 1 d ζ true] ζ) (𝓝 Rin) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonLensRegion r 1 u₀ u₁) (jacobiPolygonLensRegion r (-1) l₀ l₁))
        (𝓝[jacobiPolygonLensEdgeSide 1 d ζ false] ζ) (𝓝 Rout) ∧
      Rout = Rin * jacobiFiniteErrorLensJump (n+1) a b ζ := by
  have hsets := jacobiPolygonLensRegions_upper_edge_filters (l₀ := l₀) (l₁ := l₁) hu i hs
  have hdom := jacobiPolygonLensEdge_domains hu i hs
  have he := eventually_jacobiPolygonLensEdge_outer hu i hs
  have hh := jacobiFiniteError_exterior_lens_traces ha hb ht n r Ψ
    (jacobiPolygonLensRegion r 1 u₀ u₁) (jacobiPolygonLensRegion r (-1) l₀ l₁)
    hdom.1 hdom.2.1 hdom.2.2 nhdsWithin_le_nhds nhdsWithin_le_nhds true
    hsets.1 hsets.2 (he.filter_mono nhdsWithin_le_nhds) (he.filter_mono nhdsWithin_le_nhds)
  exact ⟨_,_,hh.1,hh.2.1,hh.2.2⟩

/-- Actual finite-error jump traces on every lower open polygon edge, with
its reversed interior/exterior jump placement. -/
theorem jacobiPolygonFiniteError_lower_edge_traces
    {a b t r : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    (Ψ : ℂ → RHMatrix) {u₀ u₁ l₀ l₁ : ℂ}
    (hl : JacobiLensAttachmentPair r (-1) l₀ l₁) (i : Fin 2) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r (-1) l₀ l₁ i s
    let d := jacobiPolygonLensEdgeDirection r (-1) l₀ l₁ i
    ∃ Rin Rout : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonLensRegion r 1 u₀ u₁) (jacobiPolygonLensRegion r (-1) l₀ l₁))
        (𝓝[jacobiPolygonLensEdgeSide (-1) d ζ true] ζ) (𝓝 Rin) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonLensRegion r 1 u₀ u₁) (jacobiPolygonLensRegion r (-1) l₀ l₁))
        (𝓝[jacobiPolygonLensEdgeSide (-1) d ζ false] ζ) (𝓝 Rout) ∧
      Rin = Rout * jacobiFiniteErrorLensJump (n+1) a b ζ := by
  have hsets := jacobiPolygonLensRegions_lower_edge_filters (u₀ := u₀) (u₁ := u₁) hl i hs
  have hdom := jacobiPolygonLensEdge_domains hl i hs
  have he := eventually_jacobiPolygonLensEdge_outer hl i hs
  have hh := jacobiFiniteError_exterior_lens_traces ha hb ht n r Ψ
    (jacobiPolygonLensRegion r 1 u₀ u₁) (jacobiPolygonLensRegion r (-1) l₀ l₁)
    hdom.1 hdom.2.1 hdom.2.2 nhdsWithin_le_nhds nhdsWithin_le_nhds false
    hsets.1 hsets.2 (he.filter_mono nhdsWithin_le_nhds) (he.filter_mono nhdsWithin_le_nhds)
  exact ⟨_,_,hh.1,hh.2.1,hh.2.2⟩

/-- The full physical lens: two actual disk sectors and the exterior polygon. -/
def jacobiPolygonGlobalLensRegion (r σ : ℝ) (z₀ z₁ : ℂ) (leftSector rightSector : Set ℂ) : Set ℂ :=
  (Metric.ball (0:ℂ) r ∩ leftSector) ∪ (Metric.ball (1:ℂ) r ∩ rightSector) ∪
    jacobiPolygonLensRegion r σ z₀ z₁

def jacobiPolygonUpperLens (N : ℕ) (r : ℝ) (u₀ u₁ : ℂ) : Set ℂ :=
  jacobiPolygonGlobalLensRegion r 1 u₀ u₁ (jacobiLeftLensUpperSector N) (jacobiRightUpperModelSector N)

def jacobiPolygonLowerLens (N : ℕ) (r : ℝ) (l₀ l₁ : ℂ) : Set ℂ :=
  jacobiPolygonGlobalLensRegion r (-1) l₀ l₁ (jacobiLeftLensLowerSector N) (jacobiRightLowerModelSector N)

private theorem disks_disjoint {r : ℝ} (hr : r < 1/2) {z : ℂ}
    (h0 : ‖z‖<r) (h1 : ‖z-1‖<r) : False := by
  have hh := norm_sub_le z (z-1)
  rw [sub_sub_cancel,norm_one] at hh
  linarith

/-- Inside either endpoint disk the full lens is exactly its prescribed
actual model sector, without an assumed local support identification. -/
theorem jacobiPolygonGlobalLensRegion_left_disk_iff {r σ : ℝ} (hr : r < 1/2)
    (z₀ z₁ : ℂ) (leftSector rightSector : Set ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) r) :
    z ∈ jacobiPolygonGlobalLensRegion r σ z₀ z₁ leftSector rightSector ↔ z ∈ leftSector := by
  have hn : ‖z‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have hother : z ∉ Metric.ball (1:ℂ) r := by
    intro hm; exact disks_disjoint hr hn (by simpa only [Metric.mem_ball,dist_eq_norm] using hm)
  have hout : z ∉ jacobiPolygonLensRegion r σ z₀ z₁ := fun hm => (not_lt_of_ge hn.le) hm.2.1
  simp only [jacobiPolygonGlobalLensRegion,Set.mem_union,Set.mem_inter_iff,hz,hother,hout,
    true_and,false_and,or_false]

theorem jacobiPolygonGlobalLensRegion_right_disk_iff {r σ : ℝ} (hr : r < 1/2)
    (z₀ z₁ : ℂ) (leftSector rightSector : Set ℂ) {z : ℂ} (hz : z ∈ Metric.ball (1:ℂ) r) :
    z ∈ jacobiPolygonGlobalLensRegion r σ z₀ z₁ leftSector rightSector ↔ z ∈ rightSector := by
  have hn : ‖z-1‖<r := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
  have hother : z ∉ Metric.ball (0:ℂ) r := by
    intro hm; exact disks_disjoint hr (by simpa only [Metric.mem_ball,dist_zero_right] using hm) hn
  have hout : z ∉ jacobiPolygonLensRegion r σ z₀ z₁ := fun hm => (not_lt_of_ge hn.le) hm.2.2
  simp only [jacobiPolygonGlobalLensRegion,Set.mem_union,Set.mem_inter_iff,hz,hother,hout,
    true_and,false_and,false_or,or_false]

/-- Full lenses are bounded, so their actual finite error normalizes at infinity. -/
theorem isBounded_jacobiPolygonGlobalLensRegion {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (leftSector rightSector : Set ℂ) :
    Bornology.IsBounded (jacobiPolygonGlobalLensRegion r σ z₀ z₁ leftSector rightSector) :=
  ((Metric.isBounded_ball.subset inter_subset_left).union
    (Metric.isBounded_ball.subset inter_subset_left)).union (isBounded_jacobiPolygonLensRegion h)

/-- Near the left circle, the opposite disk is absent; this transfers the
checked one-circle seam to the full physical lens. -/
theorem eventually_jacobiPolygonGlobalLensRegion_left_circle_iff {r σ : ℝ} (hr : r < 1/2)
    (z₀ z₁ : ℂ) (leftSector rightSector : Set ℂ) {ζ : ℂ} (hζ : ‖ζ‖=r) :
    ∀ᶠ z in 𝓝 ζ,
      z ∈ jacobiPolygonGlobalLensRegion r σ z₀ z₁ leftSector rightSector ↔
        z ∈ jacobiPolygonLeftSplicedRegion r σ z₀ z₁ leftSector := by
  have ho : r < ‖ζ-1‖ := by
    have hh := norm_sub_norm_le (1:ℂ) ζ
    rw [norm_one,hζ,norm_sub_rev] at hh
    linarith
  have hc : Continuous (fun z : ℂ => ‖z-1‖) := (continuous_id.sub continuous_const).norm
  have he : ∀ᶠ z in 𝓝 ζ, r < ‖z-1‖ := hc.continuousAt.tendsto.eventually (Ioi_mem_nhds ho)
  filter_upwards [he] with z hz
  have hn : z ∉ Metric.ball (1:ℂ) r := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hz.le
  simp only [jacobiPolygonGlobalLensRegion,jacobiPolygonLeftSplicedRegion,Set.mem_union,
    Set.mem_inter_iff,hn,false_and,or_false]

theorem eventually_jacobiPolygonGlobalLensRegion_right_circle_iff {r σ : ℝ} (hr : r < 1/2)
    (z₀ z₁ : ℂ) (leftSector rightSector : Set ℂ) {ζ : ℂ} (hζ : ‖ζ-1‖=r) :
    ∀ᶠ z in 𝓝 ζ,
      z ∈ jacobiPolygonGlobalLensRegion r σ z₀ z₁ leftSector rightSector ↔
        z ∈ jacobiPolygonRightSplicedRegion r σ z₀ z₁ rightSector := by
  have ho : r < ‖ζ‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (1-ζ)
    rw [norm_one,norm_sub_rev 1 ζ,hζ,sub_sub_cancel] at hh
    linarith
  have he : ∀ᶠ z in 𝓝 ζ, r < ‖z‖ := continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds ho)
  filter_upwards [he] with z hz
  have hn : z ∉ Metric.ball (0:ℂ) r := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hz.le
  simp only [jacobiPolygonGlobalLensRegion,jacobiPolygonRightSplicedRegion,Set.mem_union,
    Set.mem_inter_iff,hn,false_and,false_or]

/-- Near every open polygon edge the full lens equals the exterior region. -/
theorem eventually_jacobiPolygonGlobalLensRegion_edge_iff {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) (leftSector rightSector : Set ℂ)
    (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∀ᶠ z in 𝓝 (jacobiPolygonLensEdge r σ z₀ z₁ i t),
      z ∈ jacobiPolygonGlobalLensRegion r σ z₀ z₁ leftSector rightSector ↔
        z ∈ jacobiPolygonLensRegion r σ z₀ z₁ := by
  filter_upwards [eventually_jacobiPolygonLensEdge_outer h i ht] with z hz
  simp only [jacobiPolygonGlobalLensRegion,Set.mem_union,Set.mem_inter_iff,hz.2.1,hz.2.2,
    false_and,false_or]

/-- The full actual lens agrees with the left disk sectors near zero. -/
theorem jacobiPolygonLenses_left_support {r : ℝ} (hr : 0<r) (hr' : r<1/2)
    (N : ℕ) (u₀ u₁ l₀ l₁ : ℂ) :
    ∀ᶠ z in 𝓝 (0:ℂ),
      (z ∈ jacobiPolygonUpperLens N r u₀ u₁ ↔ z ∈ jacobiLeftLensUpper N r) ∧
      (z ∈ jacobiPolygonLowerLens N r l₀ l₁ ↔ z ∈ jacobiLeftLensLower N r) := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
  constructor
  · simpa only [jacobiPolygonUpperLens,jacobiLeftLensUpper,Set.mem_inter_iff,hz,true_and] using
      jacobiPolygonGlobalLensRegion_left_disk_iff (σ := 1) hr' u₀ u₁
        (jacobiLeftLensUpperSector N) (jacobiRightUpperModelSector N) hz
  · simpa only [jacobiPolygonLowerLens,jacobiLeftLensLower,Set.mem_inter_iff,hz,true_and] using
      jacobiPolygonGlobalLensRegion_left_disk_iff (σ := -1) hr' l₀ l₁
        (jacobiLeftLensLowerSector N) (jacobiRightLowerModelSector N) hz

/-- The full actual lens satisfies the precise right endpoint support API. -/
theorem jacobiPolygonLenses_right_support {r : ℝ} (hr : 0<r) (hr' : r<1/2)
    (N : ℕ) (u₀ u₁ l₀ l₁ : ℂ) :
    JacobiRightModelSectorSupport N (jacobiPolygonUpperLens N r u₀ u₁) (jacobiPolygonLowerLens N r l₀ l₁) := by
  filter_upwards [Metric.ball_mem_nhds (1:ℂ) hr] with z hz _
  exact ⟨jacobiPolygonGlobalLensRegion_right_disk_iff hr' u₀ u₁ _ _ hz,
    jacobiPolygonGlobalLensRegion_right_disk_iff hr' l₀ l₁ _ _ hz⟩

private theorem transport_region_pair {A B : Set ℂ} {ζ : ℂ} {p : Prop} {l₁ l₂ : Filter ℂ}
    (h₁ : l₁ ≤ 𝓝 ζ) (h₂ : l₂ ≤ 𝓝 ζ)
    (he : ∀ᶠ z in 𝓝 ζ, z∈A ↔ z∈B)
    (hb : (∀ᶠ z in l₁, z∈B ↔ p) ∧ (∀ᶠ z in l₂, z∈B ↔ p)) :
    (∀ᶠ z in l₁, z∈A ↔ p) ∧ (∀ᶠ z in l₂, z∈A ↔ p) := by
  constructor
  · filter_upwards [he.filter_mono h₁,hb.1] with z h1 h2
    exact h1.trans h2
  · filter_upwards [he.filter_mono h₂,hb.2] with z h1 h2
    exact h1.trans h2

/-- Actual global lens membership agrees across the matching circle. -/
theorem exists_jacobiPolygonLeftCircle_global_filters :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) δ, ∀ {N : ℕ}, 0 < N →
      (∀ {u₀ u₁ ζ : ℂ}, JacobiLensAttachmentPair r 1 u₀ u₁ → ‖ζ‖ = r →
        0 < ζ.im → ζ.re ≠ u₀.re → jacobiLocalCoordinate N u₀ ∈ rhRay 2 →
        jacobiLocalCoordinate N ζ ∈ rhDomain →
        (∀ᶠ z in 𝓝[Metric.ball (0 : ℂ) r] ζ,
          z ∈ jacobiPolygonUpperLens N r u₀ u₁ ↔
            ζ ∈ jacobiLeftLensUpperSector N) ∧
        (∀ᶠ z in 𝓝[{z : ℂ | r < ‖z‖}] ζ,
          z ∈ jacobiPolygonUpperLens N r u₀ u₁ ↔
            ζ ∈ jacobiLeftLensUpperSector N)) ∧
      (∀ {l₀ l₁ ζ : ℂ}, JacobiLensAttachmentPair r (-1) l₀ l₁ → ‖ζ‖ = r →
        ζ.im < 0 → ζ.re ≠ l₀.re → jacobiLocalCoordinate N l₀ ∈ rhRay 0 →
        jacobiLocalCoordinate N ζ ∈ rhDomain →
        (∀ᶠ z in 𝓝[Metric.ball (0 : ℂ) r] ζ,
          z ∈ jacobiPolygonLowerLens N r l₀ l₁ ↔
            ζ ∈ jacobiLeftLensLowerSector N) ∧
        (∀ᶠ z in 𝓝[{z : ℂ | r < ‖z‖}] ζ,
          z ∈ jacobiPolygonLowerLens N r l₀ l₁ ↔
            ζ ∈ jacobiLeftLensLowerSector N)) := by
  obtain ⟨δ,hδ,hf⟩ := exists_jacobiLeftCircle_spliced_filters
  refine ⟨δ,hδ,fun r hr N hN => ?_⟩
  have hg := hf r hr hN
  constructor
  · intro u₀ u₁ ζ h hζ hi hne hray hd
    exact transport_region_pair nhdsWithin_le_nhds nhdsWithin_le_nhds
      (eventually_jacobiPolygonGlobalLensRegion_left_circle_iff h.radius_lt_half u₀ u₁ _ _ hζ)
      (hg.1 h hζ hi hne hray hd)
  · intro l₀ l₁ ζ h hζ hi hne hray hd
    exact transport_region_pair nhdsWithin_le_nhds nhdsWithin_le_nhds
      (eventually_jacobiPolygonGlobalLensRegion_left_circle_iff h.radius_lt_half l₀ l₁ _ _ hζ)
      (hg.2 h hζ hi hne hray hd)

/-- Actual global lens membership agrees across the matching circle. -/
theorem exists_jacobiPolygonRightCircle_global_filters :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) δ, ∀ {N : ℕ}, 0 < N →
      (∀ {u₀ u₁ ζ : ℂ}, JacobiLensAttachmentPair r 1 u₀ u₁ → ‖ζ-1‖=r →
        0 < ζ.im → ζ.re ≠ u₁.re → jacobiRightCoordinate N u₁ ∈ rhRay 0 →
        jacobiRightCoordinate N ζ ∈ rhDomain →
        (∀ᶠ z in 𝓝[Metric.ball (1:ℂ) r] ζ,
          z ∈ jacobiPolygonUpperLens N r u₀ u₁ ↔
            ζ ∈ jacobiRightUpperModelSector N) ∧
        (∀ᶠ z in 𝓝[{z : ℂ | r < ‖z-1‖}] ζ,
          z ∈ jacobiPolygonUpperLens N r u₀ u₁ ↔
            ζ ∈ jacobiRightUpperModelSector N)) ∧
      (∀ {l₀ l₁ ζ : ℂ}, JacobiLensAttachmentPair r (-1) l₀ l₁ → ‖ζ-1‖=r →
        ζ.im < 0 → ζ.re ≠ l₁.re → jacobiRightCoordinate N l₁ ∈ rhRay 2 →
        jacobiRightCoordinate N ζ ∈ rhDomain →
        (∀ᶠ z in 𝓝[Metric.ball (1:ℂ) r] ζ,
          z ∈ jacobiPolygonLowerLens N r l₀ l₁ ↔
            ζ ∈ jacobiRightLowerModelSector N) ∧
        (∀ᶠ z in 𝓝[{z : ℂ | r < ‖z-1‖}] ζ,
          z ∈ jacobiPolygonLowerLens N r l₀ l₁ ↔
            ζ ∈ jacobiRightLowerModelSector N)) := by
  obtain ⟨δ,hδ,hf⟩ := exists_jacobiRightCircle_spliced_filters
  refine ⟨δ,hδ,fun r hr N hN => ?_⟩
  have hg := hf r hr hN
  constructor
  · intro u₀ u₁ ζ h hζ hi hne hray hd
    exact transport_region_pair nhdsWithin_le_nhds nhdsWithin_le_nhds
      (eventually_jacobiPolygonGlobalLensRegion_right_circle_iff h.radius_lt_half u₀ u₁ _ _ hζ)
      (hg.1 h hζ hi hne hray hd)
  · intro l₀ l₁ ζ h hζ hi hne hray hd
    exact transport_region_pair nhdsWithin_le_nhds nhdsWithin_le_nhds
      (eventually_jacobiPolygonGlobalLensRegion_right_circle_iff h.radius_lt_half l₀ l₁ _ _ hζ)
      (hg.2 h hζ hi hne hray hd)

/-- The concrete full upper and lower lenses are disjoint. -/
theorem disjoint_jacobiPolygonLenses {r : ℝ} (hr : r<1/2) (N : ℕ) (u₀ u₁ l₀ l₁ : ℂ) :
    Disjoint (jacobiPolygonUpperLens N r u₀ u₁) (jacobiPolygonLowerLens N r l₀ l₁) := by
  apply Set.disjoint_left.mpr
  intro z hu hl
  by_cases h0 : z∈Metric.ball (0:ℂ) r
  · have hu' := (jacobiPolygonGlobalLensRegion_left_disk_iff (σ := 1) hr u₀ u₁ _ _ h0).mp hu
    have hl' := (jacobiPolygonGlobalLensRegion_left_disk_iff (σ := -1) hr l₀ l₁ _ _ h0).mp hl
    have h1 := hu'.2
    have h2 := hl'.2
    simp only [Set.mem_setOf_eq] at h1 h2
    linarith [Real.pi_pos]
  · by_cases h1 : z∈Metric.ball (1:ℂ) r
    · have hu' := (jacobiPolygonGlobalLensRegion_right_disk_iff (σ := 1) hr u₀ u₁ _ _ h1).mp hu
      have hl' := (jacobiPolygonGlobalLensRegion_right_disk_iff (σ := -1) hr l₀ l₁ _ _ h1).mp hl
      exact (not_lt_of_ge hu'.1.le) hl'.1
    · have hu' : z∈jacobiPolygonLensRegion r 1 u₀ u₁ := by
        simpa only [jacobiPolygonUpperLens,jacobiPolygonGlobalLensRegion,Set.mem_union,
          Set.mem_inter_iff,h0,h1,false_and,false_or] using hu
      have hl' : z∈jacobiPolygonLensRegion r (-1) l₀ l₁ := by
        simpa only [jacobiPolygonLowerLens,jacobiPolygonGlobalLensRegion,Set.mem_union,
          Set.mem_inter_iff,h0,h1,false_and,false_or] using hl
      exact Set.disjoint_left.mp (disjoint_jacobiPolygonLensRegions r u₀ u₁ l₀ l₁) hu' hl'

/-- Infinity normalization of the actual finite error for the complete lenses. -/
theorem tendsto_jacobiPolygonFiniteError_cocompact {a b t r : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix)
    {u₀ u₁ l₀ l₁ : ℂ} (hu : JacobiLensAttachmentPair r 1 u₀ u₁)
    (hl : JacobiLensAttachmentPair r (-1) l₀ l₁) :
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
      (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
      (cocompact ℂ) (𝓝 1) :=
  tendsto_jacobiFiniteErrorMatrix_cocompact_of_boundedLens ha hb ht n r Ψ _ _
    (isBounded_jacobiPolygonGlobalLensRegion hu _ _) (isBounded_jacobiPolygonGlobalLensRegion hl _ _)

private theorem global_region_off_disks {r σ : ℝ} {z₀ z₁ : ℂ} {leftSector rightSector : Set ℂ}
    {z : ℂ} (h0 : z∉Metric.ball (0:ℂ) r) (h1 : z∉Metric.ball (1:ℂ) r) :
    z∈jacobiPolygonGlobalLensRegion r σ z₀ z₁ leftSector rightSector ↔
      z∈jacobiPolygonLensRegion r σ z₀ z₁ := by
  simp only [jacobiPolygonGlobalLensRegion,Set.mem_union,Set.mem_inter_iff,h0,h1,false_and,false_or]

/-- Exact exterior edge filter inputs for the complete physical lenses. -/
theorem jacobiPolygonLenses_upper_edge_filters {r : ℝ} {u₀ u₁ l₀ l₁ : ℂ}
    (N : ℕ) (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r 1 u₀ u₁ i t
    let d := jacobiPolygonLensEdgeDirection r 1 u₀ u₁ i
    (∀ᶠ z in 𝓝[jacobiPolygonLensEdgeSide 1 d ζ true] ζ,
      z ∈ jacobiPolygonUpperLens N r u₀ u₁) ∧
    (∀ᶠ z in 𝓝[jacobiPolygonLensEdgeSide 1 d ζ false] ζ,
      z ∉ jacobiPolygonUpperLens N r u₀ u₁ ∧ z ∉ jacobiPolygonLowerLens N r l₀ l₁) := by
  have ho := eventually_jacobiPolygonLensEdge_outer hu i ht
  have heU : ∀ᶠ z in 𝓝 (jacobiPolygonLensEdge r 1 u₀ u₁ i t),
      z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ z∈jacobiPolygonLensRegion r 1 u₀ u₁ := by
    filter_upwards [ho] with z hz
    exact global_region_off_disks hz.2.1 hz.2.2
  have heL : ∀ᶠ z in 𝓝 (jacobiPolygonLensEdge r 1 u₀ u₁ i t),
      z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ z∈jacobiPolygonLensRegion r (-1) l₀ l₁ := by
    filter_upwards [ho] with z hz
    exact global_region_off_disks hz.2.1 hz.2.2
  have hh := jacobiPolygonLensRegions_upper_edge_filters (l₀ := l₀) (l₁ := l₁) hu i ht
  constructor
  · filter_upwards [hh.1,heU.filter_mono nhdsWithin_le_nhds] with z hz he
    exact he.mpr hz
  · filter_upwards [hh.2,heU.filter_mono nhdsWithin_le_nhds,heL.filter_mono nhdsWithin_le_nhds] with z hz hU hL
    exact ⟨mt hU.mp hz.1,mt hL.mp hz.2⟩

/-- Exact exterior edge filter inputs for the complete physical lenses. -/
theorem jacobiPolygonLenses_lower_edge_filters {r : ℝ} {u₀ u₁ l₀ l₁ : ℂ}
    (N : ℕ) (hl : JacobiLensAttachmentPair r (-1) l₀ l₁) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r (-1) l₀ l₁ i t
    let d := jacobiPolygonLensEdgeDirection r (-1) l₀ l₁ i
    (∀ᶠ z in 𝓝[jacobiPolygonLensEdgeSide (-1) d ζ true] ζ,
      z ∉ jacobiPolygonUpperLens N r u₀ u₁ ∧ z ∈ jacobiPolygonLowerLens N r l₀ l₁) ∧
    (∀ᶠ z in 𝓝[jacobiPolygonLensEdgeSide (-1) d ζ false] ζ,
      z ∉ jacobiPolygonUpperLens N r u₀ u₁ ∧ z ∉ jacobiPolygonLowerLens N r l₀ l₁) := by
  have ho := eventually_jacobiPolygonLensEdge_outer hl i ht
  have heU : ∀ᶠ z in 𝓝 (jacobiPolygonLensEdge r (-1) l₀ l₁ i t),
      z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ z∈jacobiPolygonLensRegion r 1 u₀ u₁ := by
    filter_upwards [ho] with z hz
    exact global_region_off_disks hz.2.1 hz.2.2
  have heL : ∀ᶠ z in 𝓝 (jacobiPolygonLensEdge r (-1) l₀ l₁ i t),
      z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ z∈jacobiPolygonLensRegion r (-1) l₀ l₁ := by
    filter_upwards [ho] with z hz
    exact global_region_off_disks hz.2.1 hz.2.2
  have hh := jacobiPolygonLensRegions_lower_edge_filters (u₀ := u₀) (u₁ := u₁) hl i ht
  constructor
  · filter_upwards [hh.1,heU.filter_mono nhdsWithin_le_nhds,heL.filter_mono nhdsWithin_le_nhds] with z hz hU hL
    exact ⟨mt hU.mp hz.1,hL.mpr hz.2⟩
  · filter_upwards [hh.2,heU.filter_mono nhdsWithin_le_nhds,heL.filter_mono nhdsWithin_le_nhds] with z hz hU hL
    exact ⟨mt hU.mp hz.1,mt hL.mp hz.2⟩

/-- Actual global finite-error traces with every geometric input discharged. -/
theorem jacobiPolygonGlobalFiniteError_upper_edge_traces
    {a b t r : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    (Ψ : ℂ → RHMatrix) {u₀ u₁ l₀ l₁ : ℂ}
    (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (i : Fin 2) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r 1 u₀ u₁ i s
    let d := jacobiPolygonLensEdgeDirection r 1 u₀ u₁ i
    ∃ Rin Rout : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
        (𝓝[jacobiPolygonLensEdgeSide 1 d ζ true] ζ) (𝓝 Rin) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
        (𝓝[jacobiPolygonLensEdgeSide 1 d ζ false] ζ) (𝓝 Rout) ∧
      Rout = Rin * jacobiFiniteErrorLensJump (n+1) a b ζ := by
  have hsets := jacobiPolygonLenses_upper_edge_filters (n+1) (l₀ := l₀) (l₁ := l₁) hu i hs
  have hdom := jacobiPolygonLensEdge_domains hu i hs
  have he := eventually_jacobiPolygonLensEdge_outer hu i hs
  have hh := jacobiFiniteError_exterior_lens_traces ha hb ht n r Ψ
    (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁)
    hdom.1 hdom.2.1 hdom.2.2 nhdsWithin_le_nhds nhdsWithin_le_nhds true
    hsets.1 hsets.2 (he.filter_mono nhdsWithin_le_nhds) (he.filter_mono nhdsWithin_le_nhds)
  exact ⟨_,_,hh.1,hh.2.1,hh.2.2⟩

/-- Actual global finite-error traces with every geometric input discharged. -/
theorem jacobiPolygonGlobalFiniteError_lower_edge_traces
    {a b t r : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    (Ψ : ℂ → RHMatrix) {u₀ u₁ l₀ l₁ : ℂ}
    (hl : JacobiLensAttachmentPair r (-1) l₀ l₁) (i : Fin 2) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    let ζ := jacobiPolygonLensEdge r (-1) l₀ l₁ i s
    let d := jacobiPolygonLensEdgeDirection r (-1) l₀ l₁ i
    ∃ Rin Rout : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
        (𝓝[jacobiPolygonLensEdgeSide (-1) d ζ true] ζ) (𝓝 Rin) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
        (𝓝[jacobiPolygonLensEdgeSide (-1) d ζ false] ζ) (𝓝 Rout) ∧
      Rin = Rout * jacobiFiniteErrorLensJump (n+1) a b ζ := by
  have hsets := jacobiPolygonLenses_lower_edge_filters (n+1) (u₀ := u₀) (u₁ := u₁) hl i hs
  have hdom := jacobiPolygonLensEdge_domains hl i hs
  have he := eventually_jacobiPolygonLensEdge_outer hl i hs
  have hh := jacobiFiniteError_exterior_lens_traces ha hb ht n r Ψ
    (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁)
    hdom.1 hdom.2.1 hdom.2.2 nhdsWithin_le_nhds nhdsWithin_le_nhds false
    hsets.1 hsets.2 (he.filter_mono nhdsWithin_le_nhds) (he.filter_mono nhdsWithin_le_nhds)
  exact ⟨_,_,hh.1,hh.2.1,hh.2.2⟩

private theorem eventually_global_left_not {r σ : ℝ} (hr : r<1/2) (z₀ z₁ : ℂ)
    (leftSector rightSector : Set ℂ) {ζ : ℂ} (hζ : ‖ζ‖=r) (hi : σ*ζ.im<0)
    (hs : ∀ᶠ z in 𝓝 ζ, z∉leftSector) :
    ∀ᶠ z in 𝓝 ζ, z∉jacobiPolygonGlobalLensRegion r σ z₀ z₁ leftSector rightSector := by
  have hn : ∀ᶠ z in 𝓝 ζ, z∉jacobiPolygonLensRegion r σ z₀ z₁ := by
    simpa using eventually_not_opposite_region (r := r) (σ := -σ) (q₀ := z₀) (q₁ := z₁) (by nlinarith : 0 < -σ*ζ.im)
  filter_upwards [hs,hn,eventually_jacobiPolygonGlobalLensRegion_left_circle_iff hr z₀ z₁ leftSector rightSector hζ]
    with z h1 h2 h3
  intro hm
  rcases h3.mp hm with h | h
  · exact h1 h.2
  · exact h2 h

/-- Both full regional circle filters, including exclusion of the wrong
physical lens.  The only excluded points are the real axis and model rays. -/
theorem exists_jacobiPolygonLeftCircle_region_filters :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ {N : ℕ}, 0<N →
      ∀ {u₀ u₁ l₀ l₁ ζ : ℂ}, JacobiLensAttachmentPair r 1 u₀ u₁ →
        JacobiLensAttachmentPair r (-1) l₀ l₁ →
        jacobiLocalCoordinate N u₀∈rhRay 2 → jacobiLocalCoordinate N l₀∈rhRay 0 →
        ‖ζ‖=r → ζ.im≠0 → jacobiLocalCoordinate N ζ∈rhDomain →
        (∀ᶠ z in 𝓝[{z : ℂ | ‖z‖<r}] ζ,
          (z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ ζ∈jacobiLeftLensUpperSector N) ∧
          (z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ ζ∈jacobiLeftLensLowerSector N)) ∧
        (∀ᶠ z in 𝓝[{z : ℂ | r<‖z‖}] ζ,
          (z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ ζ∈jacobiLeftLensUpperSector N) ∧
          (z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ ζ∈jacobiLeftLensLowerSector N)) := by
  obtain ⟨δg,hδg,hg⟩ := exists_jacobiPolygonLeftCircle_global_filters
  obtain ⟨δc,hδc,hcoh⟩ := exists_ball_jacobiLeftLens_sector_coherence
  obtain ⟨δa,hδa,ha⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhase.eventually_analyticAt
  refine ⟨min δg (min (δc/2) δa),lt_min hδg (lt_min (by positivity) hδa),?_⟩
  intro r hr N hN u₀ u₁ l₀ l₁ ζ hu hl huRay hlRay hζ hi hd
  have hG := hg r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ hN
  have hb : ζ∈Metric.ball (0:ℂ) (2*r) := by simp only [Metric.mem_ball,dist_zero_right,hζ]; linarith [hr.1]
  have hCo := hcoh (2*r) ⟨by nlinarith [hr.1],by
    have hh := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)); linarith⟩ hN ζ hb hd
  have hCU : ζ∈jacobiLeftLensUpperSector N → 0<ζ.im := fun hm => hCo.1 ⟨hb,hm⟩
  have hCL : ζ∈jacobiLeftLensLowerSector N → ζ.im<0 := fun hm => hCo.2.1 ⟨hb,hm⟩
  have hC : ContinuousAt (jacobiLocalCoordinate N) ζ := by
    have hh := ha (y := ζ) (by simpa only [dist_zero_right,hζ] using
      (hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    exact (analyticAt_const.mul hh).continuousAt
  have hLoc := eventually_jacobiLeftLens_sectors hC hd
  rcases lt_or_gt_of_ne hi with him|him
  · have hne : ζ.re≠l₀.re := by
      intro he
      have heq := jacobiCircle_re_injective_on_signed_half (σ := -1) (by norm_num)
        (hζ.trans hl.left_norm.symm) hl.left_signed_im_pos (by simpa using him) he
      exact hd.2 0 (by simpa [heq] using hlRay)
    have hLow := hG.2 hl hζ him hne hlRay hd
    have hNU : ζ∉jacobiLeftLensUpperSector N := fun hm => (not_lt_of_ge him.le) (hCU hm)
    have hNot := eventually_global_left_not (σ := 1) hu.radius_lt_half u₀ u₁
      (jacobiLeftLensUpperSector N) (jacobiRightUpperModelSector N) hζ (by simpa using him)
      (hLoc.1.mono fun _ hh => mt hh.mp hNU)
    have hIff : ∀ᶠ z in 𝓝 ζ, z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ ζ∈jacobiLeftLensUpperSector N :=
      hNot.mono fun _ hh => iff_of_false hh hNU
    have hLow' : (∀ᶠ z in 𝓝[{z : ℂ | ‖z‖<r}] ζ, z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ ζ∈jacobiLeftLensLowerSector N) ∧ (∀ᶠ z in 𝓝[{z : ℂ | r<‖z‖}] ζ, z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ ζ∈jacobiLeftLensLowerSector N) := by
      simpa only [Metric.ball,dist_zero_right] using hLow
    exact ⟨(hIff.filter_mono nhdsWithin_le_nhds).and hLow'.1,
      (hIff.filter_mono nhdsWithin_le_nhds).and hLow'.2⟩
  · have hne : ζ.re≠u₀.re := by
      intro he
      have heq := jacobiCircle_re_injective_on_signed_half (σ := 1) (by norm_num)
        (hζ.trans hu.left_norm.symm) hu.left_signed_im_pos (by simpa using him) he
      exact hd.2 2 (by simpa [heq] using huRay)
    have hUp := hG.1 hu hζ him hne huRay hd
    have hNL : ζ∉jacobiLeftLensLowerSector N := fun hm => (not_lt_of_ge him.le) (hCL hm)
    have hNot := eventually_global_left_not (σ := -1) hl.radius_lt_half l₀ l₁
      (jacobiLeftLensLowerSector N) (jacobiRightLowerModelSector N) hζ (by simpa using him)
      (hLoc.2.mono fun _ hh => mt hh.mp hNL)
    have hIff : ∀ᶠ z in 𝓝 ζ, z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ ζ∈jacobiLeftLensLowerSector N :=
      hNot.mono fun _ hh => iff_of_false hh hNL
    have hUp' : (∀ᶠ z in 𝓝[{z : ℂ | ‖z‖<r}] ζ, z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ ζ∈jacobiLeftLensUpperSector N) ∧ (∀ᶠ z in 𝓝[{z : ℂ | r<‖z‖}] ζ, z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ ζ∈jacobiLeftLensUpperSector N) := by
      simpa only [Metric.ball,dist_zero_right] using hUp
    exact ⟨hUp'.1.and (hIff.filter_mono nhdsWithin_le_nhds),
      hUp'.2.and (hIff.filter_mono nhdsWithin_le_nhds)⟩

private theorem eventually_global_right_not {r σ : ℝ} (hr : r<1/2) (z₀ z₁ : ℂ)
    (leftSector rightSector : Set ℂ) {ζ : ℂ} (hζ : ‖ζ-1‖=r) (hi : σ*ζ.im<0)
    (hs : ∀ᶠ z in 𝓝 ζ, z∉rightSector) :
    ∀ᶠ z in 𝓝 ζ, z∉jacobiPolygonGlobalLensRegion r σ z₀ z₁ leftSector rightSector := by
  have hn : ∀ᶠ z in 𝓝 ζ, z∉jacobiPolygonLensRegion r σ z₀ z₁ := by
    simpa using eventually_not_opposite_region (r := r) (σ := -σ) (q₀ := z₀) (q₁ := z₁) (by nlinarith : 0 < -σ*ζ.im)
  filter_upwards [hs,hn,eventually_jacobiPolygonGlobalLensRegion_right_circle_iff hr z₀ z₁ leftSector rightSector hζ]
    with z h1 h2 h3
  intro hm
  rcases h3.mp hm with h | h
  · exact h1 h.2
  · exact h2 h

/-- Both complete regional filters on the actual right matching circle. -/
theorem exists_jacobiPolygonRightCircle_region_filters :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ {N : ℕ}, 0<N →
      ∀ {u₀ u₁ l₀ l₁ ζ : ℂ}, JacobiLensAttachmentPair r 1 u₀ u₁ →
        JacobiLensAttachmentPair r (-1) l₀ l₁ →
        jacobiRightCoordinate N u₁∈rhRay 0 → jacobiRightCoordinate N l₁∈rhRay 2 →
        ‖ζ-1‖=r → ζ.im≠0 → jacobiRightCoordinate N ζ∈rhDomain →
        (∀ᶠ z in 𝓝[{z : ℂ | ‖z-1‖<r}] ζ,
          (z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ ζ∈jacobiRightUpperModelSector N) ∧
          (z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ ζ∈jacobiRightLowerModelSector N)) ∧
        (∀ᶠ z in 𝓝[{z : ℂ | r<‖z-1‖}] ζ,
          (z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ ζ∈jacobiRightUpperModelSector N) ∧
          (z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ ζ∈jacobiRightLowerModelSector N)) := by
  obtain ⟨δg,hδg,hg⟩ := exists_jacobiPolygonRightCircle_global_filters
  obtain ⟨δa,hδa,ha⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhaseRight.eventually_analyticAt
  refine ⟨min δg δa,lt_min hδg hδa,?_⟩
  intro r hr N hN u₀ u₁ l₀ l₁ ζ hu hl huRay hlRay hζ hi hd
  have hG := hg r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ hN
  have hC : ContinuousAt (jacobiRightCoordinate N) ζ := by
    have hh := ha (y := ζ) (by simpa only [dist_eq_norm,hζ] using hr.2.trans_le (min_le_right _ _))
    exact (analyticAt_const.mul hh).continuousAt
  have hLoc := eventually_jacobiRightModelSector_mem_iff hi hC hd
  rcases lt_or_gt_of_ne hi with him|him
  · have hne : ζ.re≠l₁.re := by
      intro he
      have heq' := jacobiCircle_re_injective_on_signed_half (σ := -1) (by norm_num)
        (hζ.trans hl.right_norm.symm) (by simpa using hl.right_signed_im_pos)
        (by simpa using him) (by simpa using congrArg (fun x : ℝ => x-1) he)
      have heq : ζ=l₁ := by simpa using congrArg (fun w : ℂ => w+1) heq'
      exact hd.2 2 (by simpa [heq] using hlRay)
    have hLow := hG.2 hl hζ him hne hlRay hd
    have hNU : ζ∉jacobiRightUpperModelSector N := fun hm => (not_lt_of_ge him.le) hm.1
    have hNot := eventually_global_right_not (σ := 1) hu.radius_lt_half u₀ u₁
      (jacobiLeftLensUpperSector N) (jacobiRightUpperModelSector N) hζ (by simpa using him)
      (hLoc.mono fun _ hh => mt hh.1.mp hNU)
    have hIff : ∀ᶠ z in 𝓝 ζ, z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ ζ∈jacobiRightUpperModelSector N :=
      hNot.mono fun _ hh => iff_of_false hh hNU
    have hLow' : (∀ᶠ z in 𝓝[{z : ℂ | ‖z-1‖<r}] ζ, z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ ζ∈jacobiRightLowerModelSector N) ∧ (∀ᶠ z in 𝓝[{z : ℂ | r<‖z-1‖}] ζ, z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ ζ∈jacobiRightLowerModelSector N) := by
      simpa only [Metric.ball,dist_eq_norm] using hLow
    exact ⟨(hIff.filter_mono nhdsWithin_le_nhds).and hLow'.1,
      (hIff.filter_mono nhdsWithin_le_nhds).and hLow'.2⟩
  · have hne : ζ.re≠u₁.re := by
      intro he
      have heq' := jacobiCircle_re_injective_on_signed_half (σ := 1) (by norm_num)
        (hζ.trans hu.right_norm.symm) (by simpa using hu.right_signed_im_pos)
        (by simpa using him) (by simpa using congrArg (fun x : ℝ => x-1) he)
      have heq : ζ=u₁ := by simpa using congrArg (fun w : ℂ => w+1) heq'
      exact hd.2 0 (by simpa [heq] using huRay)
    have hUp := hG.1 hu hζ him hne huRay hd
    have hNL : ζ∉jacobiRightLowerModelSector N := fun hm => (not_lt_of_ge him.le) hm.1
    have hNot := eventually_global_right_not (σ := -1) hl.radius_lt_half l₀ l₁
      (jacobiLeftLensLowerSector N) (jacobiRightLowerModelSector N) hζ (by simpa using him)
      (hLoc.mono fun _ hh => mt hh.2.mp hNL)
    have hIff : ∀ᶠ z in 𝓝 ζ, z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ ζ∈jacobiRightLowerModelSector N :=
      hNot.mono fun _ hh => iff_of_false hh hNL
    have hUp' : (∀ᶠ z in 𝓝[{z : ℂ | ‖z-1‖<r}] ζ, z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ ζ∈jacobiRightUpperModelSector N) ∧ (∀ᶠ z in 𝓝[{z : ℂ | r<‖z-1‖}] ζ, z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ ζ∈jacobiRightUpperModelSector N) := by
      simpa only [Metric.ball,dist_eq_norm] using hUp
    exact ⟨hUp'.1.and (hIff.filter_mono nhdsWithin_le_nhds),
      hUp'.2.and (hIff.filter_mono nhdsWithin_le_nhds)⟩

/-- The actual global error has the ordinary clockwise left-circle jump.
All opening-region premises are discharged by the constructed lenses. -/
theorem exists_jacobiPolygonFiniteError_left_circle_traces {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ,
      ∀ {t x : ℝ} (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix),
      ModelRH a x Ψ C → ∀ {u₀ u₁ l₀ l₁ ζ : ℂ},
      JacobiLensAttachmentPair r 1 u₀ u₁ → JacobiLensAttachmentPair r (-1) l₀ l₁ →
      jacobiLocalCoordinate (n+1) u₀∈rhRay 2 → jacobiLocalCoordinate (n+1) l₀∈rhRay 0 →
      ‖ζ‖=r → ζ.im≠0 → ζ∈jacobiOuterDomain → jacobiLocalCoordinate (n+1) ζ∈rhDomain →
      ∃ Rminus Rplus : RHMatrix,
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
          (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
          (𝓝[{z : ℂ | ‖z‖<r}] ζ) (𝓝 Rminus) ∧
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
          (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
          (𝓝[{z : ℂ | r<‖z‖}] ζ) (𝓝 Rplus) ∧
        Rplus=Rminus*(jacobiLocalParametrix (n+1) a b Ψ ζ*(jacobiOuterParametrix a b ζ)⁻¹) := by
  classical
  obtain ⟨δg,hδg,hg⟩ := exists_jacobiPolygonLeftCircle_region_filters
  obtain ⟨δp,hδp,_hhalf,hp⟩ := exists_jacobiPhysicalLeftCircle_traces ha hb
  refine ⟨min δg δp,lt_min hδg hδp,?_⟩
  intro r hr t x ht n Ψ C hModel u₀ u₁ l₀ l₁ ζ hu hl huRay hlRay hζ hi ho hd
  have hreg := hg r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ (Nat.succ_pos n)
    hu hl huRay hlRay hζ hi hd
  exact hp r hr.1 (hr.2.trans_le (min_le_right _ _)) _ _ ht n Ψ C hModel
    (u := decide (ζ∈jacobiLeftLensUpperSector (n+1)))
    (l := decide (ζ∈jacobiLeftLensLowerSector (n+1))) hζ ho hd (fun _ => hi)
    (by simpa using hreg.1) (by simpa using hreg.2)

/-- The actual global error has the ordinary clockwise right-circle jump,
with the constructed static Bessel parametrix and no supplied determinant. -/
theorem exists_jacobiPolygonFiniteError_right_circle_traces {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ,
      ∀ {t : ℝ} (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix), ∀ {u₀ u₁ l₀ l₁ ζ : ℂ},
      JacobiLensAttachmentPair r 1 u₀ u₁ → JacobiLensAttachmentPair r (-1) l₀ l₁ →
      jacobiRightCoordinate (n+1) u₁∈rhRay 0 → jacobiRightCoordinate (n+1) l₁∈rhRay 2 →
      ‖ζ-1‖=r → ζ.im≠0 → ζ∈jacobiOuterDomain → jacobiRightCoordinate (n+1) ζ∈rhDomain →
      ∃ Rminus Rplus : RHMatrix,
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
          (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
          (𝓝[{z : ℂ | ‖z-1‖<r}] ζ) (𝓝 Rminus) ∧
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
          (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
          (𝓝[{z : ℂ | r<‖z-1‖}] ζ) (𝓝 Rplus) ∧
        Rplus=Rminus*(jacobiRightLocalParametrix a b (n+1) ζ*(jacobiOuterParametrix a b ζ)⁻¹) := by
  classical
  obtain ⟨δg,hδg,hg⟩ := exists_jacobiPolygonRightCircle_region_filters
  obtain ⟨δp,hδp,_hhalf,hp⟩ := exists_jacobiPhysicalRightCircle_traces ha hb
  refine ⟨min δg δp,lt_min hδg hδp,?_⟩
  intro r hr t ht n Ψ u₀ u₁ l₀ l₁ ζ hu hl huRay hlRay hζ hi ho hd
  have hreg := hg r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ (Nat.succ_pos n)
    hu hl huRay hlRay hζ hi hd
  exact hp r hr.1 (hr.2.trans_le (min_le_right _ _)) _ _ ht n Ψ
    (u := decide (ζ∈jacobiRightUpperModelSector (n+1)))
    (l := decide (ζ∈jacobiRightLowerModelSector (n+1))) hζ ho hd (fun _ => hi)
    (by simpa using hreg.1) (by simpa using hreg.2)

/-- The complete physical lenses have the exact full upper/lower interval
filters needed by finite-error jump cancellation, away from both disks. -/
theorem jacobiPolygonLenses_interval_filters {r : ℝ} {u₀ u₁ l₀ l₁ : ℂ}
    (N : ℕ) (hu : JacobiLensAttachmentPair r 1 u₀ u₁)
    (hl : JacobiLensAttachmentPair r (-1) l₀ l₁) {x : ℝ} (hx : x∈Ioo r (1-r)) :
    (∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ), z∈jacobiPolygonUpperLens N r u₀ u₁) ∧
    (∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ),
      z∉jacobiPolygonUpperLens N r u₀ u₁ ∧ z∈jacobiPolygonLowerLens N r l₀ l₁) := by
  have he : ∀ᶠ z in 𝓝 (x:ℂ), r<z.re ∧ z.re<1-r :=
    Complex.continuous_re.continuousAt.tendsto.eventually (Ioo_mem_nhds hx.1 hx.2)
  have hOut : ∀ᶠ z in 𝓝 (x:ℂ), z∉Metric.ball (0:ℂ) r ∧ z∉Metric.ball (1:ℂ) r := by
    filter_upwards [he] with z hz
    have h0 : r<‖z‖ := hz.1.trans_le (Complex.re_le_norm z)
    have h1 : r<‖z-1‖ := by
      have hh := (neg_le_abs (z-1).re).trans (Complex.abs_re_le_norm (z-1))
      simp only [sub_re,one_re] at hh
      linarith [hz.2]
    exact ⟨by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using h0.le,
      by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using h1.le⟩
  have hU : ∀ᶠ z in 𝓝 (x:ℂ), z∈jacobiPolygonUpperLens N r u₀ u₁ ↔
      z∈jacobiPolygonLensRegion r 1 u₀ u₁ := by
    filter_upwards [hOut] with z hz
    exact global_region_off_disks hz.1 hz.2
  have hL : ∀ᶠ z in 𝓝 (x:ℂ), z∈jacobiPolygonLowerLens N r l₀ l₁ ↔
      z∈jacobiPolygonLensRegion r (-1) l₀ l₁ := by
    filter_upwards [hOut] with z hz
    exact global_region_off_disks hz.1 hz.2
  have hh := jacobiPolygonLensRegions_interval_filters hu hl hx
  constructor
  · filter_upwards [hh.1,hU.filter_mono nhdsWithin_le_nhds] with z hz hzu
    exact hzu.mpr hz
  · filter_upwards [hh.2,hU.filter_mono nhdsWithin_le_nhds,hL.filter_mono nhdsWithin_le_nhds] with z hz hzu hzl
    exact ⟨mt hzu.mp hz.1,hzl.mpr hz.2⟩

end PainleveOrthogonalSymplectic
end
