module

public import PainleveOrthogonalSymplectic.RHFiniteCircleSegment
public import PainleveOrthogonalSymplectic.JacobiRightBesselParametrix
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! Concrete exterior polygonal Jacobi lenses through a high bridge point. -/
open Complex Filter Set Metric
open scoped Real Topology ComplexConjugate
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- A common bridge for the upper (`σ=1`) or lower (`σ=-1`) exterior lens. -/
def jacobiLensBridge (r σ : ℝ) : ℂ := (1/2 : ℂ) + ((σ*(r+1) : ℝ) : ℂ)*I

@[simp] theorem jacobiLensBridge_re (r σ : ℝ) : (jacobiLensBridge r σ).re = 1/2 := by
  simp [jacobiLensBridge]
@[simp] theorem jacobiLensBridge_im (r σ : ℝ) : (jacobiLensBridge r σ).im = σ*(r+1) := by
  simp [jacobiLensBridge]

/-- Affine segment parameter, with the attachment at `t=0` and bridge at `t=1`. -/
def jacobiLensSegment (z B : ℂ) (t : ℝ) : ℂ := z + (t:ℂ)*(B-z)

@[simp] theorem jacobiLensSegment_zero (z B : ℂ) : jacobiLensSegment z B 0 = z := by simp [jacobiLensSegment]
@[simp] theorem jacobiLensSegment_one (z B : ℂ) : jacobiLensSegment z B 1 = B := by simp [jacobiLensSegment]

/-- Geometric input supplied by the exact inverse model-ray attachment points. -/
structure JacobiLensAttachmentPair (r σ : ℝ) (z₀ z₁ : ℂ) : Prop where
  radius_pos : 0 < r
  radius_lt_half : r < 1/2
  sign_abs : |σ| = 1
  left_norm : ‖z₀‖ = r
  right_norm : ‖z₁-1‖ = r
  left_re_pos : 0 < z₀.re
  left_re_lt : z₀.re < r
  right_re_gt : 1-r < z₁.re
  right_re_lt_one : z₁.re < 1
  left_signed_im_pos : 0 < σ*z₀.im
  right_signed_im_pos : 0 < σ*z₁.im

private theorem signed_im_le_radius {r σ : ℝ} {z : ℂ} (hσ : |σ|=1) (hz : ‖z‖=r) : σ*z.im ≤ r := by
  calc
    _ ≤ |σ*z.im| := le_abs_self _
    _ = |z.im| := by rw [abs_mul, hσ, one_mul]
    _ ≤ ‖z‖ := Complex.abs_im_le_norm z
    _ = _ := hz

/-- Every attachment-to-bridge direction has a strictly outward radial projection. -/
theorem JacobiLensAttachmentPair.outward_projection {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) :
    0 < (conj z₀ * (jacobiLensBridge r σ-z₀)).re ∧
    0 < (conj (z₁-1) * (jacobiLensBridge r σ-z₁)).re := by
  have hσsq : σ^2=1 := by rw [← sq_abs σ,h.sign_abs]; norm_num
  have hi₀ := signed_im_le_radius h.sign_abs h.left_norm
  have hi₁ : σ*z₁.im ≤ r := by
    simpa only [sub_im, one_im, sub_zero] using signed_im_le_radius h.sign_abs h.right_norm
  have hV₀ : 0 < z₀.im*(σ*(r+1)-z₀.im) := by
    have hh := mul_pos h.left_signed_im_pos (show 0 < r+1-σ*z₀.im by linarith)
    nlinarith [congrArg (fun x : ℝ => x*z₀.im^2) hσsq]
  have hV₁ : 0 < z₁.im*(σ*(r+1)-z₁.im) := by
    have hh := mul_pos h.right_signed_im_pos (show 0 < r+1-σ*z₁.im by linarith)
    nlinarith [congrArg (fun x : ℝ => x*z₁.im^2) hσsq]
  have hH₀ : 0 < z₀.re*(1/2-z₀.re) := mul_pos h.left_re_pos (by linarith [h.left_re_lt,h.radius_lt_half])
  have hH₁ : 0 < (z₁.re-1)*(1/2-z₁.re) := mul_pos_of_neg_of_neg
    (sub_neg.mpr h.right_re_lt_one) (by linarith [h.right_re_gt,h.radius_lt_half])
  constructor
  · simp only [mul_re, conj_re, conj_im, sub_re, sub_im, jacobiLensBridge_re, jacobiLensBridge_im]
    nlinarith
  · simp only [mul_re, conj_re, conj_im, sub_re, sub_im, one_re, one_im,
      sub_zero, jacobiLensBridge_re, jacobiLensBridge_im]
    nlinarith

/-- Positive radial projection makes the whole outgoing segment lie outside
the attachment circle, apart from its initial endpoint. -/
theorem norm_outward_segment_gt {r t : ℝ} (hr : 0 < r) {q v : ℂ}
    (hq : ‖q‖=r) (hv : 0 < (conj q*v).re) (ht : 0 < t) :
    r < ‖q+(t:ℂ)*v‖ := by
  have hq' : conj q*q = (r^2 : ℝ) := by rw [Complex.conj_mul', hq]; norm_cast
  have hEq : conj q*(q+(t:ℂ)*v) = (r^2:ℝ) + (t:ℂ)*(conj q*v) := by rw [mul_add,hq']; ring
  have hProj := Complex.re_le_norm (conj q*(q+(t:ℂ)*v))
  have hNorm : ‖conj q*(q+(t:ℂ)*v)‖ = r*‖q+(t:ℂ)*v‖ := by rw [norm_mul,norm_conj,hq]
  rw [hEq,add_re,Complex.ofReal_re,mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hProj
  rw [← hEq,hNorm] at hProj
  exact (mul_lt_mul_iff_right₀ hr).mp (by nlinarith [mul_pos ht hv])

/-- All interior points of each outgoing piece are outside their own endpoint disk. -/
theorem JacobiLensAttachmentPair.outside_own_circles {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) {t : ℝ} (ht : 0 < t) :
    r < ‖jacobiLensSegment z₀ (jacobiLensBridge r σ) t‖ ∧
    r < ‖jacobiLensSegment z₁ (jacobiLensBridge r σ) t-1‖ := by
  constructor
  · exact norm_outward_segment_gt h.radius_pos h.left_norm h.outward_projection.1 ht
  · have hh := norm_outward_segment_gt h.radius_pos h.right_norm h.outward_projection.2 ht
    convert hh using 1
    congr 1
    simp only [jacobiLensSegment]
    ring

/-- The left piece remains on the left of the bridge and the right piece
on the right, so their interiors can meet only at the bridge. -/
theorem JacobiLensAttachmentPair.real_sides {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (jacobiLensSegment z₀ (jacobiLensBridge r σ) t).re ≤ 1/2 ∧
    1/2 ≤ (jacobiLensSegment z₁ (jacobiLensBridge r σ) t).re := by
  simp only [jacobiLensSegment,add_re,mul_re,sub_re,jacobiLensBridge_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  constructor
  · have hh := mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 1/2-z₀.re by linarith [h.left_re_lt,h.radius_lt_half])
    nlinarith
  · have hh := mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ z₁.re-1/2 by linarith [h.right_re_gt,h.radius_lt_half])
    nlinarith

/-- The opposite matching circle is uniformly separated by at least `1/2`
from every point of each segment. -/
theorem JacobiLensAttachmentPair.distance_other_center {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) {t : ℝ} (ht : t ∈ Icc 0 1) :
    1/2 ≤ ‖jacobiLensSegment z₀ (jacobiLensBridge r σ) t-1‖ ∧
    1/2 ≤ ‖jacobiLensSegment z₁ (jacobiLensBridge r σ) t‖ := by
  have hSide := h.real_sides ht
  constructor
  · have hh := (neg_le_abs ((jacobiLensSegment z₀ (jacobiLensBridge r σ) t-1).re)).trans (Complex.abs_re_le_norm _)
    simp only [sub_re,one_re] at hh
    linarith
  · exact hSide.2.trans (Complex.re_le_norm _)

/-- The two exterior pieces stay strictly in the selected upper/lower half-plane. -/
theorem JacobiLensAttachmentPair.signed_im_pos {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < σ*(jacobiLensSegment z₀ (jacobiLensBridge r σ) t).im ∧
    0 < σ*(jacobiLensSegment z₁ (jacobiLensBridge r σ) t).im := by
  have hσsq : σ^2=1 := by rw [← sq_abs σ,h.sign_abs]; norm_num
  have hB : 0 < σ*(jacobiLensBridge r σ).im := by rw [jacobiLensBridge_im]; nlinarith [h.radius_pos]
  have hLin (z : ℂ) : σ*(jacobiLensSegment z (jacobiLensBridge r σ) t).im =
      (1-t)*(σ*z.im)+t*(σ*(jacobiLensBridge r σ).im) := by
    simp only [jacobiLensSegment,add_im,mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_add,sub_im]
    ring
  constructor
  · rw [hLin]
    by_cases hT : t=1
    · simpa only [hT,sub_self,zero_mul,one_mul,zero_add] using hB
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 hT)) h.left_signed_im_pos) (mul_nonneg ht.1 hB.le)
  · rw [hLin]
    by_cases hT : t=1
    · simpa only [hT,sub_self,zero_mul,one_mul,zero_add] using hB
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 hT)) h.right_signed_im_pos) (mul_nonneg ht.1 hB.le)

/-- Positive uniform distance of each exterior piece from the opposite matching circle. -/
theorem JacobiLensAttachmentPair.distance_opposite_circle {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) {t : ℝ} (ht : t ∈ Icc 0 1)
    {w₀ w₁ : ℂ} (hw₀ : ‖w₀‖=r) (hw₁ : ‖w₁-1‖=r) :
    1/2-r ≤ ‖jacobiLensSegment z₀ (jacobiLensBridge r σ) t-w₁‖ ∧
    1/2-r ≤ ‖jacobiLensSegment z₁ (jacobiLensBridge r σ) t-w₀‖ := by
  have hC := h.distance_other_center ht
  constructor
  · have hh := norm_sub_norm_le (jacobiLensSegment z₀ (jacobiLensBridge r σ) t-1) (w₁-1)
    rw [hw₁,show (jacobiLensSegment z₀ (jacobiLensBridge r σ) t-1)-(w₁-1)=
      jacobiLensSegment z₀ (jacobiLensBridge r σ) t-w₁ by ring] at hh
    linarith
  · have hh := norm_sub_norm_le (jacobiLensSegment z₁ (jacobiLensBridge r σ) t) w₀
    rw [hw₀] at hh
    linarith

/-- The two pieces in one polygonal lens meet only at the common bridge. -/
theorem JacobiLensAttachmentPair.segments_meet_only_bridge {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    (he : jacobiLensSegment z₀ (jacobiLensBridge r σ) t = jacobiLensSegment z₁ (jacobiLensBridge r σ) s) :
    t=1 ∧ s=1 := by
  have hT := (h.real_sides ht).1
  have hS := (h.real_sides hs).2
  have hEq := congrArg Complex.re he
  have hHalfT : (jacobiLensSegment z₀ (jacobiLensBridge r σ) t).re=1/2 := by linarith
  have hHalfS : (jacobiLensSegment z₁ (jacobiLensBridge r σ) s).re=1/2 := by linarith
  simp only [jacobiLensSegment,add_re,mul_re,sub_re,jacobiLensBridge_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hHalfT hHalfS
  have htP : (1-t)*(1/2-z₀.re)=0 := by nlinarith
  have hsP : (1-s)*(z₁.re-1/2)=0 := by nlinarith
  have hL : 0 < 1/2-z₀.re := by linarith [h.left_re_lt,h.radius_lt_half]
  have hR : 0 < z₁.re-1/2 := by linarith [h.right_re_gt,h.radius_lt_half]
  exact ⟨by rcases mul_eq_zero.mp htP with hh|hh <;> linarith,
    by rcases mul_eq_zero.mp hsP with hh|hh <;> linarith⟩

/-- Unit-speed direction along a nontrivial polygon segment. -/
def jacobiLensUnitDirection (p q : ℂ) : ℂ := (q-p)/(‖q-p‖:ℂ)

theorem norm_jacobiLensUnitDirection {p q : ℂ} (hpq : p ≠ q) : ‖jacobiLensUnitDirection p q‖=1 := by
  rw [jacobiLensUnitDirection,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))]

/-- Positive real displacement gives a positive real unit direction. -/
theorem jacobiLensUnitDirection_re_pos {p q : ℂ} (hpq : p.re < q.re) :
    0 < (jacobiLensUnitDirection p q).re := by
  have hne : q-p ≠ 0 := by intro hh; have hre := congrArg Complex.re hh; simp only [sub_re,zero_re] at hre; linarith
  rw [jacobiLensUnitDirection,Complex.div_ofReal_re]
  exact div_pos (sub_pos.mpr hpq) (norm_pos_iff.mpr hne)

theorem jacobiLensUnitDirection_re_neg {p q : ℂ} (hpq : q.re < p.re) :
    (jacobiLensUnitDirection p q).re < 0 := by
  have hne : q-p ≠ 0 := by intro hh; have hre := congrArg Complex.re hh; simp only [sub_re,zero_re] at hre; linarith
  rw [jacobiLensUnitDirection,Complex.div_ofReal_re]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hpq) (norm_pos_iff.mpr hne)

/-- The bridge is a genuine transverse shared endpoint: the two outward
unit directions there are distinct, so the checked cross-ray bound applies. -/
theorem JacobiLensAttachmentPair.bridge_directions {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) :
    ‖jacobiLensUnitDirection (jacobiLensBridge r σ) z₀‖=1 ∧
    ‖jacobiLensUnitDirection (jacobiLensBridge r σ) z₁‖=1 ∧
    jacobiLensUnitDirection (jacobiLensBridge r σ) z₀ ≠ jacobiLensUnitDirection (jacobiLensBridge r σ) z₁ := by
  have hL : z₀.re < (jacobiLensBridge r σ).re := by rw [jacobiLensBridge_re]; linarith [h.left_re_lt,h.radius_lt_half]
  have hR : (jacobiLensBridge r σ).re < z₁.re := by rw [jacobiLensBridge_re]; linarith [h.right_re_gt,h.radius_lt_half]
  have hL' := jacobiLensUnitDirection_re_neg hL
  have hR' := jacobiLensUnitDirection_re_pos hR
  refine ⟨norm_jacobiLensUnitDirection (by intro he; have hh := congrArg Complex.re he; linarith),
    norm_jacobiLensUnitDirection (by intro he; have hh := congrArg Complex.re he; linarith), ?_⟩
  intro he
  rw [he] at hL'
  linarith

/-- The actual unit normal on the matching circle. -/
def jacobiLensUnitNormal (r : ℝ) (q : ℂ) : ℂ := q/(r:ℂ)

theorem norm_jacobiLensUnitNormal {r : ℝ} (hr : 0 < r) {q : ℂ} (hq : ‖q‖=r) :
    ‖jacobiLensUnitNormal r q‖=1 := by
  rw [jacobiLensUnitNormal,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,hq,div_self hr.ne']

private theorem normalized_circle_projection_pos {r : ℝ} (hr : 0 < r) {q v : ℂ}
    (hv : 0 < (conj q*v).re) :
    0 < (conj (q/(r:ℂ)) * (v/(‖v‖:ℂ))).re := by
  have hne : v ≠ 0 := by intro he; simp [he] at hv
  have hEq : conj (q/(r:ℂ)) * (v/(‖v‖:ℂ)) = (conj q*v)/((r*‖v‖:ℝ):ℂ) := by
    rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm,Complex.ofReal_mul]
  rw [hEq,Complex.div_ofReal_re]
  exact div_pos hv (mul_pos hr (norm_pos_iff.mpr hne))

/-- Exact normalized radial projection hypotheses for the checked circle–segment
interaction operators, for both attachments of the concrete polygon. -/
theorem JacobiLensAttachmentPair.normalized_outward_projection {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) :
    ‖jacobiLensUnitNormal r z₀‖=1 ∧ ‖jacobiLensUnitNormal r (z₁-1)‖=1 ∧
    0 < (conj (jacobiLensUnitNormal r z₀) * jacobiLensUnitDirection z₀ (jacobiLensBridge r σ)).re ∧
    0 < (conj (jacobiLensUnitNormal r (z₁-1)) * jacobiLensUnitDirection z₁ (jacobiLensBridge r σ)).re := by
  exact ⟨norm_jacobiLensUnitNormal h.radius_pos h.left_norm,
    norm_jacobiLensUnitNormal h.radius_pos h.right_norm,
    normalized_circle_projection_pos h.radius_pos h.outward_projection.1,
    normalized_circle_projection_pos h.radius_pos h.outward_projection.2⟩

/-- Every piece of the upper polygon has a uniform strictly positive imaginary
height, bounded below by its attachment height and the bridge height. -/
theorem JacobiLensAttachmentPair.upper_height_lower_bound {r : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r 1 z₀ z₁) {t : ℝ} (ht : t ∈ Icc 0 1) :
    min z₀.im (r+1) ≤ (jacobiLensSegment z₀ (jacobiLensBridge r 1) t).im ∧
    min z₁.im (r+1) ≤ (jacobiLensSegment z₁ (jacobiLensBridge r 1) t).im := by
  have hOne (z : ℂ) : min z.im (r+1) ≤ (jacobiLensSegment z (jacobiLensBridge r 1) t).im := by
    simp only [jacobiLensSegment,add_im,mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_add,
      sub_im,jacobiLensBridge_im,one_mul]
    have h0 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (min_le_left z.im (r+1)))
    have h1 := mul_nonneg ht.1 (sub_nonneg.mpr (min_le_right z.im (r+1)))
    nlinarith
  exact ⟨hOne z₀,hOne z₁⟩

/-- Uniform negative height for the lower exterior polygon. -/
theorem JacobiLensAttachmentPair.lower_height_upper_bound {r : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r (-1) z₀ z₁) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (jacobiLensSegment z₀ (jacobiLensBridge r (-1)) t).im ≤ max z₀.im (-(r+1)) ∧
    (jacobiLensSegment z₁ (jacobiLensBridge r (-1)) t).im ≤ max z₁.im (-(r+1)) := by
  have hOne (z : ℂ) : (jacobiLensSegment z (jacobiLensBridge r (-1)) t).im ≤ max z.im (-(r+1)) := by
    simp only [jacobiLensSegment,add_im,mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_add,
      sub_im,jacobiLensBridge_im,neg_one_mul]
    have h0 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (le_max_left z.im (-(r+1))))
    have h1 := mul_nonneg ht.1 (sub_nonneg.mpr (le_max_right z.im (-(r+1))))
    nlinarith
  exact ⟨hOne z₀,hOne z₁⟩

/-- Upper and lower polygon pieces have an explicit positive uniform
separation; this is the distance input for their off-diagonal segment operator. -/
theorem jacobiLens_upper_lower_distance {r : ℝ} {u₀ u₁ l₀ l₁ : ℂ}
    (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (hl : JacobiLensAttachmentPair r (-1) l₀ l₁)
    {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    0 < min u₀.im (r+1)-max l₀.im (-(r+1)) ∧
    min u₀.im (r+1)-max l₀.im (-(r+1)) ≤
      ‖jacobiLensSegment u₀ (jacobiLensBridge r 1) t-jacobiLensSegment l₀ (jacobiLensBridge r (-1)) s‖ := by
  have hUp : 0 < min u₀.im (r+1) := lt_min (by simpa using hu.left_signed_im_pos) (by linarith [hu.radius_pos])
  have hLo : max l₀.im (-(r+1)) < 0 := max_lt (by simpa using hl.left_signed_im_pos) (by linarith [hl.radius_pos])
  refine ⟨sub_pos.mpr (hLo.trans hUp), ?_⟩
  have hDiff := Complex.im_le_norm (jacobiLensSegment u₀ (jacobiLensBridge r 1) t-
    jacobiLensSegment l₀ (jacobiLensBridge r (-1)) s)
  rw [sub_im] at hDiff
  linarith [(hu.upper_height_lower_bound ht).1,(hl.lower_height_upper_bound hs).1]

private theorem eventually_positive_projection_of_hasDerivAt {f : ℝ → ℂ} {d : ℂ}
    (hf : HasDerivAt f d 0) (h0 : f 0=0) (P : ℂ →L[ℝ] ℝ) (hd : 0 < P d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < P (f s) := by
  have hlim := P.continuous.continuousAt.tendsto.comp hf.tendsto_slope_zero_right
  filter_upwards [hlim.eventually (Ioi_mem_nhds hd),self_mem_nhdsWithin (s := Ioi (0:ℝ))]
    with s hs hspos
  change 0 < s at hspos
  change 0 < P (s⁻¹ • (f (0+s)-f 0)) at hs
  simp only [zero_add,h0,sub_zero,map_smul,smul_eq_mul] at hs
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hspos)).mp hs

/-- The exact inverse-ray arc has its actual first derivative in physical coordinates. -/
theorem hasDerivAt_jacobiPhaseInverse_ray (c : ℂ) :
    HasDerivAt (fun s : ℝ => jacobiPhaseInverse ((s:ℂ)*c)) (-c/4) 0 := by
  have hh := hasDerivAt_jacobiPhaseInverse_zero.comp_of_eq (0:ℂ)
    ((hasDerivAt_id (0:ℂ)).mul_const c) (by simp)
  have he : (-1/4:ℂ)*c = -c/4 := by ring
  simpa only [Function.comp_def,id_eq,one_mul,he] using hh.comp_ofReal (z := (0:ℝ))

/-- Exact inverse model rays with negative real direction enter the inward
horizontal strip at zero, with the physical imaginary sign reversed. -/
theorem eventually_jacobiPhaseInverse_ray_quadrant {c : ℂ} (hc : c.re < 0) {σ : ℝ}
    (hi : σ*c.im < 0) :
    ∀ᶠ (s : ℝ) in 𝓝[>] (0:ℝ),
      0 < (jacobiPhaseInverse ((s:ℂ)*c)).re ∧ 0 < σ*(jacobiPhaseInverse ((s:ℂ)*c)).im := by
  have h0 : jacobiPhaseInverse ((0:ℂ)*c)=0 := by simp
  have hRe := eventually_positive_projection_of_hasDerivAt (hasDerivAt_jacobiPhaseInverse_ray c) h0
    Complex.reCLM (by change 0 < (-c/4).re; simpa using div_pos (neg_pos.mpr hc) (by norm_num : (0:ℝ)<4))
  have hIm := eventually_positive_projection_of_hasDerivAt (hasDerivAt_jacobiPhaseInverse_ray c) h0
    (σ • Complex.imCLM) (by
      change 0 < σ*(-c/4).im
      have he : (-c/4).im = -c.im/4 := by simp
      rw [he]
      nlinarith)
  filter_upwards [hRe,hIm] with s hsRe hsIm
  exact ⟨hsRe,hsIm⟩

/-- At one, the exact inverse rays enter the inward horizontal strip with
the model's imaginary sign preserved. -/
theorem eventually_jacobiRightPhaseInverse_ray_quadrant {c : ℂ} (hc : c.re < 0) {σ : ℝ}
    (hi : 0 < σ*c.im) :
    ∀ᶠ (s : ℝ) in 𝓝[>] (0:ℝ),
      (jacobiRightPhaseInverse ((s:ℂ)*c)).re < 1 ∧
      0 < σ*(jacobiRightPhaseInverse ((s:ℂ)*c)).im := by
  have hh := eventually_jacobiPhaseInverse_ray_quadrant hc (σ := -σ) (by nlinarith)
  filter_upwards [hh] with s hs
  simp only [jacobiRightPhaseInverse,sub_re,sub_im,one_re,one_im]
  constructor <;> nlinarith [hs.1,hs.2]

/-- The actual lateral model rays have the signs needed by the inverse-arc geometry. -/
theorem jacobi_model_lens_ray_quadrants :
    (rhRayDir 0).re < 0 ∧ 0 < (rhRayDir 0).im ∧
    (rhRayDir 2).re < 0 ∧ (rhRayDir 2).im < 0 := by
  have hcos : Real.cos (2*Real.pi/3)=-(1/2) := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  have hsin : 0 < Real.sin (2*Real.pi/3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp only [rhRayDir,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  norm_num only [rhRayAngle,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Function.comp_def,Fin.succ_zero_eq_one,neg_mul,neg_div,Real.cos_neg,Real.sin_neg,hcos]
  simpa only [true_and,neg_lt_zero] using And.intro hsin hsin

/-- All four exact inverse lateral rays enter the required physical
quadrants at zero and one. These are the actual model-ray directions. -/
theorem eventually_jacobi_inverse_lens_quadrants :
    ∀ᶠ (s : ℝ) in 𝓝[>] (0:ℝ),
      (0 < (jacobiPhaseInverse ((s:ℂ)*rhRayDir 2)).re ∧
       0 < (jacobiPhaseInverse ((s:ℂ)*rhRayDir 2)).im) ∧
      (0 < (jacobiPhaseInverse ((s:ℂ)*rhRayDir 0)).re ∧
       (jacobiPhaseInverse ((s:ℂ)*rhRayDir 0)).im < 0) ∧
      ((jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 0)).re < 1 ∧
       0 < (jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 0)).im) ∧
      ((jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 2)).re < 1 ∧
       (jacobiRightPhaseInverse ((s:ℂ)*rhRayDir 2)).im < 0) := by
  have hdir := jacobi_model_lens_ray_quadrants
  have hLU := eventually_jacobiPhaseInverse_ray_quadrant hdir.2.2.1 (σ := 1) (by simpa using hdir.2.2.2)
  have hLL := eventually_jacobiPhaseInverse_ray_quadrant hdir.1 (σ := -1) (by nlinarith [hdir.2.1])
  have hRU := eventually_jacobiRightPhaseInverse_ray_quadrant hdir.1 (σ := 1) (by simpa using hdir.2.1)
  have hRL := eventually_jacobiRightPhaseInverse_ray_quadrant hdir.2.2.1 (σ := -1) (by nlinarith [hdir.2.2.2])
  filter_upwards [hLU,hLL,hRU,hRL] with s h0 h1 h2 h3
  exact ⟨by simpa using h0,⟨h1.1,by nlinarith [h1.2]⟩,by simpa using h2,⟨h3.1,by nlinarith [h3.2]⟩⟩

/-- Norms and physical quadrant signs suffice to verify every attachment
hypothesis; the strict horizontal bounds follow from nonzero imaginary part. -/
theorem JacobiLensAttachmentPair.of_norm_quadrants {r σ : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (hσ : |σ|=1) {z₀ z₁ : ℂ} (hz₀ : ‖z₀‖=r) (hz₁ : ‖z₁-1‖=r)
    (hRe₀ : 0 < z₀.re) (hRe₁ : z₁.re < 1)
    (hIm₀ : 0 < σ*z₀.im) (hIm₁ : 0 < σ*z₁.im) :
    JacobiLensAttachmentPair r σ z₀ z₁ := by
  have hNe₀ : z₀.im ≠ 0 := by intro he; simp [he] at hIm₀
  have hNe₁ : (z₁-1).im ≠ 0 := by intro he; simp only [sub_im,one_im,sub_zero] at he; simp [he] at hIm₁
  have hAbs₀ := Complex.abs_re_lt_norm.mpr hNe₀
  have hAbs₁ := Complex.abs_re_lt_norm.mpr hNe₁
  rw [hz₀] at hAbs₀
  rw [hz₁] at hAbs₁
  refine ⟨hr,hr',hσ,hz₀,hz₁,hRe₀,?_,?_,hRe₁,hIm₀,hIm₁⟩
  · exact (le_abs_self _).trans_lt hAbs₀
  · have hh := (abs_lt.mp hAbs₁).1
    simp only [sub_re,one_re] at hh
    linarith

/-- A canonical index for the two exterior polygon pieces in one half-plane. -/
def jacobiLensPiece (r σ : ℝ) (z₀ z₁ : ℂ) (i : Fin 2) (t : ℝ) : ℂ :=
  jacobiLensSegment (if i=0 then z₀ else z₁) (jacobiLensBridge r σ) t

/-- All four upper/lower segment pairs have a single explicit positive
uniform separation constant. -/
theorem jacobiLens_all_upper_lower_distance {r : ℝ} {u₀ u₁ l₀ l₁ : ℂ}
    (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (hl : JacobiLensAttachmentPair r (-1) l₀ l₁)
    {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (i j : Fin 2) :
    let U := min (min u₀.im u₁.im) (r+1)
    let L := max (max l₀.im l₁.im) (-(r+1))
    0 < U-L ∧ U-L ≤ ‖jacobiLensPiece r 1 u₀ u₁ i t-jacobiLensPiece r (-1) l₀ l₁ j s‖ := by
  let U := min (min u₀.im u₁.im) (r+1)
  let L := max (max l₀.im l₁.im) (-(r+1))
  have hU : 0 < U := lt_min (lt_min (by simpa using hu.left_signed_im_pos)
    (by simpa using hu.right_signed_im_pos)) (by linarith [hu.radius_pos])
  have hL : L < 0 := max_lt (max_lt (by simpa using hl.left_signed_im_pos)
    (by simpa using hl.right_signed_im_pos)) (by linarith [hl.radius_pos])
  have hUi : U ≤ (jacobiLensPiece r 1 u₀ u₁ i t).im := by
    have hB := hu.upper_height_lower_bound ht
    have h0 : U ≤ min u₀.im (r+1) := le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _)
    have h1 : U ≤ min u₁.im (r+1) := le_min ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
    fin_cases i
    · exact h0.trans hB.1
    · exact h1.trans hB.2
  have hLj : (jacobiLensPiece r (-1) l₀ l₁ j s).im ≤ L := by
    have hB := hl.lower_height_upper_bound hs
    have h0 : max l₀.im (-(r+1)) ≤ L := max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
    have h1 : max l₁.im (-(r+1)) ≤ L := max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
    fin_cases j
    · exact hB.1.trans h0
    · exact hB.2.trans h1
  refine ⟨sub_pos.mpr (hL.trans hU), ?_⟩
  have hh := Complex.im_le_norm (jacobiLensPiece r 1 u₀ u₁ i t-jacobiLensPiece r (-1) l₀ l₁ j s)
  rw [sub_im] at hh
  linarith

/-- The two-piece exterior polygon as an actual compact complex contour set. -/
def jacobiLensPolygon (r σ : ℝ) (z₀ z₁ : ℂ) : Set ℂ :=
  (jacobiLensSegment z₀ (jacobiLensBridge r σ)) '' Icc 0 1 ∪
  (jacobiLensSegment z₁ (jacobiLensBridge r σ)) '' Icc 0 1

theorem continuous_jacobiLensSegment (z B : ℂ) : Continuous (jacobiLensSegment z B) := by
  unfold jacobiLensSegment
  fun_prop

theorem isCompact_jacobiLensPolygon (r σ : ℝ) (z₀ z₁ : ℂ) : IsCompact (jacobiLensPolygon r σ z₀ z₁) :=
  (isCompact_Icc.image (continuous_jacobiLensSegment _ _)).union
    (isCompact_Icc.image (continuous_jacobiLensSegment _ _))

/-- The full compact exterior polygon lies in the actual off-cut Jacobi
outer domain, including its attachment and bridge endpoints. -/
theorem JacobiLensAttachmentPair.polygon_subset_outerDomain {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) : jacobiLensPolygon r σ z₀ z₁ ⊆ jacobiOuterDomain := by
  intro z hz
  have hIm : 0 < σ*z.im := by
    rcases hz with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact (h.signed_im_pos ht).1
    · exact (h.signed_im_pos ht).2
  exact Or.inl (by intro he; simp [he] at hIm)

/-- The outgoing directions at the matching circles are genuine unit-speed
segment directions, completing the hypotheses of the transverse Cauchy blocks. -/
theorem JacobiLensAttachmentPair.attachment_directions_norm {r σ : ℝ} {z₀ z₁ : ℂ}
    (h : JacobiLensAttachmentPair r σ z₀ z₁) :
    ‖jacobiLensUnitDirection z₀ (jacobiLensBridge r σ)‖=1 ∧
    ‖jacobiLensUnitDirection z₁ (jacobiLensBridge r σ)‖=1 := by
  constructor
  · apply norm_jacobiLensUnitDirection
    intro he
    have hh := congrArg Complex.re he
    rw [jacobiLensBridge_re] at hh
    linarith [h.left_re_lt,h.radius_lt_half]
  · apply norm_jacobiLensUnitDirection
    intro he
    have hh := congrArg Complex.re he
    rw [jacobiLensBridge_re] at hh
    linarith [h.right_re_gt,h.radius_lt_half]

end PainleveOrthogonalSymplectic
