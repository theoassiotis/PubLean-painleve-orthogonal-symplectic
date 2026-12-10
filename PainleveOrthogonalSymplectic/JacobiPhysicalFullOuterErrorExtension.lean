import PainleveOrthogonalSymplectic.JacobiPhysicalOuterErrorExtension
import PainleveOrthogonalSymplectic.JacobiPhysicalCircleDensity
import Mathlib.Tactic

/-! Analytic continuation of the actual finite Jacobi error throughout the
exterior of both closed matching disks, with only the polygon lips removed. -/
open Filter Set Complex SymplecticOrthogonal
open scoped Topology Matrix Matrix.Norms.Operator Real ComplexConjugate
noncomputable section
namespace PainleveOrthogonalSymplectic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem polygon_line_left (p q : ℂ) : jacobiPolygonLineHeight p q p.re=p.im := by
  simp [jacobiPolygonLineHeight]

private theorem polygon_line_right {p q : ℂ} (h : p.re≠q.re) :
    jacobiPolygonLineHeight p q q.re=q.im := by
  unfold jacobiPolygonLineHeight
  field_simp
  <;> ring

private theorem polygon_height_endpoints {r σ : ℝ} {p q : ℂ}
    (h : JacobiLensAttachmentPair r σ p q) :
    jacobiPolygonLensHeight r σ p q p.re=p.im ∧
      jacobiPolygonLensHeight r σ p q q.re=q.im := by
  have hp : p.re≤1/2 := by linarith [h.left_re_lt,h.radius_lt_half]
  have hq : ¬q.re≤1/2 := by linarith [h.right_re_gt,h.radius_lt_half]
  constructor
  · rw [jacobiPolygonLensHeight,if_pos hp,polygon_line_left]
  · rw [jacobiPolygonLensHeight,if_neg hq]
    apply polygon_line_right
    simp only [jacobiLensBridge_re]
    linarith

/-- Every point of the piecewise affine graph between its endpoints belongs
to the actual compact polygon, including the bridge. -/
theorem mem_jacobiLensPolygon_of_height {r σ : ℝ} {p q z : ℂ}
    (h : JacobiLensAttachmentPair r σ p q) (hx : p.re≤z.re ∧ z.re≤q.re)
    (hy : z.im=jacobiPolygonLensHeight r σ p q z.re) :
    z∈jacobiLensPolygon r σ p q := by
  have hp : p.re<1/2 := by linarith [h.left_re_lt,h.radius_lt_half]
  have hq : 1/2<q.re := by linarith [h.right_re_gt,h.radius_lt_half]
  by_cases hh : z.re≤1/2
  · let t := (z.re-p.re)/(1/2-p.re)
    have hd : 0<1/2-p.re := sub_pos.mpr hp
    have ht : t∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le,
      (div_le_one hd).mpr (by linarith)⟩
    apply Or.inl
    refine ⟨t,ht,?_⟩
    apply Complex.ext
    · simp only [jacobiLensSegment,add_re,mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,sub_re,jacobiLensBridge_re]
      dsimp [t]
      field_simp [show 1-p.re*2≠0 by linarith, show -1+q.re*2≠0 by linarith, ne_of_gt hd]
      <;> ring
      all_goals field_simp [show -1+q.re*2≠0 by linarith]
      all_goals ring
    · rw [hy]
      rw [show jacobiPolygonLensHeight r σ p q z.re=
        jacobiPolygonLineHeight p (jacobiLensBridge r σ) z.re from if_pos hh]
      simp only [jacobiLensSegment,add_im,mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,zero_add,sub_im,jacobiPolygonLineHeight,jacobiLensBridge_re]
      dsimp [t]
      ring
  · let t := (q.re-z.re)/(q.re-1/2)
    have hd : 0<q.re-1/2 := sub_pos.mpr hq
    have ht : t∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx.2) hd.le,
      (div_le_one hd).mpr (by linarith [not_le.mp hh])⟩
    apply Or.inr
    refine ⟨t,ht,?_⟩
    apply Complex.ext
    · simp only [jacobiLensSegment,add_re,mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,sub_re,jacobiLensBridge_re]
      dsimp [t]
      field_simp [show 1-p.re*2≠0 by linarith, show -1+q.re*2≠0 by linarith, ne_of_gt hd]
      <;> ring
      all_goals field_simp [show -1+q.re*2≠0 by linarith]
      all_goals ring
    · rw [hy]
      rw [show jacobiPolygonLensHeight r σ p q z.re=
        jacobiPolygonLineHeight (jacobiLensBridge r σ) q z.re from if_neg hh]
      simp only [jacobiLensSegment,add_im,mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,zero_add,sub_im,jacobiPolygonLineHeight,jacobiLensBridge_re]
      dsimp [t]
      field_simp [show 1-p.re*2≠0 by linarith, show -1+q.re*2≠0 by linarith, ne_of_gt hd]
      <;> ring
      all_goals field_simp [show -1+q.re*2≠0 by linarith]
      all_goals ring


private theorem norm_le_of_signed_height {σ : ℝ} (hσ : |σ|=1) {p z : ℂ}
    (hre : z.re=p.re) (h0 : 0≤σ*z.im) (hle : σ*z.im≤σ*p.im) : ‖z‖≤‖p‖ := by
  have hs : σ^2=1 := by rw [←sq_abs,hσ]; norm_num
  have hz : (σ*z.im)^2=z.im^2 := by rw [mul_pow,hs,one_mul]
  have hp : (σ*p.im)^2=p.im^2 := by rw [mul_pow,hs,one_mul]
  have hi : z.im^2≤p.im^2 := by nlinarith [sq_nonneg (σ*p.im-σ*z.im)]
  have hn : Complex.normSq z≤Complex.normSq p := by
    simp only [Complex.normSq_apply,hre]
    nlinarith
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg z,norm_nonneg p]

/-- Outside both closed disks, the only nonreal boundary of a graph lens
region is its actual polygon. -/
theorem mem_jacobiPolygonLensRegion_of_mem_closure {r σ : ℝ} {p q z : ℂ}
    (h : JacobiLensAttachmentPair r σ p q) (hz : z∈closure (jacobiPolygonLensRegion r σ p q))
    (h0 : r<‖z‖) (h1 : r<‖z-1‖) (hi : z.im≠0) (hpoly : z∉jacobiLensPolygon r σ p q) :
    z∈jacobiPolygonLensRegion r σ p q := by
  have hx0 : p.re≤z.re := ContinuousWithinAt.closure_le hz continuousWithinAt_const
    continuous_re.continuousAt.continuousWithinAt (fun w hw => hw.1.1.le)
  have hx1 : z.re≤q.re := ContinuousWithinAt.closure_le hz
    continuous_re.continuousAt.continuousWithinAt continuousWithinAt_const (fun w hw => hw.1.2.1.le)
  have hy0 : 0≤σ*z.im := ContinuousWithinAt.closure_le hz continuousWithinAt_const
    (continuous_const.mul continuous_im).continuousAt.continuousWithinAt (fun w hw => hw.1.2.2.1.le)
  have hyg : σ*z.im≤σ*jacobiPolygonLensHeight r σ p q z.re :=
    ContinuousWithinAt.closure_le hz
      (continuous_const.mul continuous_im).continuousAt.continuousWithinAt
      (continuous_const.mul ((continuous_jacobiPolygonLensHeight h).comp continuous_re)).continuousAt.continuousWithinAt
      (fun w hw => hw.1.2.2.2.le)
  have hσ : σ≠0 := by intro he; have hs := h.sign_abs; simp [he] at hs
  have hypos : 0<σ*z.im := lt_of_le_of_ne hy0 (Ne.symm (mul_ne_zero hσ hi))
  have hre0 : p.re<z.re := by
    apply lt_of_le_of_ne hx0
    intro he
    have he' := (polygon_height_endpoints h).1
    rw [←he,he'] at hyg
    have hn := norm_le_of_signed_height h.sign_abs he.symm hy0 hyg
    rw [h.left_norm] at hn
    linarith
  have hre1 : z.re<q.re := by
    apply lt_of_le_of_ne hx1
    intro he
    rw [he,(polygon_height_endpoints h).2] at hyg
    have hn := norm_le_of_signed_height h.sign_abs
      (p := q-1) (z := z-1) (by simpa using congrArg (fun x : ℝ => x-1) he)
      (by simpa using hy0) (by simpa using hyg)
    rw [h.right_norm] at hn
    linarith
  have hylt : σ*z.im<σ*jacobiPolygonLensHeight r σ p q z.re := by
    apply lt_of_le_of_ne hyg
    intro he
    apply hpoly
    apply mem_jacobiLensPolygon_of_height h ⟨hx0,hx1⟩
    exact mul_left_cancel₀ hσ he
  exact ⟨⟨hre0,hre1,hypos,hylt⟩,h0,h1⟩

/-- Full Euclidean local constancy of the exterior lens selector away from
the polygon and real line. -/
theorem eventually_jacobiPolygonLensRegion_mem_iff_off_polygon {r σ : ℝ} {p q z : ℂ}
    (h : JacobiLensAttachmentPair r σ p q) (h0 : r<‖z‖) (h1 : r<‖z-1‖)
    (hi : z.im≠0) (hpoly : z∉jacobiLensPolygon r σ p q) :
    ∀ᶠ w in 𝓝 z, w∈jacobiPolygonLensRegion r σ p q ↔ z∈jacobiPolygonLensRegion r σ p q := by
  by_cases hm : z∈jacobiPolygonLensRegion r σ p q
  · have he : ∀ᶠ w in 𝓝 z, w∈jacobiPolygonLensRegion r σ p q := (isOpen_jacobiPolygonLensRegion h).mem_nhds hm
    exact he.mono fun _ hw => iff_of_true hw hm
  · have hc : z∉closure (jacobiPolygonLensRegion r σ p q) :=
      fun hc => hm (mem_jacobiPolygonLensRegion_of_mem_closure h hc h0 h1 hi hpoly)
    have he : ∀ᶠ w in 𝓝 z, w∉closure (jacobiPolygonLensRegion r σ p q) := isClosed_closure.isOpen_compl.mem_nhds hc
    exact he.mono fun w hw => iff_of_false (fun hh => hw (subset_closure hh)) hm

private theorem eventually_polygon_region_mem_iff_offcut {r σ : ℝ} {p q z : ℂ}
    (h : JacobiLensAttachmentPair r σ p q) (h0 : r<‖z‖) (h1 : r<‖z-1‖)
    (hOut : z∈jacobiOuterDomain) (hpoly : z∉jacobiLensPolygon r σ p q) :
    ∀ᶠ w in 𝓝 z, w∈jacobiPolygonLensRegion r σ p q ↔ z∈jacobiPolygonLensRegion r σ p q := by
  rcases hOut with hi|hx|hx
  · exact eventually_jacobiPolygonLensRegion_mem_iff_off_polygon h h0 h1 hi hpoly
  · have hx' : z.re<p.re := hx.trans h.left_re_pos
    have he := continuous_re.continuousAt.tendsto.eventually (Iio_mem_nhds hx')
    have hn : z∉jacobiPolygonLensRegion r σ p q := fun hm => (not_lt_of_ge hx'.le) hm.1.1
    exact he.mono fun w hw => iff_of_false (fun hm => (not_lt_of_ge hw.le) hm.1.1) hn
  · have hx' : q.re<z.re := h.right_re_lt_one.trans hx
    have he := continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds hx')
    have hn : z∉jacobiPolygonLensRegion r σ p q := fun hm => (not_lt_of_ge hx'.le) hm.1.2.1
    exact he.mono fun w hw => iff_of_false (fun hm => (not_lt_of_ge hw.le) hm.1.2.1) hn

/-- Full selector constancy for the complete physical lens throughout the
exterior off-cut domain away from the actual polygon. -/
theorem eventually_jacobiPolygonGlobalLensRegion_mem_iff_outer {r σ : ℝ} {p q z : ℂ}
    (h : JacobiLensAttachmentPair r σ p q) (leftSector rightSector : Set ℂ)
    (h0 : r<‖z‖) (h1 : r<‖z-1‖) (hOut : z∈jacobiOuterDomain)
    (hpoly : z∉jacobiLensPolygon r σ p q) :
    ∀ᶠ w in 𝓝 z,
      w∈jacobiPolygonGlobalLensRegion r σ p q leftSector rightSector ↔
        z∈jacobiPolygonGlobalLensRegion r σ p q leftSector rightSector := by
  have h0' : z∉Metric.ball (0:ℂ) r := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using h0.le
  have h1' : z∉Metric.ball (1:ℂ) r := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using h1.le
  have he0 : ∀ᶠ w in 𝓝 z, r<‖w‖ := continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds h0)
  have hc : Continuous (fun w : ℂ => ‖w-1‖) := (continuous_id.sub continuous_const).norm
  have he1 : ∀ᶠ w in 𝓝 z, r<‖w-1‖ := hc.continuousAt.tendsto.eventually (Ioi_mem_nhds h1)
  filter_upwards [he0,he1,eventually_polygon_region_mem_iff_offcut h h0 h1 hOut hpoly] with w hw0 hw1 hm
  have hw0' : w∉Metric.ball (0:ℂ) r := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hw0.le
  have hw1' : w∉Metric.ball (1:ℂ) r := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hw1.le
  simpa only [jacobiPolygonGlobalLensRegion,Set.mem_union,Set.mem_inter_iff,h0',h1',hw0',hw1',false_and,false_or] using hm

/-- The full physical exterior with the compact polygon lips removed.
The canceled middle interval is part of this open domain. -/
def jacobiPhysicalFullOuterDomain (r : ℝ) (u₀ u₁ l₀ l₁ : ℂ) : Set ℂ :=
  {z | r<‖z‖ ∧ r<‖z-1‖} \ (jacobiLensPolygon r 1 u₀ u₁ ∪ jacobiLensPolygon r (-1) l₀ l₁)

theorem isOpen_jacobiPhysicalFullOuterDomain (r : ℝ) (u₀ u₁ l₀ l₁ : ℂ) :
    IsOpen (jacobiPhysicalFullOuterDomain r u₀ u₁ l₀ l₁) := by
  have hn : IsOpen {z : ℂ | r<‖z‖ ∧ r<‖z-1‖} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  have hp : IsClosed (jacobiLensPolygon r 1 u₀ u₁ ∪ jacobiLensPolygon r (-1) l₀ l₁) :=
    ((isCompact_jacobiLensPolygon _ _ _ _).union (isCompact_jacobiLensPolygon _ _ _ _)).isClosed
  exact hn.sdiff hp

/-- Actual finite-error analyticity on the whole exterior off-cut domain.
No local selector or analytic-error hypothesis is supplied. -/
theorem analyticAt_jacobiPolygonFiniteError_full_outer_offcut
    {a b t r : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix)
    {u₀ u₁ l₀ l₁ z : ℂ} (hu : JacobiLensAttachmentPair r 1 u₀ u₁)
    (hl : JacobiLensAttachmentPair r (-1) l₀ l₁)
    (hz : z∈jacobiPhysicalFullOuterDomain r u₀ u₁ l₀ l₁) (hOut : z∈jacobiOuterDomain) :
    AnalyticAt ℂ (jacobiFiniteErrorMatrix ha hb ht n r Ψ
      (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁)) z := by
  classical
  let upper := jacobiPolygonUpperLens (n+1) r u₀ u₁
  let lower := jacobiPolygonLowerLens (n+1) r l₀ l₁
  let u := decide (z∈upper)
  let l := decide (z∈lower)
  have h0' : z∉Metric.ball (0:ℂ) r := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hz.1.1.le
  have h1' : z∉Metric.ball (1:ℂ) r := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hz.1.2.le
  have hActive : (u=true ∨ l=true) → z.im≠0 := by
    intro hm hi
    have hU : z∈upper ↔ z∈jacobiPolygonLensRegion r 1 u₀ u₁ := by
      simp only [upper,jacobiPolygonUpperLens,jacobiPolygonGlobalLensRegion,Set.mem_union,
        Set.mem_inter_iff,h0',h1',false_and,false_or]
    have hL : z∈lower ↔ z∈jacobiPolygonLensRegion r (-1) l₀ l₁ := by
      simp only [lower,jacobiPolygonLowerLens,jacobiPolygonGlobalLensRegion,Set.mem_union,
        Set.mem_inter_iff,h0',h1',false_and,false_or]
    rcases hm with hm|hm
    · have hp := jacobiPolygonLensRegion_signed_im (hU.mp (of_decide_eq_true hm))
      simp [hi] at hp
    · have hp := jacobiPolygonLensRegion_signed_im (hL.mp (of_decide_eq_true hm))
      simp [hi] at hp
  have hU := eventually_jacobiPolygonGlobalLensRegion_mem_iff_outer hu
    (jacobiLeftLensUpperSector (n+1)) (jacobiRightUpperModelSector (n+1)) hz.1.1 hz.1.2 hOut
    (fun hm => hz.2 (Or.inl hm))
  have hL := eventually_jacobiPolygonGlobalLensRegion_mem_iff_outer hl
    (jacobiLeftLensLowerSector (n+1)) (jacobiRightLowerModelSector (n+1)) hz.1.1 hz.1.2 hOut
    (fun hm => hz.2 (Or.inr hm))
  have he0 : ∀ᶠ w in 𝓝 z, r<‖w‖ := continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds hz.1.1)
  have hc : Continuous (fun w : ℂ => ‖w-1‖) := (continuous_id.sub continuous_const).norm
  have he1 : ∀ᶠ w in 𝓝 z, r<‖w-1‖ := hc.continuousAt.tendsto.eventually (Ioi_mem_nhds hz.1.2)
  apply (analyticAt_jacobiPhysicalCirclePlus ha hb ht n u l hOut hActive).congr
  filter_upwards [hU,hL,he0,he1] with w hwU hwL hw0 hw1
  have hw0' : w∉Metric.ball (0:ℂ) r := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hw0.le
  have hw1' : w∉Metric.ball (1:ℂ) r := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hw1.le
  by_cases hu' : z∈upper
  · have hwu : w∈upper := hwU.mpr hu'
    simp [jacobiPhysicalCirclePlus,jacobiPhysicalCircleBranch,jacobiFiniteErrorMatrix,
      jacobiFiniteErrorParametrix,jacobiLensS,u,l,hu',hwu,upper,lower,hw0',hw1']
  · have hwu : w∉upper := mt hwU.mp hu'
    by_cases hl' : z∈lower
    · have hwl : w∈lower := hwL.mpr hl'
      simp [jacobiPhysicalCirclePlus,jacobiPhysicalCircleBranch,jacobiFiniteErrorMatrix,
        jacobiFiniteErrorParametrix,jacobiLensS,u,l,hu',hl',hwu,hwl,upper,lower,hw0',hw1']
    · have hwl : w∉lower := mt hwL.mp hl'
      simp [jacobiPhysicalCirclePlus,jacobiPhysicalCircleBranch,jacobiFiniteErrorMatrix,
        jacobiFiniteErrorParametrix,jacobiLensS,u,l,hu',hl',hwu,hwl,upper,lower,hw0',hw1']

/-- The entire canceled middle interval lies in the full exterior domain. -/
theorem ofReal_mem_jacobiPhysicalFullOuterDomain {r x : ℝ} {u₀ u₁ l₀ l₁ : ℂ}
    (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (hl : JacobiLensAttachmentPair r (-1) l₀ l₁)
    (hx : x∈Ioo r (1-r)) : (x:ℂ)∈jacobiPhysicalFullOuterDomain r u₀ u₁ l₀ l₁ := by
  have hb := ofReal_mem_jacobiPhysicalMiddleBand hu hl hx
  refine ⟨⟨hb.2.2.1,hb.2.2.2.1⟩,?_⟩
  have hn : (x:ℂ)∉jacobiOuterDomain := by
    intro ho
    rcases ho with hi|h0|h1
    · simp at hi
    · simp only [Complex.ofReal_re] at h0; linarith [hx.1,hu.radius_pos]
    · simp only [Complex.ofReal_re] at h1; linarith [hx.2,hu.radius_pos]
  rintro (hp|hp)
  · exact hn (hu.polygon_subset_outerDomain hp)
  · exact hn (hl.polygon_subset_outerDomain hp)

private theorem real_exterior_cases {r : ℝ} {u₀ u₁ l₀ l₁ z : ℂ}
    (hz : z∈jacobiPhysicalFullOuterDomain r u₀ u₁ l₀ l₁) (hi : z.im=0) :
    z∈jacobiOuterDomain ∨ z.re∈Ioo r (1-r) := by
  by_cases h0 : z.re<0
  · exact Or.inl (Or.inr (Or.inl h0))
  by_cases h1 : 1<z.re
  · exact Or.inl (Or.inr (Or.inr h1))
  have hx0 : 0≤z.re := le_of_not_gt h0
  have hx1 : z.re≤1 := le_of_not_gt h1
  have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hi.symm)
  have hn0 : ‖z‖=z.re := by
    simpa only [Complex.norm_real,Real.norm_of_nonneg hx0] using congrArg norm he.symm
  have hn1 : ‖z-1‖=1-z.re := by
    rw [←he,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx1)]
    simp only [Complex.ofReal_re]
    ring
  have hh := hz.1.2
  rw [hn1] at hh
  exact Or.inr ⟨by simpa only [hn0] using hz.1.1,by linarith⟩

/-- Actual common full traces at every real point of the complete exterior,
including the canceled middle interval and both far real rays. -/
theorem jacobiPolygonFiniteError_full_outer_common_trace
    {a b t r : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix)
    {u₀ u₁ l₀ l₁ z : ℂ} (hu : JacobiLensAttachmentPair r 1 u₀ u₁)
    (hl : JacobiLensAttachmentPair r (-1) l₀ l₁)
    (hz : z∈jacobiPhysicalFullOuterDomain r u₀ u₁ l₀ l₁) (hi : z.im=0) :
    ∃ Q : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
        (𝓝[{w : ℂ | 0<w.im}] z) (𝓝 Q) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
        (𝓝[{w : ℂ | w.im<0}] z) (𝓝 Q) := by
  rcases real_exterior_cases hz hi with hout|hmid
  · have hc := (analyticAt_jacobiPolygonFiniteError_full_outer_offcut ha hb ht n Ψ hu hl hz hout).continuousAt.tendsto
    exact ⟨_,hc.mono_left nhdsWithin_le_nhds,hc.mono_left nhdsWithin_le_nhds⟩
  · have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hi.symm)
    simpa only [he] using jacobiPolygonFiniteError_middle_common_trace ha hb ht n Ψ hu hl hmid

/-- The actual finite error has an analytic continuation on the full
exterior of the two closed disks, with only the actual polygon removed.
Its agreement and all real-line traces are literal matrix equalities. -/
theorem exists_jacobiPolygonFiniteError_full_outer_extension
    {a b t r : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix)
    {u₀ u₁ l₀ l₁ : ℂ} (hu : JacobiLensAttachmentPair r 1 u₀ u₁)
    (hl : JacobiLensAttachmentPair r (-1) l₀ l₁) :
    ∃ F : ℂ → RHMatrix, AnalyticOnNhd ℂ F (jacobiPhysicalFullOuterDomain r u₀ u₁ l₀ l₁) ∧
      (∀ z∈jacobiPhysicalFullOuterDomain r u₀ u₁ l₀ l₁, z∈jacobiOuterDomain →
        F z=jacobiFiniteErrorMatrix ha hb ht n r Ψ
          (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁) z) ∧
      ∀ z∈jacobiPhysicalFullOuterDomain r u₀ u₁ l₀ l₁, z.im=0 →
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
          (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
          (𝓝[{w : ℂ | 0<w.im}] z) (𝓝 (F z)) ∧
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
          (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
          (𝓝[{w : ℂ | w.im<0}] z) (𝓝 (F z)) := by
  obtain ⟨F,hF,hEq,hTrace⟩ := exists_analyticOnNhd_of_matching_horizontal_traces
    (isOpen_jacobiPhysicalFullOuterDomain r u₀ u₁ l₀ l₁) 0
    (fun z hz hi => analyticAt_jacobiPolygonFiniteError_full_outer_offcut ha hb ht n Ψ hu hl hz (Or.inl hi))
    (fun z hz hi => jacobiPolygonFiniteError_full_outer_common_trace ha hb ht n Ψ hu hl hz hi)
  refine ⟨F,hF,?_,hTrace⟩
  intro z hz hout
  by_cases hi : z.im=0
  · have hh := nhdsWithin_jacobiPolygonLensEdgeSide_neBot (σ := 1) (by norm_num)
      (d := 1) (by norm_num) z false
    haveI hN : (𝓝[{w : ℂ | 0<w.im}] z).NeBot := by
      simpa [jacobiPolygonLensEdgeSide,hi] using hh
    have hR := (analyticAt_jacobiPolygonFiniteError_full_outer_offcut ha hb ht n Ψ hu hl hz hout).continuousAt.tendsto
    exact (tendsto_nhds_unique (hR.mono_left nhdsWithin_le_nhds) (hTrace z hz hi).1).symm
  · exact hEq z hz hi

end PainleveOrthogonalSymplectic
end
