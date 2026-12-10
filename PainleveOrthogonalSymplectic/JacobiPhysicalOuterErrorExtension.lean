import PainleveOrthogonalSymplectic.JacobiPolygonLensRegions
import PainleveOrthogonalSymplectic.JacobiFiniteErrorGluing
import Mathlib.Tactic

/-! Cancellation and analytic gluing of the actual finite error on the
middle Jacobi interval, for the constructed full polygonal lenses. -/
open Filter Set Complex SymplecticOrthogonal
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
namespace PainleveOrthogonalSymplectic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem halfplane_neBot (x : ℝ) (upper : Bool) :
    (𝓝[{z : ℂ | if upper then 0<z.im else z.im<0}] (x:ℂ)).NeBot := by
  have hh := nhdsWithin_jacobiPolygonLensEdgeSide_neBot (σ := 1) (by norm_num)
    (d := 1) (by norm_num) (x:ℂ) (!upper)
  cases upper <;> simpa [jacobiPolygonLensEdgeSide] using hh

/-- Actual common full upper/lower traces on every part of the canceled
middle interval outside the two matching disks. -/
theorem jacobiPolygonFiniteError_middle_common_trace
    {a b t r x : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    (Ψ : ℂ → RHMatrix) {u₀ u₁ l₀ l₁ : ℂ}
    (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (hl : JacobiLensAttachmentPair r (-1) l₀ l₁)
    (hx : x∈Ioo r (1-r)) :
    ∃ Q : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
        (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 Q) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ
        (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁))
        (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) (𝓝 Q) := by
  have hx01 : x∈Ioo (0:ℝ) 1 := ⟨hu.radius_pos.trans hx.1,by linarith [hx.2,hu.radius_pos]⟩
  have he : ∀ᶠ z in 𝓝 (x:ℂ), r<z.re ∧ z.re<1-r :=
    Complex.continuous_re.continuousAt.tendsto.eventually (Ioo_mem_nhds hx.1 hx.2)
  have hSel : jacobiFiniteErrorParametrix a b r (n+1) Ψ =ᶠ[𝓝 (x:ℂ)] jacobiOuterParametrix a b := by
    filter_upwards [he] with z hz
    have h0 : z∉Metric.ball (0:ℂ) r := by
      simp only [Metric.mem_ball,dist_zero_right,not_lt]
      exact (hz.1.trans_le (Complex.re_le_norm z)).le
    have h1 : z∉Metric.ball (1:ℂ) r := by
      have hh := (neg_le_abs (z-1).re).trans (Complex.abs_re_le_norm (z-1))
      simp only [sub_re,one_re] at hh
      simp only [Metric.mem_ball,dist_eq_norm,not_lt]
      linarith [hz.2]
    simp [jacobiFiniteErrorParametrix,h0,h1]
  have hDU : ∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ), (jacobiOuterParametrix a b z).det=1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact det_jacobiOuterParametrix a b (Or.inl (ne_of_gt hz))
  have hDL : ∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ), (jacobiOuterParametrix a b z).det=1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact det_jacobiOuterParametrix a b (Or.inl (ne_of_lt hz))
  obtain ⟨U,L,hU,hL,hJ⟩ := jacobiOuterParametrix_trace_jump a b hx01
  have hdet {l : Filter ℂ} [l.NeBot] {A : RHMatrix}
      (h : Tendsto (jacobiOuterParametrix a b) l (𝓝 A))
      (hd : ∀ᶠ z in l, (jacobiOuterParametrix a b z).det=1) : A.det=1 := by
    exact tendsto_nhds_unique ((continuous_id.matrix_det.continuousAt.tendsto).comp h)
      (tendsto_const_nhds.congr' (hd.mono fun _ hh => hh.symm))
  haveI hNu : (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)).NeBot := by simpa using halfplane_neBot x true
  haveI hNl : (𝓝[{z : ℂ | z.im<0}] (x:ℂ)).NeBot := by simpa using halfplane_neBot x false
  have hSides := jacobiPolygonLenses_interval_filters (n+1) hu hl hx
  exact jacobiFiniteError_interval_common_trace ha hb ht n hx01 r Ψ _ _ hSides.1 hSides.2
    (hSel.filter_mono nhdsWithin_le_nhds) (hSel.filter_mono nhdsWithin_le_nhds)
    hU hL hDU hDL (hdet hU hDU) (hdet hL hDL) (by simpa only [jacobiWeight] using! hJ)

/-- A concrete open band lying strictly between the two polygon lips and
outside the closed disks. It contains the whole middle real interval. -/
def jacobiPhysicalMiddleBand (r : ℝ) (u₀ u₁ l₀ l₁ : ℂ) : Set ℂ :=
  {z | r<z.re ∧ z.re<1-r ∧ r<‖z‖ ∧ r<‖z-1‖ ∧
    z.im<jacobiPolygonLensHeight r 1 u₀ u₁ z.re ∧
    jacobiPolygonLensHeight r (-1) l₀ l₁ z.re<z.im}

theorem isOpen_jacobiPhysicalMiddleBand {r : ℝ} {u₀ u₁ l₀ l₁ : ℂ}
    (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (hl : JacobiLensAttachmentPair r (-1) l₀ l₁) :
    IsOpen (jacobiPhysicalMiddleBand r u₀ u₁ l₀ l₁) := by
  unfold jacobiPhysicalMiddleBand
  exact (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_norm).inter
        ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
          ((isOpen_lt continuous_im ((continuous_jacobiPolygonLensHeight hu).comp continuous_re)).inter
            (isOpen_lt ((continuous_jacobiPolygonLensHeight hl).comp continuous_re) continuous_im)))))

/-- Every point of the full canceled middle interval lies in the open band. -/
theorem ofReal_mem_jacobiPhysicalMiddleBand {r x : ℝ} {u₀ u₁ l₀ l₁ : ℂ}
    (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (hl : JacobiLensAttachmentPair r (-1) l₀ l₁)
    (hx : x∈Ioo r (1-r)) : (x:ℂ)∈jacobiPhysicalMiddleBand r u₀ u₁ l₀ l₁ := by
  have hx0 : 0<x := hu.radius_pos.trans hx.1
  have hx1 : x<1 := by linarith [hx.2,hu.radius_pos]
  have huH := (jacobiPolygonLensHeight_signed_bounds hu
    ⟨(hu.left_re_lt.trans hx.1).le,(hx.2.trans hu.right_re_gt).le⟩).1
  have hlH := (jacobiPolygonLensHeight_signed_bounds hl
    ⟨(hl.left_re_lt.trans hx.1).le,(hx.2.trans hl.right_re_gt).le⟩).1
  refine ⟨hx.1,hx.2,?_,?_,?_,?_⟩
  · simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0] using hx.1
  · rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hx1)]
    linarith [hx.2]
  · simpa using huH
  · simpa using hlH

private theorem band_lenses {r : ℝ} {u₀ u₁ l₀ l₁ z : ℂ}
    (hu : JacobiLensAttachmentPair r 1 u₀ u₁) (hl : JacobiLensAttachmentPair r (-1) l₀ l₁)
    (N : ℕ) (hz : z∈jacobiPhysicalMiddleBand r u₀ u₁ l₀ l₁) :
    (z∈jacobiPolygonUpperLens N r u₀ u₁ ↔ 0<z.im) ∧
    (z∈jacobiPolygonLowerLens N r l₀ l₁ ↔ z.im<0) := by
  rcases hz with ⟨h0,h1,hn0,hn1,htop,hbottom⟩
  have hn0' : z∉Metric.ball (0:ℂ) r := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hn0.le
  have hn1' : z∉Metric.ball (1:ℂ) r := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hn1.le
  have hu0 : u₀.re<z.re := hu.left_re_lt.trans h0
  have hu1 : z.re<u₁.re := h1.trans hu.right_re_gt
  have hl0 : l₀.re<z.re := hl.left_re_lt.trans h0
  have hl1 : z.re<l₁.re := h1.trans hl.right_re_gt
  constructor
  · simp [jacobiPolygonUpperLens,jacobiPolygonGlobalLensRegion,jacobiPolygonLensRegion,
      jacobiPolygonLensStrip,hn0',hn1',hu0,hu1,htop,hn0,hn1]
  · simp [jacobiPolygonLowerLens,jacobiPolygonGlobalLensRegion,jacobiPolygonLensRegion,
      jacobiPolygonLensStrip,hn0',hn1',hl0,hl1,hbottom,hn0,hn1]

private theorem analytic_inv {A : ℂ → RHMatrix} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hd : ∀ᶠ w in 𝓝 z, (A w).det=1) :
    AnalyticAt ℂ (fun w => (A w)⁻¹) z := by
  have ha := analyticAt_rhQuotient (f := fun _ : ℂ => (1:RHMatrix)) (g := A) analyticAt_const hA
  have ha' : AnalyticAt ℂ (fun w => (A w).adjugate) z := by simpa only [rhQuotient,one_mul] using ha
  apply ha'.congr
  filter_upwards [hd] with w hw
  symm
  apply Matrix.inv_eq_right_inv
  simp [Matrix.mul_adjugate,hw]

private theorem analytic_lower {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => rhLower (f w)) z := by
  have he : (fun w => rhLower (f w)) = fun w => (1:RHMatrix)+f w • Matrix.single 1 0 (1:ℂ) := by
    funext w
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhLower]
  rw [he]
  exact analyticAt_const.add (hf.smul analyticAt_const)

/-- Actual analyticity off the real line in the band between the two lips. -/
theorem analyticAt_jacobiPolygonFiniteError_middle
    {a b t r : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix)
    {u₀ u₁ l₀ l₁ z : ℂ} (hu : JacobiLensAttachmentPair r 1 u₀ u₁)
    (hl : JacobiLensAttachmentPair r (-1) l₀ l₁)
    (hz : z∈jacobiPhysicalMiddleBand r u₀ u₁ l₀ l₁) (hi : z.im≠0) :
    AnalyticAt ℂ (jacobiFiniteErrorMatrix ha hb ht n r Ψ
      (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁)) z := by
  let upper := jacobiPolygonUpperLens (n+1) r u₀ u₁
  let lower := jacobiPolygonLowerLens (n+1) r l₀ l₁
  have hOut : z∈jacobiOuterDomain := Or.inl hi
  have hBand : ∀ᶠ w in 𝓝 z, w∈jacobiPhysicalMiddleBand r u₀ u₁ l₀ l₁ :=
    (isOpen_jacobiPhysicalMiddleBand hu hl).mem_nhds hz
  have hIm : ∀ᶠ w in 𝓝 z, w.im≠0 := (isOpen_ne_fun continuous_im continuous_const).mem_nhds hi
  have hT := analyticOnNhd_jacobiLensT ha hb ht n z hOut
  have hW : AnalyticAt ℂ (jacobiLensWeight a b) z :=
    (analyticAt_id.cpow analyticAt_const (Or.inr hi)).mul
      ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const (Or.inr (by simpa using neg_ne_zero.mpr hi)))
  have hd : AnalyticAt ℂ (jacobiLensDecay (n+1) a b) z :=
    ((((analyticOnNhd_jacobiLensPhase z hOut).pow _).inv
      (pow_ne_zero _ (jacobiLensPhase_ne_zero hOut))).div hW (jacobiLensWeight_ne_zero a b hOut))
  have hS : AnalyticAt ℂ (jacobiLensS ha hb ht n upper lower) z := by
    rcases lt_or_gt_of_ne hi with hneg|hpos
    · have he : ∀ᶠ w in 𝓝 z, w.im<0 := continuous_im.continuousAt.tendsto.eventually (Iio_mem_nhds hneg)
      apply (hT.mul (analytic_lower hd)).congr
      filter_upwards [hBand,he] with w hw him
      have hp := band_lenses hu hl (n+1) hw
      simp [jacobiLensS,upper,lower,mt hp.1.mp (not_lt_of_ge him.le),hp.2.mpr him]
    · have he : ∀ᶠ w in 𝓝 z, 0<w.im := continuous_im.continuousAt.tendsto.eventually (Ioi_mem_nhds hpos)
      apply (hT.mul (analytic_lower hd.neg)).congr
      filter_upwards [hBand,he] with w hw him
      have hp := band_lenses hu hl (n+1) hw
      simp [jacobiLensS,upper,lower,hp.1.mpr him]
  have hO := analyticAt_jacobiOuterParametrix a b hOut
  have hOi := analytic_inv hO (hIm.mono fun w hw => det_jacobiOuterParametrix a b (Or.inl hw))
  apply (hS.mul hOi).congr
  filter_upwards [hBand] with w hw
  have h0 : w∉Metric.ball (0:ℂ) r := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hw.2.2.1.le
  have h1 : w∉Metric.ball (1:ℂ) r := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hw.2.2.2.1.le
  simp [jacobiFiniteErrorMatrix,jacobiFiniteErrorParametrix,h0,h1,upper,lower]

/-- The canceled middle interval is included in an actual analytic extension;
no analyticity or trace assumption on the error matrix is supplied. -/
theorem exists_jacobiPolygonFiniteError_middle_extension
    {a b t r : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix)
    {u₀ u₁ l₀ l₁ : ℂ} (hu : JacobiLensAttachmentPair r 1 u₀ u₁)
    (hl : JacobiLensAttachmentPair r (-1) l₀ l₁) :
    ∃ F : ℂ → RHMatrix, AnalyticOnNhd ℂ F (jacobiPhysicalMiddleBand r u₀ u₁ l₀ l₁) ∧
      (∀ z∈jacobiPhysicalMiddleBand r u₀ u₁ l₀ l₁, z.im≠0 →
        F z=jacobiFiniteErrorMatrix ha hb ht n r Ψ
          (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁) z) := by
  let R := jacobiFiniteErrorMatrix ha hb ht n r Ψ
    (jacobiPolygonUpperLens (n+1) r u₀ u₁) (jacobiPolygonLowerLens (n+1) r l₀ l₁)
  have hTrace (z : ℂ) (hz : z∈jacobiPhysicalMiddleBand r u₀ u₁ l₀ l₁) (he : z.im=0) :
      ∃ Q : RHMatrix, Tendsto R (𝓝[{w : ℂ | 0<w.im}] z) (𝓝 Q) ∧
        Tendsto R (𝓝[{w : ℂ | w.im<0}] z) (𝓝 Q) := by
    have hcast : (z.re:ℂ)=z := Complex.ext rfl (by simpa using he.symm)
    simpa only [hcast,R] using jacobiPolygonFiniteError_middle_common_trace ha hb ht n Ψ hu hl
      (x := z.re) ⟨hz.1,hz.2.1⟩
  obtain ⟨F,hF,hEq,_htrace⟩ := exists_analyticOnNhd_of_matching_horizontal_traces
    (isOpen_jacobiPhysicalMiddleBand hu hl) 0
    (fun z hz hi => analyticAt_jacobiPolygonFiniteError_middle ha hb ht n Ψ hu hl hz hi) hTrace
  exact ⟨F,hF,hEq⟩

end PainleveOrthogonalSymplectic
end
