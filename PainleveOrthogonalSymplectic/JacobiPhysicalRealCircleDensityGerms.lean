import PainleveOrthogonalSymplectic.JacobiPhysicalCircleValues
import PainleveOrthogonalSymplectic.JacobiRightFixedIntervalTrace
import PainleveOrthogonalSymplectic.JacobiPhysicalOuterErrorExtension
import Mathlib.Tactic

/-! Actual analytic ratio and density germs at real matching-circle points.
The upper and lower physical branches are kept explicit until their common
interval jumps have been canceled. -/

open Complex Filter Set SymplecticOrthogonal
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open private circleDensity_analytic_inverse from PainleveOrthogonalSymplectic.JacobiPhysicalCircleDensity
open private tendsto_matrix_inv_of_det_one from PainleveOrthogonalSymplectic.JacobiFiniteErrorMatrix
open private physicalCircle_lensS_eq_branch from PainleveOrthogonalSymplectic.JacobiPhysicalCircleTraces

/-- The actual opened FIK branches adjacent to the physical interval. -/
def jacobiRealOpened {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) : ℂ → RHMatrix :=
  jacobiLensS ha hb ht n {z | 0<z.im} {z | z.im<0}

/-- Division by a local or outer matrix before choosing a circle side. -/
def jacobiRealQuotient {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    (P : ℂ → RHMatrix) (z : ℂ) : RHMatrix := jacobiRealOpened ha hb ht n z * (P z)⁻¹

theorem analyticAt_jacobiRealOpened {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) {z : ℂ} (hi : z.im≠0) :
    AnalyticAt ℂ (jacobiRealOpened ha hb ht n) z := by
  have hT := analyticOnNhd_jacobiLensT ha hb ht n z (Or.inl hi)
  rcases lt_or_gt_of_ne hi with hn|hp
  · apply (hT.mul (analyticAt_jacobiPhysicalCircleBranch (N:=n+1) (a:=a) (b:=b)
      (u:=false) (l:=true) (fun _ => hi))).congr
    filter_upwards [continuous_im.continuousAt.eventually (Iio_mem_nhds hn)] with w hw
    simp [jacobiRealOpened,jacobiLensS,jacobiPhysicalCircleBranch,hw,not_lt_of_ge hw.le]
  · apply (hT.mul (analyticAt_jacobiPhysicalCircleBranch (N:=n+1) (a:=a) (b:=b)
      (u:=true) (l:=false) (fun _ => hi))).congr
    filter_upwards [continuous_im.continuousAt.eventually (Ioi_mem_nhds hp)] with w hw
    simp [jacobiRealOpened,jacobiLensS,jacobiPhysicalCircleBranch,hw]

theorem analyticAt_jacobiRealQuotient {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) {P : ℂ → RHMatrix} {z : ℂ}
    (hi : z.im≠0) (hP : AnalyticAt ℂ P z) (hDet : (P z).det=1) :
    AnalyticAt ℂ (jacobiRealQuotient ha hb ht n P) z :=
  (analyticAt_jacobiRealOpened ha hb ht n hi).mul (circleDensity_analytic_inverse hP hDet)

/-- Exact common full half-plane traces of the actual ratio, from the
actual local weighted jump. No trace or regularity of the ratio is assumed. -/
theorem jacobiRealQuotient_common_trace {a b t x : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (hx : x∈Ioo (0:ℝ) 1)
    {P : ℂ → RHMatrix} {p m : RHMatrix}
    (hp : Tendsto P (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 p))
    (hm : Tendsto P (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) (𝓝 m))
    (hD : ∀ᶠ z in 𝓝 (x:ℂ), z.im≠0 → (P z).det=1)
    (hJ : p=m*jacobiOuterJump (jacobiWeight a b x : ℂ)) :
    ∃ Q : RHMatrix,
      Tendsto (jacobiRealQuotient ha hb ht n P) (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 Q) ∧
      Tendsto (jacobiRealQuotient ha hb ht n P) (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) (𝓝 Q) := by
  have hDU : ∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ), (P z).det=1 := by
    filter_upwards [hD.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hi
    exact hz (show 0<z.im from hi).ne'
  have hDL : ∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ), (P z).det=1 := by
    filter_upwards [hD.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hi
    exact hz (show z.im<0 from hi).ne
  have hdet {l : Filter ℂ} [l.NeBot] {A : RHMatrix} (h : Tendsto P l (𝓝 A))
      (hd : ∀ᶠ z in l, (P z).det=1) : A.det=1 :=
    tendsto_nhds_unique ((continuous_id.matrix_det.continuousAt.tendsto).comp h)
      (tendsto_const_nhds.congr' (hd.mono fun _ hh => hh.symm))
  have := nhdsWithin_upper_real_neBot x
  have := nhdsWithin_lower_real_neBot x
  have hU : ∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ), z∈{z : ℂ | 0<z.im} := self_mem_nhdsWithin
  have hL : ∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ),
      z∉{z : ℂ | 0<z.im} ∧ z∈{z : ℂ | z.im<0} := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨not_lt_of_ge (show z.im<0 from hz).le,hz⟩
  obtain ⟨Splus,Sminus,hSp,hSm,hSJ⟩ := jacobiLensS_trace_jump ha hb ht n hx _ _ hU hL
  have hw := Complex.ofReal_ne_zero.mpr (jacobiWeight_pos (a:=a) (b:=b) hx).ne'
  have hCancel : Splus*p⁻¹=Sminus*m⁻¹ := by
    rw [hSJ,hJ]
    exact jacobiFiniteError_common_jump (isUnit_iff_ne_zero.mpr (by rw [jacobiOuterJump_det_one hw]; exact one_ne_zero))
  refine ⟨Sminus*m⁻¹,?_,?_⟩
  · rw [←hCancel]
    exact hSp.mul (tendsto_matrix_inv_of_det_one hp hDU (hdet hp hDU))
  · exact hSm.mul (tendsto_matrix_inv_of_det_one hm hDL (hdet hm hDL))

/-- A local ratio germ through the real interval. The premises concern only
actual local matrix derivatives, determinant and weighted traces. -/
theorem exists_jacobiRealQuotient_germ {a b t x : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (hx : x∈Ioo (0:ℝ) 1)
    {P : ℂ → RHMatrix}
    (hA : ∀ᶠ z in 𝓝 (x:ℂ), z.im≠0 → AnalyticAt ℂ P z ∧ (P z).det=1)
    (hTr : ∀ᶠ w : ℝ in 𝓝 x, ∃ p m : RHMatrix,
      Tendsto P (𝓝[{z : ℂ | 0<z.im}] (w:ℂ)) (𝓝 p) ∧
      Tendsto P (𝓝[{z : ℂ | z.im<0}] (w:ℂ)) (𝓝 m) ∧
      p=m*jacobiOuterJump (jacobiWeight a b w : ℂ)) :
    ∃ ε>(0:ℝ), ∃ G : ℂ → RHMatrix,
      AnalyticOnNhd ℂ G (Metric.ball (x:ℂ) ε) ∧
      (∀ z∈Metric.ball (x:ℂ) ε, z.im≠0 → G z=jacobiRealQuotient ha hb ht n P z) ∧
      ∀ z∈Metric.ball (x:ℂ) ε, z.im=0 →
        Tendsto (jacobiRealQuotient ha hb ht n P) (𝓝[{w : ℂ | 0<w.im}] z) (𝓝 (G z)) ∧
        Tendsto (jacobiRealQuotient ha hb ht n P) (𝓝[{w : ℂ | w.im<0}] z) (𝓝 (G z)) := by
  have hT : ∀ᶠ z in 𝓝 (x:ℂ), z.re∈Ioo (0:ℝ) 1 ∧
      ∃ p m : RHMatrix,
        Tendsto P (𝓝[{w : ℂ | 0<w.im}] (z.re:ℂ)) (𝓝 p) ∧
        Tendsto P (𝓝[{w : ℂ | w.im<0}] (z.re:ℂ)) (𝓝 m) ∧
        p=m*jacobiOuterJump (jacobiWeight a b z.re : ℂ) := by
    have hI : ∀ᶠ w : ℝ in 𝓝 x, w∈Ioo (0:ℝ) 1 := Ioo_mem_nhds hx.1 hx.2
    exact (continuous_re.tendsto (x:ℂ)).eventually (hI.and hTr)
  obtain ⟨ε,hε,hB⟩ := Metric.eventually_nhds_iff.mp (hA.and hT)
  apply Exists.intro ε
  refine ⟨hε,?_⟩
  apply exists_analyticOnNhd_of_matching_horizontal_traces Metric.isOpen_ball 0
  · intro z hz hi
    have hd := (hB hz).1 hi
    exact analyticAt_jacobiRealQuotient ha hb ht n hi hd.1 hd.2
  · intro z hz he
    have heq : (z.re:ℂ)=z := Complex.ext rfl (by simpa using he.symm)
    obtain ⟨p,m,hp,hm,hJ⟩ := (hB hz).2.2
    have hD : ∀ᶠ w in 𝓝 z, w.im≠0 → (P w).det=1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw hi
      exact ((hB hw).1 hi).2
    simpa only [heq] using jacobiRealQuotient_common_trace ha hb ht n (hB hz).2.1 hp hm (by simpa only [heq] using hD) hJ

/-- The outer ratio has a genuine analytic germ at every interior real
point, from the literal finite FIK and outer jumps. -/
theorem exists_jacobiRealOuterQuotient_germ {a b t x : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (hx : x∈Ioo (0:ℝ) 1) :
    ∃ ε>(0:ℝ), ∃ G : ℂ → RHMatrix,
      AnalyticOnNhd ℂ G (Metric.ball (x:ℂ) ε) ∧
      (∀ z∈Metric.ball (x:ℂ) ε, z.im≠0 →
        G z=jacobiRealQuotient ha hb ht n (jacobiOuterParametrix a b) z) ∧
      ∀ z∈Metric.ball (x:ℂ) ε, z.im=0 →
        Tendsto (jacobiRealQuotient ha hb ht n (jacobiOuterParametrix a b))
          (𝓝[{w : ℂ | 0<w.im}] z) (𝓝 (G z)) ∧
        Tendsto (jacobiRealQuotient ha hb ht n (jacobiOuterParametrix a b))
          (𝓝[{w : ℂ | w.im<0}] z) (𝓝 (G z)) := by
  apply exists_jacobiRealQuotient_germ ha hb ht n hx
  · exact Eventually.of_forall fun z hi => ⟨analyticAt_jacobiOuterParametrix a b (Or.inl hi),
      det_jacobiOuterParametrix a b (Or.inl hi)⟩
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with w hw
    obtain ⟨p,m,hp,hm,hJ⟩ := jacobiOuterParametrix_trace_jump a b hw
    exact ⟨p,m,hp,hm,by simpa only [jacobiWeight] using! hJ⟩

open private jacobiLeftParametrix_interval_jump_of_trace
  from PainleveOrthogonalSymplectic.JacobiLeftLensSectorGeometry

/-- The actual left local ratio has analytic germs through every point
of a fixed positive interval, uniformly in rank, FIK time and model time. -/
theorem exists_uniform_jacobiRealLeftQuotient_germ {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ x∈Ioo (0:ℝ) δ, ∀ n : ℕ, ∀ {t s : ℝ} (ht : 0≤t)
      {Ψ : ℂ → RHMatrix} {C : RHMatrix}, ModelRH a s Ψ C →
      ∃ ε>(0:ℝ), ∃ G : ℂ → RHMatrix,
        AnalyticOnNhd ℂ G (Metric.ball (x:ℂ) ε) ∧
        (∀ z∈Metric.ball (x:ℂ) ε, z.im≠0 →
          G z=jacobiRealQuotient ha hb ht n (jacobiLocalParametrix (n+1) a b Ψ) z) ∧
        ∀ z∈Metric.ball (x:ℂ) ε, z.im=0 →
          Tendsto (jacobiRealQuotient ha hb ht n (jacobiLocalParametrix (n+1) a b Ψ))
            (𝓝[{w : ℂ | 0<w.im}] z) (𝓝 (G z)) ∧
          Tendsto (jacobiRealQuotient ha hb ht n (jacobiLocalParametrix (n+1) a b Ψ))
            (𝓝[{w : ℂ | w.im<0}] z) (𝓝 (G z)) := by
  obtain ⟨δE,hδE,hHalf,hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δT,hδT,hT⟩ := exists_uniform_jacobiLocalCoordinate_full_cut_traces
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhase.eventually_analyticAt
  let δ := min δE (min δT δC)
  refine ⟨δ,lt_min hδE (lt_min hδT hδC),(min_le_left _ _).trans hHalf,?_⟩
  intro x hx n t s ht Ψ C hModel
  have hN : 0<n+1 := Nat.succ_pos n
  have hxE : (x:ℂ)∈Metric.ball (0:ℂ) δE := by
    simpa [Metric.mem_ball,dist_zero_right,abs_of_pos hx.1] using hx.2.trans_le (min_le_left _ _)
  have hxC : (x:ℂ)∈Metric.ball (0:ℂ) δC := by
    simpa [Metric.mem_ball,dist_zero_right,abs_of_pos hx.1] using
      hx.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hxT : x∈Ioo (0:ℝ) δT := ⟨hx.1,hx.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hCT := hT x hxT hN
  have hDom : ∀ᶠ z in 𝓝 (x:ℂ), z.im≠0 → jacobiLocalCoordinate (n+1) z∈rhDomain := by
    have hu := eventually_nhdsWithin_iff.mp (hCT.1.eventually self_mem_nhdsWithin |>.mono fun _ hz => hz.1)
    have hl := eventually_nhdsWithin_iff.mp (hCT.2.eventually self_mem_nhdsWithin |>.mono fun _ hz => hz.1)
    filter_upwards [hu,hl] with z hzu hzl hi
    rcases lt_or_gt_of_ne hi with hn|hp
    · exact hzl hn
    · exact hzu hp
  have hA : ∀ᶠ z in 𝓝 (x:ℂ), z.im≠0 →
      AnalyticAt ℂ (jacobiLocalParametrix (n+1) a b Ψ) z ∧
        (jacobiLocalParametrix (n+1) a b Ψ z).det=1 := by
    filter_upwards [hDom,Metric.isOpen_ball.mem_nhds hxE,Metric.isOpen_ball.mem_nhds hxC]
      with z hz hze hzc hi
    have hξ := hz hi
    have hCoord : AnalyticAt ℂ (jacobiLocalCoordinate (n+1)) z := analyticAt_const.mul (hC hzc)
    have hSlit : -z∈slitPlane ∧ 1-z∈slitPlane :=
      ⟨Or.inr (by simpa using neg_ne_zero.mpr hi),Or.inr (by simpa using neg_ne_zero.mpr hi)⟩
    refine ⟨(((hE (n+1) hN).1 z hze).mul ((hModel.analytic _ hξ).comp hCoord)).mul
      (analyticAt_jacobiLocalPhysicalGauge_left (n+1) a b hSlit.1 hSlit.2),?_⟩
    simp only [jacobiLocalParametrix,Matrix.det_mul,(hE (n+1) hN).2.1 z hze,
      hModel.det_eq_one hξ,det_jacobiLocalPhysicalGauge (n+1) a b
        (jacobiOuterDomain_ne_zero (Or.inl hi)) (jacobiOuterDomain_ne_one (Or.inl hi)),one_mul]
  apply exists_jacobiRealQuotient_germ ha hb ht n
    (show x∈Ioo (0:ℝ) 1 from ⟨hx.1,(hx.2.trans_le ((min_le_left _ _).trans hHalf)).trans (by norm_num)⟩) hA
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with w hw
  have hwE : (w:ℂ)∈Metric.ball (0:ℂ) δE := by
    simpa [Metric.mem_ball,dist_zero_right,abs_of_pos hw.1] using hw.2.trans_le (min_le_left _ _)
  have hw01 : w∈Ioo (0:ℝ) 1 := ⟨hw.1,(hw.2.trans_le ((min_le_left _ _).trans hHalf)).trans (by norm_num)⟩
  exact jacobiLeftParametrix_interval_jump_of_trace hN hModel hw01
    ((hE (n+1) hN).1 _ hwE).continuousAt
    (hT w ⟨hw.1,hw.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ hN)

/-- The corresponding actual right local ratio germ, for all b>−1.
The reflected coordinate traces discharge the off-ray holomorphy input. -/
theorem exists_uniform_jacobiRealRightQuotient_germ {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ x∈Ioo (1-δ) 1, ∀ n : ℕ, ∀ {t : ℝ} (ht : 0≤t),
      ∃ ε>(0:ℝ), ∃ G : ℂ → RHMatrix,
        AnalyticOnNhd ℂ G (Metric.ball (x:ℂ) ε) ∧
        (∀ z∈Metric.ball (x:ℂ) ε, z.im≠0 →
          G z=jacobiRealQuotient ha hb ht n (jacobiRightLocalParametrix a b (n+1)) z) ∧
        ∀ z∈Metric.ball (x:ℂ) ε, z.im=0 →
          Tendsto (jacobiRealQuotient ha hb ht n (jacobiRightLocalParametrix a b (n+1)))
            (𝓝[{w : ℂ | 0<w.im}] z) (𝓝 (G z)) ∧
          Tendsto (jacobiRealQuotient ha hb ht n (jacobiRightLocalParametrix a b (n+1)))
            (𝓝[{w : ℂ | w.im<0}] z) (𝓝 (G z)) := by
  obtain ⟨δT,hδT,hT⟩ := exists_uniform_jacobiLocalCoordinate_full_cut_traces
  obtain ⟨δA,hδA,hA⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_analyticAt_jacobiRightLocal a hb).and (eventually_det_jacobiRightLocal a hb))
  obtain ⟨v,hv,hJ⟩ := (nhdsLT_basis (1:ℝ)).mem_iff.mp (eventually_jacobiRightLocal_interval_jump a hb)
  let δ := min (1/2) (min δT (min δA (1-v)))
  refine ⟨δ,lt_min (by norm_num) (lt_min hδT (lt_min hδA (sub_pos.mpr hv))),min_le_left _ _,?_⟩
  intro x hx n t ht
  have hN : 0<n+1 := Nat.succ_pos n
  have hx0 : 0<x := by have := hx.1; have : δ≤1/2 := min_le_left _ _; linarith
  have hxA : (x:ℂ)∈Metric.ball (1:ℂ) δA := by
    rw [Metric.mem_ball,dist_eq_norm,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonpos (sub_nonpos.mpr hx.2.le)]
    have hδ := (min_le_right (1/2) (min δT (min δA (1-v)))).trans
      ((min_le_right δT (min δA (1-v))).trans (min_le_left δA (1-v)))
    linarith [hx.1]
  have hCT := hT (1-x) ⟨sub_pos.mpr hx.2,by
    have := (min_le_right (1/2) (min δT (min δA (1-v)))).trans (min_le_left δT (min δA (1-v)))
    linarith [hx.1]⟩ hN
  have hRef (up : Bool) : Tendsto (fun z : ℂ => 1-z)
      (𝓝[{z : ℂ | if up then 0<z.im else z.im<0}] (x:ℂ))
      (𝓝[{z : ℂ | if up then z.im<0 else 0<z.im}] ((1-x:ℝ):ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun z : ℂ => 1-z) := by fun_prop
      simpa only [Complex.ofReal_sub,Complex.ofReal_one] using
        (hc.tendsto (x:ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      cases up <;> simpa using hz
  have hDom : ∀ᶠ z in 𝓝 (x:ℂ), z.im≠0 → jacobiRightCoordinate (n+1) z∈rhDomain := by
    have hUp : ∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ), jacobiRightCoordinate (n+1) z∈rhDomain := by
      have hh := (hCT.2.comp (hRef true)).eventually self_mem_nhdsWithin
      simpa [Function.comp_def,←jacobiRightCoordinate_reflect] using hh.mono (fun _ hz => hz.1)
    have hLo : ∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ), jacobiRightCoordinate (n+1) z∈rhDomain := by
      have hh := (hCT.1.comp (hRef false)).eventually self_mem_nhdsWithin
      simpa [Function.comp_def,←jacobiRightCoordinate_reflect] using hh.mono (fun _ hz => hz.1)
    filter_upwards [eventually_nhdsWithin_iff.mp hUp,eventually_nhdsWithin_iff.mp hLo] with z hu hl hi
    rcases lt_or_gt_of_ne hi with hn|hp
    · exact hl hn
    · exact hu hp
  apply exists_jacobiRealQuotient_germ ha hb ht n ⟨hx0,hx.2⟩
  · filter_upwards [hDom,Metric.isOpen_ball.mem_nhds hxA] with z hz hzA hi
    have hd := hA hzA
    exact ⟨hd.1 (n+1) hN (Or.inl hi) (hz hi),hd.2 (n+1) hN (Or.inl hi) (hz hi).1⟩
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with w hw
    have hδ := (min_le_right (1/2) (min δT (min δA (1-v)))).trans
      ((min_le_right δT (min δA (1-v))).trans (min_le_right δA (1-v)))
    exact hJ (show w∈Ioo v 1 from ⟨by linarith [hw.1],hw.2⟩) (n+1) hN

/-- A concrete analytic matrix germ agreeing with the actual density
on both open physical halfplanes. Its values on the real cut are immaterial. -/
def JacobiRealAnalyticGerm (f : ℂ → RHMatrix) (x : ℝ) : Prop :=
  ∃ ε>(0:ℝ), ∃ G : ℂ → RHMatrix, AnalyticOnNhd ℂ G (Metric.ball (x:ℂ) ε) ∧
    ∀ z∈Metric.ball (x:ℂ) ε, z.im≠0 → G z=f z

theorem JacobiRealAnalyticGerm.sub {f g : ℂ → RHMatrix} {x : ℝ}
    (hf : JacobiRealAnalyticGerm f x) (hg : JacobiRealAnalyticGerm g x) :
    JacobiRealAnalyticGerm (fun z => f z-g z) x := by
  obtain ⟨ε,hε,F,hFa,hFe⟩ := hf
  obtain ⟨η,hη,G,hGa,hGe⟩ := hg
  refine ⟨min ε η,lt_min hε hη,fun z => F z-G z,?_,?_⟩
  · intro z hz
    exact (hFa z (Metric.ball_subset_ball (min_le_left _ _) hz)).sub
      (hGa z (Metric.ball_subset_ball (min_le_right _ _) hz))
  · intro z hz hi
    change F z-G z=f z-g z
    rw [hFe z (Metric.ball_subset_ball (min_le_left _ _) hz) hi,
      hGe z (Metric.ball_subset_ball (min_le_right _ _) hz) hi]

theorem JacobiRealAnalyticGerm.congr {f g : ℂ → RHMatrix} {x : ℝ}
    (hf : JacobiRealAnalyticGerm f x)
    (hEq : ∀ᶠ z in 𝓝 (x:ℂ), z.im≠0 → f z=g z) : JacobiRealAnalyticGerm g x := by
  obtain ⟨ε,hε,F,hFa,hFe⟩ := hf
  obtain ⟨η,hη,hE⟩ := Metric.eventually_nhds_iff.mp hEq
  refine ⟨min ε η,lt_min hε hη,F,hFa.mono (Metric.ball_subset_ball (min_le_left _ _)),?_⟩
  intro z hz hi
  exact (hFe z (Metric.ball_subset_ball (min_le_left _ _) hz) hi).trans
    (hE (Metric.ball_subset_ball (min_le_right _ _) hz) hi)

theorem JacobiRealAnalyticGerm.local_bound {f : ℂ → RHMatrix} {x : ℝ}
    (hf : JacobiRealAnalyticGerm f x) :
    ∃ ε>(0:ℝ), ∃ C : ℝ, ∀ z : ℂ, dist z (x:ℂ)<ε → z.im≠0 → ‖f z‖≤C := by
  obtain ⟨η,hη,F,hFa,hFe⟩ := hf
  have hC := (hFa _ (Metric.mem_ball_self hη)).continuousAt
  have hB : ∀ᶠ z in 𝓝 (x:ℂ), ‖F z‖<‖F (x:ℂ)‖+1 :=
    hC.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε,hε,hE⟩ := Metric.eventually_nhds_iff.mp hB
  refine ⟨min ε η,lt_min hε hη,‖F (x:ℂ)‖+1,?_⟩
  intro z hz hi
  rw [←hFe z (Metric.ball_subset_ball (min_le_right _ _) hz) hi]
  exact (hE (Metric.ball_subset_ball (min_le_left _ _) hz)).le

/-- Exact algebra connecting the fixed physical halfplane branches to the
actual matching-circle density. -/
theorem jacobiMatchingCircleDensity_eq_realQuotients {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix) (q : Fin 2)
    {z : ℂ} (hi : z.im≠0)
    (hU : jacobiMatchingCircleUpperFlag (n+1) q z=decide (0<z.im))
    (hL : jacobiMatchingCircleLowerFlag (n+1) q z=decide (z.im<0))
    (hD : (jacobiMatchingCircleLocal a b (n+1) Ψ q z).det=1) :
    jacobiMatchingCircleDensity ha hb ht n Ψ q z =
      jacobiRealQuotient ha hb ht n (jacobiOuterParametrix a b) z -
        jacobiRealQuotient ha hb ht n (jacobiMatchingCircleLocal a b (n+1) Ψ q) z := by
  unfold jacobiMatchingCircleDensity
  rw [jacobiPhysicalCircleDensity_eq_trace_difference ha hb ht n _ _ _ hD,hU,hL]
  rcases lt_or_gt_of_ne hi with hn|hp
  · simp [jacobiPhysicalCirclePlus,jacobiPhysicalCircleMinus,jacobiRealQuotient,
      jacobiRealOpened,jacobiLensS,jacobiPhysicalCircleBranch,hn,not_lt_of_ge hn.le]
  · simp [jacobiPhysicalCirclePlus,jacobiPhysicalCircleMinus,jacobiRealQuotient,
      jacobiRealOpened,jacobiLensS,jacobiPhysicalCircleBranch,hp]

/-- The two actual canceled ratios give the actual density germ. The only
additional input is explicit local geometric flag identification. -/
theorem jacobiMatchingCircleDensity_real_germ_of_quotient_germ {a b t x : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix) (q : Fin 2)
    (hx : x∈Ioo (0:ℝ) 1)
    (hLocal : JacobiRealAnalyticGerm
      (jacobiRealQuotient ha hb ht n (jacobiMatchingCircleLocal a b (n+1) Ψ q)) x)
    (hData : ∀ᶠ z in 𝓝 (x:ℂ), z.im≠0 →
      jacobiMatchingCircleUpperFlag (n+1) q z=decide (0<z.im) ∧
      jacobiMatchingCircleLowerFlag (n+1) q z=decide (z.im<0) ∧
      (jacobiMatchingCircleLocal a b (n+1) Ψ q z).det=1) :
    JacobiRealAnalyticGerm (jacobiMatchingCircleDensity ha hb ht n Ψ q) x := by
  obtain ⟨ε,hε,G,hGa,hGe,_⟩ := exists_jacobiRealOuterQuotient_germ ha hb ht n hx
  have hOuter : JacobiRealAnalyticGerm (jacobiRealQuotient ha hb ht n (jacobiOuterParametrix a b)) x :=
    ⟨ε,hε,G,hGa,hGe⟩
  apply (hOuter.sub hLocal).congr
  filter_upwards [hData] with z hz hi
  obtain ⟨hU,hL,hD⟩ := hz hi
  exact (jacobiMatchingCircleDensity_eq_realQuotients ha hb ht n Ψ q hi hU hL hD).symm

open private jacobiLeftLens_interval_sides_of_trace
  from PainleveOrthogonalSymplectic.JacobiLeftLensSectorGeometry

/-- Exact model-sector flags and determinant on both full physical
halfplanes near each point of one fixed positive left interval. -/
theorem exists_uniform_jacobiMatchingLeft_real_data {a b : ℝ} (_ha : -1<a) (_hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ x∈Ioo (0:ℝ) δ, ∀ n : ℕ,
      ∀ {s : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}, ModelRH a s Ψ C →
      ∀ᶠ z in 𝓝 (x:ℂ), z.im≠0 →
        jacobiMatchingCircleUpperFlag (n+1) 0 z=decide (0<z.im) ∧
        jacobiMatchingCircleLowerFlag (n+1) 0 z=decide (z.im<0) ∧
        (jacobiMatchingCircleLocal a b (n+1) Ψ 0 z).det=1 := by
  classical
  obtain ⟨δE,hδE,hHalf,hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δT,hδT,hT⟩ := exists_uniform_jacobiLocalCoordinate_full_cut_traces
  let δ := min δE δT
  refine ⟨δ,lt_min hδE hδT,(min_le_left _ _).trans hHalf,?_⟩
  intro x hx n s Ψ C hModel
  have hN : 0<n+1 := Nat.succ_pos n
  have hSides := jacobiLeftLens_interval_sides_of_trace hN hx.1 hx.2
    (hT x ⟨hx.1,hx.2.trans_le (min_le_right _ _)⟩ hN)
  have hDet (z : ℂ) (hz : z∈Metric.ball (0:ℂ) δ) (hi : z.im≠0)
      (hξ : jacobiLocalCoordinate (n+1) z∈rhDomain) : (jacobiLocalParametrix (n+1) a b Ψ z).det=1 := by
    simp only [jacobiLocalParametrix,Matrix.det_mul,
      (hE (n+1) hN).2.1 z (Metric.ball_subset_ball (min_le_left _ _) hz),hModel.det_eq_one hξ,
      det_jacobiLocalPhysicalGauge (n+1) a b (jacobiOuterDomain_ne_zero (Or.inl hi))
        (jacobiOuterDomain_ne_one (Or.inl hi)),one_mul]
  have hU : ∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ),
      jacobiMatchingCircleUpperFlag (n+1) 0 z=decide (0<z.im) ∧
      jacobiMatchingCircleLowerFlag (n+1) 0 z=decide (z.im<0) ∧
      (jacobiMatchingCircleLocal a b (n+1) Ψ 0 z).det=1 := by
    filter_upwards [hSides.1,self_mem_nhdsWithin] with z hz hi
    have hp : 0<z.im := hi
    have hNot : z∉jacobiLeftLensLowerSector (n+1) := by
      intro hl
      have hu := hz.2.2
      have hl := hl.2
      change (jacobiLocalCoordinate (n+1) z).arg < -2*Real.pi/3 at hu
      change 2*Real.pi/3 < (jacobiLocalCoordinate (n+1) z).arg at hl
      linarith [Real.pi_pos]
    refine ⟨by simp [jacobiMatchingCircleUpperFlag,hz.2,hp],
      by simp [jacobiMatchingCircleLowerFlag,hNot,not_lt_of_ge hp.le],?_⟩
    simpa only [jacobiMatchingCircleLocal,ite_true] using hDet z hz.1 hp.ne' hz.2.1
  have hL : ∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ),
      jacobiMatchingCircleUpperFlag (n+1) 0 z=decide (0<z.im) ∧
      jacobiMatchingCircleLowerFlag (n+1) 0 z=decide (z.im<0) ∧
      (jacobiMatchingCircleLocal a b (n+1) Ψ 0 z).det=1 := by
    filter_upwards [hSides.2,self_mem_nhdsWithin] with z hz hi
    have hn : z.im<0 := hi
    have hNot : z∉jacobiLeftLensUpperSector (n+1) := by
      intro hu
      have hl := hz.2.2.2
      have hu := hu.2
      change (jacobiLocalCoordinate (n+1) z).arg < -2*Real.pi/3 at hu
      change 2*Real.pi/3 < (jacobiLocalCoordinate (n+1) z).arg at hl
      linarith [Real.pi_pos]
    refine ⟨by simp [jacobiMatchingCircleUpperFlag,hNot,not_lt_of_ge hn.le],
      by simp [jacobiMatchingCircleLowerFlag,hz.2.2,hn],?_⟩
    simpa only [jacobiMatchingCircleLocal,ite_true] using hDet z hz.2.1 hn.ne hz.2.2.1
  filter_upwards [eventually_nhdsWithin_iff.mp hU,eventually_nhdsWithin_iff.mp hL] with z hu hl hi
  rcases lt_or_gt_of_ne hi with hn|hp
  · exact hl hn
  · exact hu hp

/-- Actual analytic density germs at the left matching circle's cut
intersection x=r, on one radius interval chosen before all ranks/times. -/
theorem exists_uniform_jacobiMatchingLeft_cut_density_germ {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r∈Ioo (0:ℝ) δ, ∀ n : ℕ, ∀ {t s : ℝ} (ht : 0≤t)
      {Ψ : ℂ → RHMatrix} {C : RHMatrix}, ModelRH a s Ψ C →
      JacobiRealAnalyticGerm (jacobiMatchingCircleDensity ha hb ht n Ψ 0) r := by
  obtain ⟨δQ,hδQ,hHQ,hQ⟩ := exists_uniform_jacobiRealLeftQuotient_germ ha hb
  obtain ⟨δD,hδD,hHD,hD⟩ := exists_uniform_jacobiMatchingLeft_real_data ha hb
  refine ⟨min δQ δD,lt_min hδQ hδD,(min_le_left _ _).trans hHQ,?_⟩
  intro r hr n t s ht Ψ C hModel
  have hrQ : r∈Ioo (0:ℝ) δQ := ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
  obtain ⟨ε,hε,G,hGa,hGe,_⟩ := hQ r hrQ n ht hModel
  apply jacobiMatchingCircleDensity_real_germ_of_quotient_germ ha hb ht n Ψ 0
    ⟨hr.1,(hrQ.2.trans_le hHQ).trans (by norm_num)⟩
  · simpa only [jacobiMatchingCircleLocal,ite_true] using
      (show JacobiRealAnalyticGerm (jacobiRealQuotient ha hb ht n (jacobiLocalParametrix (n+1) a b Ψ)) r from
        ⟨ε,hε,G,hGa,hGe⟩)
  · exact hD r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ n hModel

/-- The corresponding exact right model-sector flags and determinant. -/
theorem exists_uniform_jacobiMatchingRight_real_data {a b : ℝ} (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ x∈Ioo (1-δ) 1, ∀ n : ℕ, ∀ Ψ : ℂ → RHMatrix,
      ∀ᶠ z in 𝓝 (x:ℂ), z.im≠0 →
        jacobiMatchingCircleUpperFlag (n+1) 1 z=decide (0<z.im) ∧
        jacobiMatchingCircleLowerFlag (n+1) 1 z=decide (z.im<0) ∧
        (jacobiMatchingCircleLocal a b (n+1) Ψ 1 z).det=1 := by
  classical
  obtain ⟨δD,hδD,hD⟩ := Metric.eventually_nhds_iff.mp (eventually_det_jacobiRightLocal a hb)
  obtain ⟨v,hv,hS⟩ := (nhdsLT_basis (1:ℝ)).mem_iff.mp eventually_jacobiRightModelSectors_interval_support
  let δ := min (1/2) (min δD (1-v))
  refine ⟨δ,lt_min (by norm_num) (lt_min hδD (sub_pos.mpr hv)),min_le_left _ _,?_⟩
  intro x hx n Ψ
  have hN : 0<n+1 := Nat.succ_pos n
  have hxv : x∈Ioo v 1 := ⟨by
    have := (min_le_right (1/2) (min δD (1-v))).trans (min_le_right δD (1-v))
    linarith [hx.1],hx.2⟩
  have hxD : (x:ℂ)∈Metric.ball (1:ℂ) δD := by
    rw [Metric.mem_ball,dist_eq_norm,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonpos (sub_nonpos.mpr hx.2.le)]
    have := (min_le_right (1/2) (min δD (1-v))).trans (min_le_left δD (1-v))
    linarith [hx.1]
  have hSides := hS hxv (n+1) hN
  have hBall : ∀ᶠ z in 𝓝 (x:ℂ), z∈Metric.ball (1:ℂ) δD := Metric.isOpen_ball.mem_nhds hxD
  have hU : ∀ᶠ z in 𝓝[{z : ℂ | 0<z.im}] (x:ℂ),
      jacobiMatchingCircleUpperFlag (n+1) 1 z=decide (0<z.im) ∧
      jacobiMatchingCircleLowerFlag (n+1) 1 z=decide (z.im<0) ∧
      (jacobiMatchingCircleLocal a b (n+1) Ψ 1 z).det=1 := by
    filter_upwards [hSides.1,hBall.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzB hi
    have hp : 0<z.im := hi
    have hNot : z∉jacobiRightLowerModelSector (n+1) := fun h => (not_lt_of_ge hp.le) h.1
    have hξ : jacobiRightCoordinate (n+1) z≠0 := by
      intro he
      have hh : 2*Real.pi/3<0 := by simpa only [he,Complex.arg_zero] using hz.2
      linarith [Real.pi_pos]
    exact ⟨by simp [jacobiMatchingCircleUpperFlag,hz,hp],
      by simp [jacobiMatchingCircleLowerFlag,hNot,not_lt_of_ge hp.le],
      by simpa [jacobiMatchingCircleLocal] using hD hzB (n+1) hN (Or.inl hp.ne') hξ⟩
  have hL : ∀ᶠ z in 𝓝[{z : ℂ | z.im<0}] (x:ℂ),
      jacobiMatchingCircleUpperFlag (n+1) 1 z=decide (0<z.im) ∧
      jacobiMatchingCircleLowerFlag (n+1) 1 z=decide (z.im<0) ∧
      (jacobiMatchingCircleLocal a b (n+1) Ψ 1 z).det=1 := by
    filter_upwards [hSides.2,hBall.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzB hi
    have hn : z.im<0 := hi
    have hξ : jacobiRightCoordinate (n+1) z≠0 := by
      intro he
      have hh : (0:ℝ)< -2*Real.pi/3 := by simpa only [he,Complex.arg_zero] using hz.2.2
      linarith [Real.pi_pos]
    exact ⟨by simp [jacobiMatchingCircleUpperFlag,hz.1,not_lt_of_ge hn.le],
      by simp [jacobiMatchingCircleLowerFlag,hz.2,hn],
      by simpa [jacobiMatchingCircleLocal] using hD hzB (n+1) hN (Or.inl hn.ne) hξ⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hU,eventually_nhdsWithin_iff.mp hL] with z hu hl hi
  rcases lt_or_gt_of_ne hi with hn|hp
  · exact hl hn
  · exact hu hp

/-- Actual density germs at the right matching circle's cut intersection
x=1−r. The Bessel order has the full b>−1 range. -/
theorem exists_uniform_jacobiMatchingRight_cut_density_germ {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r∈Ioo (0:ℝ) δ, ∀ n : ℕ, ∀ {t : ℝ} (ht : 0≤t)
      (Ψ : ℂ → RHMatrix),
      JacobiRealAnalyticGerm (jacobiMatchingCircleDensity ha hb ht n Ψ 1) (1-r) := by
  obtain ⟨δQ,hδQ,hHQ,hQ⟩ := exists_uniform_jacobiRealRightQuotient_germ ha hb
  obtain ⟨δD,hδD,hHD,hD⟩ := exists_uniform_jacobiMatchingRight_real_data (a:=a) hb
  refine ⟨min δQ δD,lt_min hδQ hδD,(min_le_left _ _).trans hHQ,?_⟩
  intro r hr n t ht Ψ
  have hrQ : 1-r∈Ioo (1-δQ) 1 := ⟨by linarith [hr.2.trans_le (min_le_left _ _)],by linarith [hr.1]⟩
  obtain ⟨ε,hε,G,hGa,hGe,_⟩ := hQ (1-r) hrQ n ht
  have hr01 : 1-r∈Ioo (0:ℝ) 1 := ⟨by linarith [hr.2.trans_le ((min_le_left _ _).trans hHQ)],hrQ.2⟩
  apply jacobiMatchingCircleDensity_real_germ_of_quotient_germ ha hb ht n Ψ 1 hr01
  · simpa only [jacobiMatchingCircleLocal,show (1:Fin 2)≠0 by decide,ite_false] using
      (show JacobiRealAnalyticGerm (jacobiRealQuotient ha hb ht n (jacobiRightLocalParametrix a b (n+1))) (1-r) from
        ⟨ε,hε,G,hGa,hGe⟩)
  · exact hD (1-r) ⟨by linarith [hr.2.trans_le (min_le_right _ _)],hrQ.2⟩ n Ψ

/-- Both matching-sector flags vanish near a positive-model-coordinate
point. This applies to the two exterior real circle intersections. -/
theorem eventually_jacobiMatchingCircle_flags_inactive {N : ℕ} (q : Fin 2) {z : ℂ}
    (hc : ContinuousAt (if q=0 then jacobiLocalCoordinate N else jacobiRightCoordinate N) z)
    (hs : (if q=0 then jacobiLocalCoordinate N z else jacobiRightCoordinate N z)∈slitPlane)
    (ha : (if q=0 then jacobiLocalCoordinate N z else jacobiRightCoordinate N z).arg=0) :
    ∀ᶠ w in 𝓝 z, jacobiMatchingCircleUpperFlag N q w=false ∧
      jacobiMatchingCircleLowerFlag N q w=false := by
  classical
  have hlo : -2*Real.pi/3<(0:ℝ) := by linarith [Real.pi_pos]
  have hhi : (0:ℝ)<2*Real.pi/3 := by positivity
  have hArg : ∀ᶠ w in 𝓝 z,
      (if q=0 then jacobiLocalCoordinate N w else jacobiRightCoordinate N w).arg∈
        Ioo (-2*Real.pi/3) (2*Real.pi/3) := by
    have argNear (f : ℂ → ℂ) (hf : ContinuousAt f z) (hS : f z∈slitPlane)
        (hZero : (f z).arg=0) :
        ∀ᶠ w in 𝓝 z, (f w).arg∈Ioo (-2*Real.pi/3) (2*Real.pi/3) := by
      have hC : ContinuousAt (fun w => (f w).arg) z := (Complex.continuousAt_arg hS).comp hf
      have hh : (f z).arg∈Ioo (-2*Real.pi/3) (2*Real.pi/3) := by rw [hZero]; exact ⟨hlo,hhi⟩
      exact hC.eventually (Ioo_mem_nhds hh.1 hh.2)
    by_cases hq : q=0
    · simpa only [hq,ite_true] using argNear (jacobiLocalCoordinate N)
        (by simpa only [hq,ite_true] using hc) (by simpa only [hq,ite_true] using hs)
        (by simpa only [hq,ite_true] using ha)
    · simpa only [hq,ite_false] using argNear (jacobiRightCoordinate N)
        (by simpa only [hq,ite_false] using hc) (by simpa only [hq,ite_false] using hs)
        (by simpa only [hq,ite_false] using ha)
  filter_upwards [hArg] with w hw
  fin_cases q
  · have hU : w∉jacobiLeftLensUpperSector N := fun h => (not_lt_of_ge hw.1.le) h.2
    have hL : w∉jacobiLeftLensLowerSector N := fun h => (not_lt_of_ge hw.2.le) h.2
    simp [jacobiMatchingCircleUpperFlag,jacobiMatchingCircleLowerFlag,hU,hL]
  · have hU : w∉jacobiRightUpperModelSector N := fun h => (not_lt_of_ge hw.2.le) h.2
    have hL : w∉jacobiRightLowerModelSector N := fun h => (not_lt_of_ge hw.1.le) h.2
    simp [jacobiMatchingCircleUpperFlag,jacobiMatchingCircleLowerFlag,hU,hL]

theorem analyticAt_jacobiMatchingCircleDensity_of_inactive {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix) (q : Fin 2) {z : ℂ}
    (hFlags : ∀ᶠ w in 𝓝 z, jacobiMatchingCircleUpperFlag (n+1) q w=false ∧
      jacobiMatchingCircleLowerFlag (n+1) q w=false)
    (hA : AnalyticAt ℂ (jacobiPhysicalCircleDensity ha hb ht n false false
      (jacobiMatchingCircleLocal a b (n+1) Ψ q)) z) :
    AnalyticAt ℂ (jacobiMatchingCircleDensity ha hb ht n Ψ q) z := by
  apply hA.congr
  filter_upwards [hFlags] with w hw
  simp only [jacobiMatchingCircleDensity,hw.1,hw.2]

open private jacobi_log_sum_sqrt_pos from PainleveOrthogonalSymplectic.JacobiLocalWeight

/-- The actual coordinate is positive at every sufficiently small negative
real point, uniformly over all positive finite ranks. -/
theorem exists_uniform_jacobiLocalCoordinate_negative_positive :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ N : ℕ, 0<N →
      ∃ s>(0:ℝ), jacobiLocalCoordinate N (-(r:ℂ))=(s:ℂ) := by
  have hAt : Tendsto (fun r : ℝ => -(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa only [Complex.ofReal_zero,neg_zero] using
      ((Complex.continuous_ofReal.tendsto 0).neg).mono_left nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hEq⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp (hAt.eventually jacobiConformalPhase_eq_logPhase)
  refine ⟨δ,hδ,?_⟩
  intro r hr N hN
  have hLog := jacobi_log_sum_sqrt_pos hr.1
  let s := (N:ℝ)^2*(4*(Real.log (Real.sqrt r+Real.sqrt (1+r)))^2)
  refine ⟨s,by dsimp [s]; positivity,?_⟩
  rw [jacobiLocalCoordinate,hEq hr,jacobiLogPhase_negative hr.1]
  simp only [s,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]

/-- Actual density analyticity at the left circle's exterior real point.
In contrast to the cut intersection, this is an ordinary analytic function,
with no alteration of its value at the intersection. -/
theorem exists_uniform_jacobiMatchingLeft_exterior_density_analytic {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r∈Ioo (0:ℝ) δ, ∀ n : ℕ, ∀ {t s : ℝ} (ht : 0≤t)
      {Ψ : ℂ → RHMatrix} {C : RHMatrix}, ModelRH a s Ψ C →
      AnalyticAt ℂ (jacobiMatchingCircleDensity ha hb ht n Ψ 0) (-(r:ℂ)) := by
  obtain ⟨δA,hδA,hHA,hA⟩ := exists_jacobiPhysicalLeftCircleDensity_analytic ha hb
  obtain ⟨δP,hδP,hP⟩ := exists_uniform_jacobiLocalCoordinate_negative_positive
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhase.eventually_analyticAt
  let δ := min δA (min δP δC)
  refine ⟨δ,lt_min hδA (lt_min hδP hδC),(min_le_left _ _).trans hHA,?_⟩
  intro r hr n t s ht Ψ C hModel
  have hN : 0<n+1 := Nat.succ_pos n
  obtain ⟨u,hu,hU⟩ := hP r ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ (n+1) hN
  have hNorm : ‖-(r:ℂ)‖=r := by simp [abs_of_pos hr.1]
  have hCoord : AnalyticAt ℂ (jacobiLocalCoordinate (n+1)) (-(r:ℂ)) :=
    analyticAt_const.mul (hC (by rw [dist_zero_right,hNorm]; exact hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hξ : jacobiLocalCoordinate (n+1) (-(r:ℂ))∈rhDomain := by rw [hU]; exact rhDomain_pos_real hu
  have hFlags := eventually_jacobiMatchingCircle_flags_inactive (N:=n+1) 0
    (by simpa only [ite_true] using hCoord.continuousAt)
    (by simpa only [ite_true,hU] using (show (u:ℂ)∈slitPlane from Or.inl hu))
    (by simp only [ite_true,hU,Complex.arg_ofReal_of_nonneg hu.le])
  apply analyticAt_jacobiMatchingCircleDensity_of_inactive ha hb ht n Ψ 0 hFlags
  simpa only [jacobiMatchingCircleLocal,ite_true] using
    hA r hr.1 (hr.2.trans_le (min_le_left _ _)) ht n Ψ C hModel hNorm
      (show -(r:ℂ)∈jacobiOuterDomain from Or.inr (Or.inl (by simpa using neg_neg_of_pos hr.1)))
      hξ (by simp)

/-- The corresponding ordinary analytic density at the right circle's
exterior real intersection, from the actual static Bessel local matrix. -/
theorem exists_uniform_jacobiMatchingRight_exterior_density_analytic {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r∈Ioo (0:ℝ) δ, ∀ n : ℕ, ∀ {t : ℝ} (ht : 0≤t)
      (Ψ : ℂ → RHMatrix),
      AnalyticAt ℂ (jacobiMatchingCircleDensity ha hb ht n Ψ 1) (1+(r:ℂ)) := by
  obtain ⟨δA,hδA,hHA,hA⟩ := exists_jacobiPhysicalRightCircleDensity_analytic ha hb
  obtain ⟨δP,hδP,hP⟩ := exists_uniform_jacobiLocalCoordinate_negative_positive
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhaseRight.eventually_analyticAt
  let δ := min δA (min δP δC)
  refine ⟨δ,lt_min hδA (lt_min hδP hδC),(min_le_left _ _).trans hHA,?_⟩
  intro r hr n t ht Ψ
  have hN : 0<n+1 := Nat.succ_pos n
  obtain ⟨u,hu,hU⟩ := hP r ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ (n+1) hN
  have hU' : jacobiRightCoordinate (n+1) (1+(r:ℂ))=(u:ℂ) := by
    rw [jacobiRightCoordinate_reflect,show (1:ℂ)-(1+(r:ℂ))= -(r:ℂ) by ring,hU]
  have hNorm : ‖(1+(r:ℂ))-1‖=r := by simp [abs_of_pos hr.1]
  have hCoord : AnalyticAt ℂ (jacobiRightCoordinate (n+1)) (1+(r:ℂ)) :=
    analyticAt_const.mul (hC (by rw [dist_eq_norm,hNorm]; exact hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hξ : jacobiRightCoordinate (n+1) (1+(r:ℂ))∈rhDomain := by rw [hU']; exact rhDomain_pos_real hu
  have hFlags := eventually_jacobiMatchingCircle_flags_inactive (N:=n+1) 1
    (by simpa only [show (1:Fin 2)≠0 by decide,ite_false] using hCoord.continuousAt)
    (by simpa only [show (1:Fin 2)≠0 by decide,ite_false,hU'] using (show (u:ℂ)∈slitPlane from Or.inl hu))
    (by simp only [show (1:Fin 2)≠0 by decide,ite_false,hU',Complex.arg_ofReal_of_nonneg hu.le])
  apply analyticAt_jacobiMatchingCircleDensity_of_inactive ha hb ht n Ψ 1 hFlags
  simpa only [jacobiMatchingCircleLocal,show (1:Fin 2)≠0 by decide,ite_false] using
    hA r hr.1 (hr.2.trans_le (min_le_left _ _)) ht n hNorm
      (show 1+(r:ℂ)∈jacobiOuterDomain from Or.inr (Or.inr (by simpa using hr.1)))
      hξ (by simp)

end PainleveOrthogonalSymplectic
