import PainleveOrthogonalSymplectic.JacobiPhysicalRealAngularGerms
import PainleveOrthogonalSymplectic.JacobiPhysicalErrorSideTraces
import PainleveOrthogonalSymplectic.JacobiPhysicalVertexGrowth
import PainleveOrthogonalSymplectic.JacobiPhysicalRealOpenedBounds
import Mathlib.Tactic

open Complex Filter Set Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
namespace PainleveOrthogonalSymplectic
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Full upper/lower traces bound a function on every off-real approach. -/
theorem isBoundedUnder_norm_nonreal_of_traces {f : ℂ → RHMatrix} {x : ℝ} {p m : RHMatrix}
    (hp : Tendsto f (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 p))
    (hm : Tendsto f (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) (𝓝 m)) :
    IsBoundedUnder (· ≤ ·) (𝓝[{z : ℂ | z.im≠0}] (x:ℂ)) (fun z => ‖f z‖) := by
  have h := isBoundedUnder_norm_nhdsWithin_union hp.norm.isBoundedUnder_le hm.norm.isBoundedUnder_le
  have hU : {z : ℂ | 0<z.im} ∪ {z : ℂ | z.im<0}={z : ℂ | z.im≠0} := by
    ext z; simp only [mem_union,mem_ofPred_eq]; exact or_comm.trans ne_iff_lt_or_gt.symm
  simpa only [hU] using h

namespace JacobiExteriorContour
variable {r : ℝ} (P : JacobiExteriorContour r)
open private circle_other_radius_lt from PainleveOrthogonalSymplectic.JacobiPhysicalErrorSideTraces
open private exists_ball_jacobiRightCoordinate_offPhysicalCut from PainleveOrthogonalSymplectic.JacobiRightErrorContinuation

/-- The selected actual parametrix has determinant one on the complete raw
branch domain, uniformly for all ranks and times. -/
theorem exists_radius_det_finiteParametrix_branch {a b : ℝ} (_ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ P : JacobiExteriorContour r, ∀ n : ℕ,
      ∀ {x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}, ModelRH a x Ψ C →
      ∀ z∈P.branchDomain (n+1), (jacobiFiniteErrorParametrix a b r (n+1) Ψ z).det=1 := by
  obtain ⟨δE,hδE,_,hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δD,hδD,hD⟩ := Metric.eventually_nhds_iff.mp (eventually_det_jacobiRightLocal a hb)
  obtain ⟨δP,hδP,hPhys⟩ := exists_ball_jacobiRightCoordinate_offPhysicalCut
  refine ⟨min δE (min δD δP),lt_min hδE (lt_min hδD hδP),?_⟩
  intro r hr P n x Ψ C hM z hz
  have hN : 0<n+1 := Nat.succ_pos n
  rcases hz with (hz|hz)|hz
  · simp only [jacobiFiniteErrorParametrix,ite_eq_left hz.1]
    have hz0 : z≠0 := fun he => hz.2.1 (by simp [he,jacobiLocalCoordinate])
    have hz1 : z≠1 := by
      intro he
      have hh : ‖z‖<r := by simpa only [mem_ball,dist_zero_right] using hz.1
      rw [he,norm_one] at hh
      linarith [P.upper.radius_lt_half]
    simp only [jacobiLocalParametrix,Matrix.det_mul,
      (hE (n+1) hN).2.1 z (Metric.ball_subset_ball (hr.2.le.trans (min_le_left _ _)) hz.1),
      hM.det_eq_one hz.2,det_jacobiLocalPhysicalGauge (n+1) a b hz0 hz1,one_mul]
  · have hFar := other_radius_lt_of_mem_disk P.upper.radius_lt_half 1 (by simpa only [center_one] using hz.1)
    have hNot : z∉ball (0:ℂ) r := by simpa [center,mem_ball,dist_zero_right] using hFar.not_gt
    simp only [jacobiFiniteErrorParametrix,ite_eq_right hNot,ite_eq_left hz.1]
    have hph := hPhys hN z (Metric.ball_subset_ball
      (hr.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hz.1) hz.2
    have ho : z∈jacobiOuterDomain := hph.elim Or.inl (fun h => Or.inr (Or.inr h))
    exact hD (Metric.ball_subset_ball (hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))) hz.1) (n+1) hN ho hz.2.1
  · have h0 : z∉ball (0:ℂ) r := by simpa only [mem_ball,dist_zero_right] using hz.1.1.1.not_gt
    have h1 : z∉ball (1:ℂ) r := by simpa only [mem_ball,dist_eq_norm] using hz.1.1.2.not_gt
    simp only [jacobiFiniteErrorParametrix,ite_eq_right h0,ite_eq_right h1]
    exact det_jacobiOuterParametrix a b hz.2

/-- Near an active circle only its local matrix and the outer matrix can
be selected. The estimate is on the full raw branch filter. -/
theorem rawError_bound_of_active_matrix_bounds {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix)
    (q : Fin 2) {p : ℂ} (hp : p∈sphere (center q) r)
    (hS : IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain (n+1)] p)
      (fun z => ‖jacobiLensS ha hb ht n (P.upperLens (n+1)) (P.lowerLens (n+1)) z‖))
    (hL : IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain (n+1)] p)
      (fun z => ‖jacobiMatchingCircleLocal a b (n+1) Ψ q z‖))
    (hO : IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain (n+1)] p)
      (fun z => ‖jacobiOuterParametrix a b z‖))
    (hDet : ∀ z∈P.branchDomain (n+1), (jacobiFiniteErrorParametrix a b r (n+1) Ψ z).det=1) :
    IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain (n+1)] p) (fun z => ‖P.rawError ha hb ht n Ψ z‖) := by
  have hOther : ∀ᶠ z in 𝓝 p, r<‖z-center (1-q)‖ :=
    ((continuousAt_id.sub continuousAt_const).norm).eventually (lt_mem_nhds (circle_other_radius_lt P q hp))
  obtain ⟨L,hL⟩ := hL.eventually_le
  obtain ⟨O,hO⟩ := hO.eventually_le
  have hP : IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain (n+1)] p)
      (fun z => ‖jacobiFiniteErrorParametrix a b r (n+1) Ψ z‖) := by
    refine isBoundedUnder_of_eventually_le (a:=max L O) ?_
    filter_upwards [hL,hO,hOther.filter_mono nhdsWithin_le_nhds] with z hzL hzO hzOther
    fin_cases q
    · have hn : z∉ball (1:ℂ) r := by simpa [center,mem_ball,dist_eq_norm] using hzOther.not_gt
      have hL' : ‖jacobiLocalParametrix (n+1) a b Ψ z‖≤L := by simpa [jacobiMatchingCircleLocal] using hzL
      by_cases hz0 : z∈ball (0:ℂ) r
      · simpa only [jacobiFiniteErrorParametrix,ite_eq_left hz0] using hL'.trans (le_max_left L O)
      · simpa only [jacobiFiniteErrorParametrix,ite_eq_right hz0,ite_eq_right hn] using hzO.trans (le_max_right L O)
    · have hn : z∉ball (0:ℂ) r := by simpa [center,mem_ball,dist_zero_right] using hzOther.not_gt
      have hL' : ‖jacobiRightLocalParametrix a b (n+1) z‖≤L := by simpa [jacobiMatchingCircleLocal] using hzL
      by_cases hz1 : z∈ball (1:ℂ) r
      · simpa only [jacobiFiniteErrorParametrix,ite_eq_right hn,ite_eq_left hz1] using hL'.trans (le_max_left L O)
      · simpa only [jacobiFiniteErrorParametrix,ite_eq_right hn,ite_eq_right hz1] using hzO.trans (le_max_right L O)
  have hD : ∀ᶠ z in 𝓝[P.branchDomain (n+1)] p,
      (jacobiFiniteErrorParametrix a b r (n+1) Ψ z).det=1 ∨ jacobiFiniteErrorParametrix a b r (n+1) Ψ z=0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact Or.inl (hDet z hz)
  have hInv := isBoundedUnder_norm_matrix_inv_of_det_one_or_zero hP hD
  simpa only [rawError,jacobiFiniteErrorMatrix] using isBoundedUnder_norm_matrix_mul hS hInv

/-- On sufficiently small disks every raw branch lies off the physical cut. -/
theorem exists_radius_branchDomain_subset_outerDomain :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ P : JacobiExteriorContour r, ∀ N : ℕ, 0<N →
      P.branchDomain N ⊆ jacobiOuterDomain := by
  obtain ⟨δL,hδL,hL⟩ := exists_ball_jacobiLocalCoordinate_offPhysicalCut
  obtain ⟨δR,hδR,hR⟩ := exists_ball_jacobiRightCoordinate_offPhysicalCut
  refine ⟨min δL δR,lt_min hδL hδR,?_⟩
  intro r hr P N hN z hz
  rcases hz with (hz|hz)|hz
  · exact (hL hN z (Metric.ball_subset_ball (hr.2.le.trans (min_le_left _ _)) hz.1) hz.2).2
  · exact (hR hN z (Metric.ball_subset_ball (hr.2.le.trans (min_le_right _ _)) hz.1) hz.2).elim
      Or.inl (fun h => Or.inr (Or.inr h))
  · exact hz.2

/-- Near an interior physical real point the outer-domain filter consists
entirely of nonreal approaches. -/
theorem outerDomain_nhds_le_nonreal {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    𝓝[jacobiOuterDomain] (x:ℂ) ≤ 𝓝[{z : ℂ | z.im≠0}] (x:ℂ) := by
  apply le_inf nhdsWithin_le_nhds
  rw [le_principal_iff]
  have he : ∀ᶠ z in 𝓝 (x:ℂ), z.re∈Ioo (0:ℝ) 1 :=
    continuous_re.continuousAt.eventually (Ioo_mem_nhds hx.1 hx.2)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz ho
  rcases ho with hi|hl|hr
  · exact hi
  · linarith [hz.1]
  · linarith [hz.2]

end JacobiExteriorContour

open private jacobiLeftParametrix_interval_jump_of_trace
  from PainleveOrthogonalSymplectic.JacobiLeftLensSectorGeometry

/-- Uniform actual left local-matrix bounds on the real physical cut. -/
theorem exists_uniform_leftLocal_real_bound {a b : ℝ} :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r∈Ioo (0:ℝ) δ, ∀ n : ℕ,
      ∀ {x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}, ModelRH a x Ψ C →
      IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] (r:ℂ))
        (fun z => ‖jacobiLocalParametrix (n+1) a b Ψ z‖) := by
  obtain ⟨δE,hδE,hHalf,hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δT,hδT,hT⟩ := exists_uniform_jacobiLocalCoordinate_full_cut_traces
  refine ⟨min δE δT,lt_min hδE hδT,(min_le_left _ _).trans hHalf,?_⟩
  intro r hr n x Ψ C hM
  have hN : 0<n+1 := Nat.succ_pos n
  have hr01 : r∈Ioo (0:ℝ) 1 := ⟨hr.1,(hr.2.trans_le ((min_le_left _ _).trans hHalf)).trans (by norm_num)⟩
  have hrE : (r:ℂ)∈ball (0:ℂ) δE := by
    simpa [mem_ball,dist_zero_right,abs_of_pos hr.1] using hr.2.trans_le (min_le_left _ _)
  obtain ⟨p,m,hp,hm,_⟩ := jacobiLeftParametrix_interval_jump_of_trace hN hM hr01
    ((hE (n+1) hN).1 _ hrE).continuousAt
    (hT r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ hN)
  obtain ⟨B,hB⟩ := (isBoundedUnder_norm_nonreal_of_traces hp hm).eventually_le
  exact ⟨B,hB.filter_mono (JacobiExteriorContour.outerDomain_nhds_le_nonreal hr01)⟩

/-- Uniform actual right local-matrix bounds on the real physical cut. -/
theorem exists_uniform_rightLocal_real_bound (a : ℝ) {b : ℝ} (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r∈Ioo (0:ℝ) δ, ∀ n : ℕ,
      IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] ((1-r:ℝ):ℂ))
        (fun z => ‖jacobiRightLocalParametrix a b (n+1) z‖) := by
  obtain ⟨v,hv,hJ⟩ := (nhdsLT_basis (1:ℝ)).mem_iff.mp (eventually_jacobiRightLocal_interval_jump a hb)
  refine ⟨min (1/2) (1-v),lt_min (by norm_num) (sub_pos.mpr hv),min_le_left _ _,?_⟩
  intro r hr n
  have hx : 1-r∈Ioo v 1 := ⟨by linarith [hr.2.trans_le (min_le_right _ _)],by linarith [hr.1]⟩
  have hx01 : 1-r∈Ioo (0:ℝ) 1 := ⟨by linarith [hr.2.trans_le (min_le_left _ _)],hx.2⟩
  obtain ⟨p,m,hp,hm,_⟩ := hJ hx (n+1) (Nat.succ_pos n)
  obtain ⟨B,hB⟩ := (isBoundedUnder_norm_nonreal_of_traces hp hm).eventually_le
  exact ⟨B,hB.filter_mono (JacobiExteriorContour.outerDomain_nhds_le_nonreal hx01)⟩

theorem outer_real_bound {a b x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] (x:ℂ))
      (fun z => ‖jacobiOuterParametrix a b z‖) := by
  obtain ⟨p,m,hp,hm,_⟩ := jacobiOuterParametrix_trace_jump a b hx
  obtain ⟨B,hB⟩ := (isBoundedUnder_norm_nonreal_of_traces hp hm).eventually_le
  exact ⟨B,hB.filter_mono (JacobiExteriorContour.outerDomain_nhds_le_nonreal hx)⟩


/-- Uniform left local-matrix bounds at the exterior real intersection. -/
theorem exists_uniform_leftLocal_exterior_bound {a b : ℝ} :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ n : ℕ,
      ∀ {x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}, ModelRH a x Ψ C →
      IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] (-(r:ℂ)))
        (fun z => ‖jacobiLocalParametrix (n+1) a b Ψ z‖) := by
  obtain ⟨δE,hδE,_,hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δP,hδP,hP⟩ := exists_uniform_jacobiLocalCoordinate_negative_positive
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhase.eventually_analyticAt
  refine ⟨min δE (min δP δC),lt_min hδE (lt_min hδP hδC),?_⟩
  intro r hr n x Ψ C hM
  have hN : 0<n+1 := Nat.succ_pos n
  have hNorm : ‖-(r:ℂ)‖=r := by simp [abs_of_pos hr.1]
  have hBall : -(r:ℂ)∈ball (0:ℂ) δE := by
    simpa only [mem_ball,dist_zero_right,hNorm] using hr.2.trans_le (min_le_left _ _)
  obtain ⟨u,hu,hU⟩ := hP r ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ (n+1) hN
  have hCoord : AnalyticAt ℂ (jacobiLocalCoordinate (n+1)) (-(r:ℂ)) := analyticAt_const.mul
    (hC (by rw [dist_zero_right,hNorm]; exact hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hξ : jacobiLocalCoordinate (n+1) (-(r:ℂ))∈rhDomain := by rw [hU]; exact rhDomain_pos_real hu
  have hGauge := analyticAt_jacobiLocalPhysicalGauge_left (n+1) a b
    (show -(-(r:ℂ))∈slitPlane from Or.inl (by simp; exact hr.1))
    (show 1-(-(r:ℂ))∈slitPlane from Or.inl (by simp; linarith [hr.1]))
  have hA : AnalyticAt ℂ (jacobiLocalParametrix (n+1) a b Ψ) (-(r:ℂ)) :=
    (((hE (n+1) hN).1 _ hBall).mul ((hM.analytic _ hξ).comp hCoord)).mul hGauge
  exact (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm.isBoundedUnder_le

/-- Uniform actual right local-matrix bounds at the exterior real point. -/
theorem exists_uniform_rightLocal_exterior_bound (a : ℝ) {b : ℝ} (hb : -1<b) :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ n : ℕ,
      IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] (1+(r:ℂ)))
        (fun z => ‖jacobiRightLocalParametrix a b (n+1) z‖) := by
  obtain ⟨δA,hδA,hA⟩ := Metric.eventually_nhds_iff.mp (eventually_analyticAt_jacobiRightLocal a hb)
  obtain ⟨δP,hδP,hP⟩ := exists_uniform_jacobiLocalCoordinate_negative_positive
  refine ⟨min δA δP,lt_min hδA hδP,?_⟩
  intro r hr n
  have hN : 0<n+1 := Nat.succ_pos n
  have hNorm : ‖(1+(r:ℂ))-1‖=r := by simp [abs_of_pos hr.1]
  have hBall : 1+(r:ℂ)∈ball (1:ℂ) δA := by
    simpa only [mem_ball,dist_eq_norm,hNorm] using hr.2.trans_le (min_le_left _ _)
  obtain ⟨u,hu,hU⟩ := hP r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ (n+1) hN
  have hξ : jacobiRightCoordinate (n+1) (1+(r:ℂ))∈rhDomain := by
    rw [jacobiRightCoordinate_reflect,show (1:ℂ)-(1+(r:ℂ))= -(r:ℂ) by ring,hU]
    exact rhDomain_pos_real hu
  have hAP := hA hBall (n+1) hN (Or.inr (by simpa using hr.1)) hξ
  exact (hAP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm.isBoundedUnder_le

namespace JacobiExteriorContour

/-- Matrix bounds at all four real matching-circle intersections, before
inversion and independently of the physical lens membership. -/
theorem exists_radius_real_circle_matrix_bounds {a b : ℝ} (_ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r∈Ioo (0:ℝ) δ, ∀ n : ℕ,
      ∀ {x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}, ModelRH a x Ψ C →
      ∀ q p, ‖p-center q‖=r → p.im=0 →
      IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] p)
        (fun z => ‖jacobiMatchingCircleLocal a b (n+1) Ψ q z‖) ∧
      IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] p) (fun z => ‖jacobiOuterParametrix a b z‖) := by
  obtain ⟨δLC,hδLC,hHLC,hLC⟩ := exists_uniform_leftLocal_real_bound (a:=a) (b:=b)
  obtain ⟨δRC,hδRC,_,hRC⟩ := exists_uniform_rightLocal_real_bound a hb
  obtain ⟨δLE,hδLE,hLE⟩ := exists_uniform_leftLocal_exterior_bound (a:=a) (b:=b)
  obtain ⟨δRE,hδRE,hRE⟩ := exists_uniform_rightLocal_exterior_bound a hb
  let δ := min δLC (min δRC (min δLE δRE))
  refine ⟨δ,lt_min hδLC (lt_min hδRC (lt_min hδLE hδRE)),(min_le_left _ _).trans hHLC,?_⟩
  intro r hr n x Ψ C hM q p hp hi
  have hrLC : r∈Ioo (0:ℝ) δLC := ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
  have hrRC : r∈Ioo (0:ℝ) δRC := ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hrLE : r∈Ioo (0:ℝ) δLE := ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hrRE : r∈Ioo (0:ℝ) δRE := ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hrHalf : r<1/2 := hrLC.2.trans_le hHLC
  have hc : (center q).im=0 := by fin_cases q <;> simp [center]
  have hOut (p : ℂ) (ho : p∈jacobiOuterDomain) :
      IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] p) (fun z => ‖jacobiOuterParametrix a b z‖) :=
    ((analyticAt_jacobiOuterParametrix a b ho).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm.isBoundedUnder_le
  rcases jacobiRealCircle_point_cases hr.1 hc hi hp with hpos|hneg
  · fin_cases q
    · rw [hpos]
      simpa [center,jacobiMatchingCircleLocal] using
        And.intro (hLC r hrLC n hM) (outer_real_bound (a:=a) (b:=b) ⟨hr.1,by linarith⟩)
    · rw [hpos]
      simpa [center,jacobiMatchingCircleLocal] using
        And.intro (hRE r hrRE n) (hOut (1+(r:ℂ)) (Or.inr (Or.inr (by simpa using hr.1))))
  · fin_cases q
    · rw [hneg]
      simpa [center,jacobiMatchingCircleLocal] using
        And.intro (hLE r hrLE n hM) (hOut (-(r:ℂ)) (Or.inr (Or.inl (by simpa using neg_neg_of_pos hr.1))))
    · rw [hneg]
      simpa [center,jacobiMatchingCircleLocal,Complex.ofReal_sub,Complex.ofReal_one] using
        And.intro (hRC r hrRC n) (outer_real_bound (a:=a) (b:=b)
          (show 1-r∈Ioo (0:ℝ) 1 from ⟨by linarith,by linarith [hr.1]⟩))

/-- The exact real-vertex reduction. The only input still exposed here is
the opened FIK matrix bound at real nonendpoint points. -/
theorem exists_radius_rawError_real_vertex_bound_of_opened_bound {a b : ℝ}
    (ha : -1<a) (hb : -1<b)
    (hS : ∀ {t : ℝ} (ht : 0≤t) (n : ℕ) (upper lower : Set ℂ) {p : ℂ},
      p.im=0 → p≠0 → p≠1 → IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] p)
        (fun z => ‖jacobiLensS ha hb ht n upper lower z‖)) :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ P : JacobiExteriorContour r,
      ∀ {t x : ℝ} (ht : 0<t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix), ModelRH a x Ψ C →
      ∀ p∈P.exceptionalSet (n+1), p.im=0 →
        IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain (n+1)] p) (fun z => ‖P.rawError ha hb ht.le n Ψ z‖) := by
  obtain ⟨δM,hδM,_,hM⟩ := exists_radius_real_circle_matrix_bounds ha hb
  obtain ⟨δD,hδD,hD⟩ := exists_radius_det_finiteParametrix_branch ha hb
  obtain ⟨δB,hδB,hB⟩ := exists_radius_branchDomain_subset_outerDomain
  refine ⟨min δM (min δD δB),lt_min hδM (lt_min hδD hδB),?_⟩
  intro r hr P t x ht n Ψ C hModel p hp hi
  have hN : 0<n+1 := Nat.succ_pos n
  have hSub := hB r ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ P (n+1) hN
  have hFilter : 𝓝[P.branchDomain (n+1)] p ≤ 𝓝[jacobiOuterDomain] p := nhdsWithin_mono _ hSub
  have hSphere : ∃ q : Fin 2, p∈sphere (center q) r := by
    rcases P.exceptionalSet_subset_errorContour (n+1) hp with (h0|h1)|hpoly
    · exact ⟨0,by simpa using h0⟩
    · exact ⟨1,by simpa using h1⟩
    · exact (P.polygon_im_ne_zero hpoly hi).elim
  obtain ⟨q,hpQ⟩ := hSphere
  have hpNorm : ‖p-center q‖=r := by simpa only [mem_sphere,dist_eq_norm] using hpQ
  obtain ⟨hLocal,hOuter⟩ := hM r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ n hModel q p hpNorm hi
  have hp0 : p≠0 := by intro he; subst p; fin_cases q <;> simp [center] at hpNorm <;> linarith [hr.1,P.upper.radius_lt_half]
  have hp1 : p≠1 := by intro he; subst p; fin_cases q <;> simp [center] at hpNorm <;> linarith [hr.1,P.upper.radius_lt_half]
  have hSb := hS ht.le n (P.upperLens (n+1)) (P.lowerLens (n+1)) hi hp0 hp1
  have hTransfer {f : ℂ → RHMatrix} (h : IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] p) (fun z => ‖f z‖)) :
      IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain (n+1)] p) (fun z => ‖f z‖) := by
    obtain ⟨B,hb⟩ := h.eventually_le
    exact ⟨B,hb.filter_mono hFilter⟩
  exact P.rawError_bound_of_active_matrix_bounds ha hb ht.le n Ψ q hpQ
    (hTransfer hSb) (hTransfer hLocal) (hTransfer hOuter)
    (hD r ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ P n hModel)

/-- Actual boundedness at every real exceptional point of the physical
six-piece contour. The filter is the full raw branch domain; no angular
or side restriction is imposed. -/
theorem exists_fixed_radius_rawError_real_vertex_bound {a b : ℝ}
    (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ P : JacobiExteriorContour r,
      ∀ {t x : ℝ} (ht : 0<t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix), ModelRH a x Ψ C →
      P.HasRayAttachments (n+1) → ∀ p∈P.exceptionalSet (n+1), p.im=0 →
        IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain (n+1)] p) (fun z => ‖P.rawError ha hb ht.le n Ψ z‖) := by
  obtain ⟨δ,hδ,hB⟩ := exists_radius_rawError_real_vertex_bound_of_opened_bound ha hb
    (by
      intro t ht n upper lower p hp hp0 hp1
      exact isBoundedUnder_norm_jacobiLensS_real ha hb ht n upper lower hp hp0 hp1)
  refine ⟨δ,hδ,?_⟩
  intro r hr P t x ht n Ψ C hM _hAttach p hp hi
  exact hB r hr P ht n Ψ C hM p hp hi

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
