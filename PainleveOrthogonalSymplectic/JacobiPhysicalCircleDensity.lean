import PainleveOrthogonalSymplectic.JacobiPhysicalCircleTraces
import PainleveOrthogonalSymplectic.JacobiExteriorDensity
import Mathlib.Tactic

/-! Analytic physical density germs on clockwise matching circles away from
the physical cut and the model rays. Regional flags are fixed locally;
the geometric side membership is used only for the actual trace theorem. -/

open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

namespace PainleveOrthogonalSymplectic
noncomputable section
set_option maxHeartbeats 1200000

open private exterior_analytic_lower exterior_analytic_decay
  from PainleveOrthogonalSymplectic.JacobiExteriorDensity
open private physicalCircle_lensS_eq_branch physicalCircle_inv_continuous physicalLeftCircle_slit
  from PainleveOrthogonalSymplectic.JacobiPhysicalCircleTraces

private theorem circleDensity_analytic_inverse {P : ℂ → RHMatrix} {z : ℂ}
    (hP : AnalyticAt ℂ P z) (hDet : (P z).det=1) :
    AnalyticAt ℂ (fun w => (P w)⁻¹) z := by
  have hA := analyticAt_rhQuotient (f := fun _ : ℂ => (1 : RHMatrix)) analyticAt_const hP
  have hd := (analyticAt_rhDet hP).inv (by rw [hDet]; exact one_ne_zero)
  simpa [Matrix.inv_def,rhQuotient] using hd.fun_smul hA

theorem analyticAt_jacobiPhysicalCircleBranch {N : ℕ} {a b : ℝ} {u l : Bool} {z : ℂ}
    (hActive : (u=true ∨ l=true) → z.im≠0) :
    AnalyticAt ℂ (jacobiPhysicalCircleBranch N a b u l) z := by
  have hd (hi : z.im≠0) : AnalyticAt ℂ (jacobiLensDecay N a b) z :=
    exterior_analytic_decay N a b
      ⟨⟨Or.inl hi,mem_slitPlane_iff.mpr (Or.inr hi)⟩,
        mem_slitPlane_iff.mpr (Or.inr (by simpa using neg_ne_zero.mpr hi))⟩
  cases u
  · cases l
    · exact analyticAt_const
    · exact exterior_analytic_lower (hd (hActive (Or.inr rfl)))
  · exact exterior_analytic_lower (hd (hActive (Or.inl rfl))).neg

/-- The ordinary interior (minus) branch on a clockwise circle. -/
def jacobiPhysicalCircleMinus {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t)
    (n : ℕ) (u l : Bool) (P : ℂ → RHMatrix) (z : ℂ) : RHMatrix :=
  (jacobiLensT ha hb ht n z * jacobiPhysicalCircleBranch (n+1) a b u l z) * (P z)⁻¹

/-- The ordinary exterior (plus) branch on a clockwise circle. -/
def jacobiPhysicalCirclePlus {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t)
    (n : ℕ) (u l : Bool) (z : ℂ) : RHMatrix :=
  (jacobiLensT ha hb ht n z * jacobiPhysicalCircleBranch (n+1) a b u l z) *
    (jacobiOuterParametrix a b z)⁻¹

/-- The actual density R₋(P_local P_outer⁻¹−I). -/
def jacobiPhysicalCircleDensity {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t)
    (n : ℕ) (u l : Bool) (P : ℂ → RHMatrix) (z : ℂ) : RHMatrix :=
  jacobiPhysicalCircleMinus ha hb ht n u l P z *
    (P z * (jacobiOuterParametrix a b z)⁻¹ - 1)

theorem jacobiPhysicalCircleDensity_eq_trace_difference {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (u l : Bool)
    (P : ℂ → RHMatrix) {z : ℂ} (hDet : (P z).det=1) :
    jacobiPhysicalCircleDensity ha hb ht n u l P z =
      jacobiPhysicalCirclePlus ha hb ht n u l z - jacobiPhysicalCircleMinus ha hb ht n u l P z := by
  unfold jacobiPhysicalCircleDensity
  rw [mul_sub,mul_one]
  exact congrArg (fun M : RHMatrix => M - jacobiPhysicalCircleMinus ha hb ht n u l P z)
    (jacobiFiniteError_circle_jump (S := jacobiLensT ha hb ht n z *
      jacobiPhysicalCircleBranch (n+1) a b u l z)
      (O := jacobiOuterParametrix a b z) hDet).symm

theorem analyticAt_jacobiPhysicalCircleMinus {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (u l : Bool)
    {P : ℂ → RHMatrix} {z : ℂ} (hz : z∈jacobiOuterDomain)
    (hActive : (u=true ∨ l=true) → z.im≠0)
    (hP : AnalyticAt ℂ P z) (hDet : (P z).det=1) :
    AnalyticAt ℂ (jacobiPhysicalCircleMinus ha hb ht n u l P) z :=
  ((analyticOnNhd_jacobiLensT ha hb ht n z hz).mul
    (analyticAt_jacobiPhysicalCircleBranch hActive)).mul (circleDensity_analytic_inverse hP hDet)

theorem analyticAt_jacobiPhysicalCirclePlus {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (u l : Bool)
    {z : ℂ} (hz : z∈jacobiOuterDomain)
    (hActive : (u=true ∨ l=true) → z.im≠0) :
    AnalyticAt ℂ (jacobiPhysicalCirclePlus ha hb ht n u l) z :=
  ((analyticOnNhd_jacobiLensT ha hb ht n z hz).mul
    (analyticAt_jacobiPhysicalCircleBranch hActive)).mul
      (circleDensity_analytic_inverse (analyticAt_jacobiOuterParametrix a b hz)
        (det_jacobiOuterParametrix a b hz))

theorem analyticAt_jacobiPhysicalCircleDensity {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (u l : Bool)
    {P : ℂ → RHMatrix} {z : ℂ} (hz : z∈jacobiOuterDomain)
    (hActive : (u=true ∨ l=true) → z.im≠0)
    (hP : AnalyticAt ℂ P z) (hDet : (P z).det=1) :
    AnalyticAt ℂ (jacobiPhysicalCircleDensity ha hb ht n u l P) z :=
  (analyticAt_jacobiPhysicalCircleMinus ha hb ht n u l hz hActive hP hDet).mul
    ((hP.mul (circleDensity_analytic_inverse (analyticAt_jacobiOuterParametrix a b hz)
      (det_jacobiOuterParametrix a b hz))).sub analyticAt_const)

/-- Actual ordinary full radial traces and their Cauchy density. All
regional hypotheses identify traces only; analyticity is a local matrix fact. -/
theorem jacobiPhysicalCircleDensity_actual_traces {a b t r : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix)
    (upper lower : Set ℂ) {c z : ℂ} {u l : Bool} {P : ℂ → RHMatrix}
    (_hr : 0<r) (_hCircle : ‖z-c‖=r) (hz : z∈jacobiOuterDomain)
    (hActive : (u=true ∨ l=true) → z.im≠0)
    (hRegionIn : ∀ᶠ w in 𝓝[{w : ℂ | ‖w-c‖<r}] z, (w∈upper ↔ u=true) ∧ (w∈lower ↔ l=true))
    (hRegionOut : ∀ᶠ w in 𝓝[{w : ℂ | r<‖w-c‖}] z, (w∈upper ↔ u=true) ∧ (w∈lower ↔ l=true))
    (hSelectIn : jacobiFiniteErrorParametrix a b r (n+1) Ψ =ᶠ[𝓝[{w : ℂ | ‖w-c‖<r}] z] P)
    (hSelectOut : jacobiFiniteErrorParametrix a b r (n+1) Ψ =ᶠ[𝓝[{w : ℂ | r<‖w-c‖}] z] jacobiOuterParametrix a b)
    (hP : AnalyticAt ℂ P z) (hPdet : (P z).det=1) :
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
      (𝓝[{w : ℂ | ‖w-c‖<r}] z) (𝓝 (jacobiPhysicalCircleMinus ha hb ht n u l P z)) ∧
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
      (𝓝[{w : ℂ | r<‖w-c‖}] z) (𝓝 (jacobiPhysicalCirclePlus ha hb ht n u l z)) ∧
    AnalyticAt ℂ (jacobiPhysicalCircleDensity ha hb ht n u l P) z ∧
    jacobiPhysicalCircleDensity ha hb ht n u l P z =
      jacobiPhysicalCirclePlus ha hb ht n u l z - jacobiPhysicalCircleMinus ha hb ht n u l P z := by
  let F w := jacobiLensT ha hb ht n w * jacobiPhysicalCircleBranch (n+1) a b u l w
  have hF : ContinuousAt F z := ((analyticOnNhd_jacobiLensT ha hb ht n z hz).mul
    (analyticAt_jacobiPhysicalCircleBranch hActive)).continuousAt
  have hIn : Tendsto (jacobiLensS ha hb ht n upper lower)
      (𝓝[{w : ℂ | ‖w-c‖<r}] z) (𝓝 (F z)) :=
    (hF.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (physicalCircle_lensS_eq_branch ha hb ht n upper lower hRegionIn).symm
  have hOut : Tendsto (jacobiLensS ha hb ht n upper lower)
      (𝓝[{w : ℂ | r<‖w-c‖}] z) (𝓝 (F z)) :=
    (hF.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (physicalCircle_lensS_eq_branch ha hb ht n upper lower hRegionOut).symm
  have hPi := (circleDensity_analytic_inverse hP hPdet).continuousAt
  have hOi := (circleDensity_analytic_inverse (analyticAt_jacobiOuterParametrix a b hz)
    (det_jacobiOuterParametrix a b hz)).continuousAt
  refine ⟨?_,?_,analyticAt_jacobiPhysicalCircleDensity ha hb ht n u l hz hActive hP hPdet,
    jacobiPhysicalCircleDensity_eq_trace_difference ha hb ht n u l P hPdet⟩
  · apply (hIn.mul (hPi.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards [hSelectIn] with w hw
    simp only [jacobiFiniteErrorMatrix,hw]
  · apply (hOut.mul (hOi.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards [hSelectOut] with w hw
    simp only [jacobiFiniteErrorMatrix,hw]

/-- A regular circle density has a concrete bounded analytic germ. No
claim of a single branch across an attachment or model ray is used. -/
theorem exists_jacobiPhysicalCircleDensity_local_bound {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (u l : Bool)
    {P : ℂ → RHMatrix} {z : ℂ} (hz : z∈jacobiOuterDomain)
    (hActive : (u=true ∨ l=true) → z.im≠0)
    (hP : AnalyticAt ℂ P z) (hDet : (P z).det=1) :
    ∃ ε>(0:ℝ), ∃ C : ℝ, ∀ w : ℂ, dist w z<ε →
      ‖jacobiPhysicalCircleDensity ha hb ht n u l P w‖ ≤ C := by
  let F := jacobiPhysicalCircleDensity ha hb ht n u l P
  have hC : ContinuousAt F z :=
    (analyticAt_jacobiPhysicalCircleDensity ha hb ht n u l hz hActive hP hDet).continuousAt
  have hB : ∀ᶠ w in 𝓝 z, ‖F w‖ < ‖F z‖+1 :=
    hC.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε,hε,hB⟩ := Metric.eventually_nhds_iff.mp hB
  exact ⟨ε,hε,‖F z‖+1,fun w hw => (hB hw).le⟩

/-- Actual left local matrix supplies the analytic density input at every
regular point of every fixed sufficiently small circle. Radius is chosen
before rank, FIK time, and model time. -/
theorem exists_jacobiPhysicalLeftCircleDensity_analytic {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r : ℝ, 0<r → r<δ →
      ∀ {t x : ℝ} (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix), ModelRH a x Ψ C →
      ∀ {z : ℂ} {u l : Bool}, ‖z‖=r → z∈jacobiOuterDomain → jacobiLocalCoordinate (n+1) z∈rhDomain →
      ((u=true ∨ l=true) → z.im≠0) →
      AnalyticAt ℂ (jacobiPhysicalCircleDensity ha hb ht n u l (jacobiLocalParametrix (n+1) a b Ψ)) z := by
  obtain ⟨δE,hδE,hδHalf,hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhase.eventually_analyticAt
  refine ⟨min δE δC,lt_min hδE hδC,(min_le_left _ _).trans hδHalf,?_⟩
  intro r hr hrδ t x ht n Ψ C hModel z u l hzNorm hzOuter hξ hActive
  have hN : 0<n+1 := Nat.succ_pos n
  have hzE : z∈Metric.ball (0:ℂ) δE := by
    rw [Metric.mem_ball,dist_eq_norm,sub_zero,hzNorm]
    exact hrδ.trans_le (min_le_left _ _)
  have hCoord : AnalyticAt ℂ (jacobiLocalCoordinate (n+1)) z :=
    analyticAt_const.mul (hC (by rw [dist_eq_norm,sub_zero,hzNorm]; exact hrδ.trans_le (min_le_right _ _)))
  have hn : ‖z‖<1/2 := by rw [hzNorm]; exact hrδ.trans_le ((min_le_left _ _).trans hδHalf)
  have hSlit := physicalLeftCircle_slit hzOuter hn
  have hP : AnalyticAt ℂ (jacobiLocalParametrix (n+1) a b Ψ) z :=
    ((((hE (n+1) hN).1 z hzE).mul ((hModel.analytic _ hξ).comp hCoord)).mul
      (analyticAt_jacobiLocalPhysicalGauge_left (n+1) a b hSlit.1 hSlit.2))
  have hPdet : (jacobiLocalParametrix (n+1) a b Ψ z).det=1 := by
    simp only [jacobiLocalParametrix,Matrix.det_mul,(hE (n+1) hN).2.1 z hzE,hModel.det_eq_one hξ,
      det_jacobiLocalPhysicalGauge (n+1) a b (jacobiOuterDomain_ne_zero hzOuter) (jacobiOuterDomain_ne_one hzOuter),one_mul]
  exact analyticAt_jacobiPhysicalCircleDensity ha hb ht n u l hzOuter hActive hP hPdet

/-- The actual static right Bessel matrix supplies the same analytic
regular-circle density input for all b>−1, without a model premise. -/
theorem exists_jacobiPhysicalRightCircleDensity_analytic {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r : ℝ, 0<r → r<δ →
      ∀ {t : ℝ} (ht : 0≤t) (n : ℕ),
      ∀ {z : ℂ} {u l : Bool}, ‖z-1‖=r → z∈jacobiOuterDomain → jacobiRightCoordinate (n+1) z∈rhDomain →
      ((u=true ∨ l=true) → z.im≠0) →
      AnalyticAt ℂ (jacobiPhysicalCircleDensity ha hb ht n u l (jacobiRightLocalParametrix a b (n+1))) z := by
  obtain ⟨δA,hδA,hA⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_analyticAt_jacobiRightLocal a hb).and (eventually_det_jacobiRightLocal a hb))
  let δ := min δA (1/2)
  refine ⟨δ,lt_min hδA (by norm_num),min_le_right _ _,?_⟩
  intro r hr hrδ t ht n z u l hzNorm hzOuter hξ hActive
  have hN : 0<n+1 := Nat.succ_pos n
  have hLocal := hA (by rw [dist_eq_norm,hzNorm]; exact hrδ.trans_le (min_le_left _ _))
  have hHalf : r<1/2 := hrδ.trans_le (min_le_right _ _)
  have hRe : 0<z.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (z-1))).1
    simp only [Complex.sub_re,Complex.one_re,hzNorm] at h
    linarith
  have hSide : z.im≠0 ∨ 1<z.re := by
    rcases hzOuter with hi | hl | hr
    · exact Or.inl hi
    · exact False.elim (by linarith)
    · exact Or.inr hr
  exact analyticAt_jacobiPhysicalCircleDensity ha hb ht n u l hzOuter hActive
    (hLocal.1 (n+1) hN hSide hξ) (hLocal.2 (n+1) hN hzOuter hξ.1)

end
end PainleveOrthogonalSymplectic
