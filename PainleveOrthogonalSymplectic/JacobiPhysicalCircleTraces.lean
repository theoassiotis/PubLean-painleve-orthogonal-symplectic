import PainleveOrthogonalSymplectic.JacobiRightIntervalTrace
import PainleveOrthogonalSymplectic.JacobiLeftParametrixUniform
import Mathlib.Tactic

/-! Ordinary physical traces on the two clockwise Jacobi matching circles.
The plus side is exterior. Geometric membership hypotheses are used only
to identify the common opened-matrix trace, never to strengthen the symbol. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

namespace PainleveOrthogonalSymplectic
noncomputable section
set_option maxHeartbeats 1200000

open private analyticAt_jacobiLensWeight continuous_rhLower
  from PainleveOrthogonalSymplectic.JacobiLensOpening

/-- A fixed local choice of upper/lower lens branch. -/
def jacobiPhysicalCircleBranch (N : ℕ) (a b : ℝ) (u l : Bool) (z : ℂ) : RHMatrix :=
  if u then rhLower (-jacobiLensDecay N a b z)
  else if l then rhLower (jacobiLensDecay N a b z) else 1

private theorem physicalCircle_branch_continuous {N : ℕ} {a b : ℝ} {u l : Bool} {z : ℂ}
    (hActive : (u=true ∨ l=true) → z.im≠0) :
    ContinuousAt (jacobiPhysicalCircleBranch N a b u l) z := by
  have hDecay (hz : z.im≠0) : ContinuousAt (jacobiLensDecay N a b) z := by
    have hOuter : z∈jacobiOuterDomain := Or.inl hz
    exact (((analyticOnNhd_jacobiLensPhase z hOuter).continuousAt.pow (2*N)).inv₀
      (pow_ne_zero _ (jacobiLensPhase_ne_zero hOuter))).div
      (analyticAt_jacobiLensWeight a b (Or.inr hz) (Or.inr (by simpa using neg_ne_zero.mpr hz))).continuousAt
      (jacobiLensWeight_ne_zero a b hOuter)
  cases u
  · cases l
    · exact continuousAt_const
    · exact continuous_rhLower.continuousAt.comp (hDecay (hActive (Or.inr rfl)))
  · exact continuous_rhLower.continuousAt.comp (hDecay (hActive (Or.inl rfl))).neg

private theorem physicalCircle_lensS_eq_branch {a b t : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (upper lower : Set ℂ)
    {L : Filter ℂ} {u l : Bool}
    (hRegion : ∀ᶠ z in L, (z∈upper ↔ u=true) ∧ (z∈lower ↔ l=true)) :
    jacobiLensS ha hb ht n upper lower =ᶠ[L]
      (fun z => jacobiLensT ha hb ht n z * jacobiPhysicalCircleBranch (n+1) a b u l z) := by
  classical
  filter_upwards [hRegion] with z hz
  cases u <;> cases l <;> simp_all [jacobiLensS,jacobiPhysicalCircleBranch]

private theorem physicalCircle_inv_continuous {P : ℂ → RHMatrix} {z : ℂ}
    (hP : ContinuousAt P z) (hDet : (P z).det=1) : ContinuousAt (fun w => (P w)⁻¹) z :=
  (continuousAt_matrix_inv (P z) (by rw [Ring.inverse_eq_inv',hDet]; exact continuousAt_inv₀ one_ne_zero)).comp hP

/-- Actual ordinary circle traces. The region choices are explicit on both
full circle sides; outside is plus and inside is minus. -/
theorem jacobiPhysicalCircle_traces_of_continuous_local {a b t r : ℝ}
    (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix)
    (upper lower : Set ℂ) {c z : ℂ} {u l : Bool} {Plocal : ℂ → RHMatrix}
    (_hr : 0<r) (_hCircle : ‖z-c‖=r) (hz : z∈jacobiOuterDomain)
    (hActive : (u=true ∨ l=true) → z.im≠0)
    (hRegionIn : ∀ᶠ w in 𝓝[{w : ℂ | ‖w-c‖<r}] z, (w∈upper ↔ u=true) ∧ (w∈lower ↔ l=true))
    (hRegionOut : ∀ᶠ w in 𝓝[{w : ℂ | r<‖w-c‖}] z, (w∈upper ↔ u=true) ∧ (w∈lower ↔ l=true))
    (hSelectIn : jacobiFiniteErrorParametrix a b r (n+1) Ψ =ᶠ[𝓝[{w : ℂ | ‖w-c‖<r}] z] Plocal)
    (hSelectOut : jacobiFiniteErrorParametrix a b r (n+1) Ψ =ᶠ[𝓝[{w : ℂ | r<‖w-c‖}] z] jacobiOuterParametrix a b)
    (hP : ContinuousAt Plocal z) (hPdet : (Plocal z).det=1) :
    ∃ Rminus Rplus : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
        (𝓝[{w : ℂ | ‖w-c‖<r}] z) (𝓝 Rminus) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
        (𝓝[{w : ℂ | r<‖w-c‖}] z) (𝓝 Rplus) ∧
      Rplus=Rminus*(Plocal z*(jacobiOuterParametrix a b z)⁻¹) := by
  let F w := jacobiLensT ha hb ht n w * jacobiPhysicalCircleBranch (n+1) a b u l w
  have hF : ContinuousAt F z :=
    (analyticOnNhd_jacobiLensT ha hb ht n z hz).continuousAt.mul (physicalCircle_branch_continuous hActive)
  have hSin : Tendsto (jacobiLensS ha hb ht n upper lower)
      (𝓝[{w : ℂ | ‖w-c‖<r}] z) (𝓝 (F z)) :=
    (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' (physicalCircle_lensS_eq_branch ha hb ht n upper lower hRegionIn).symm
  have hSout : Tendsto (jacobiLensS ha hb ht n upper lower)
      (𝓝[{w : ℂ | r<‖w-c‖}] z) (𝓝 (F z)) :=
    (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' (physicalCircle_lensS_eq_branch ha hb ht n upper lower hRegionOut).symm
  have hO := (analyticAt_jacobiOuterParametrix a b hz).continuousAt
  have hOi := physicalCircle_inv_continuous hO (det_jacobiOuterParametrix a b hz)
  have hPi := physicalCircle_inv_continuous hP hPdet
  refine ⟨F z*(Plocal z)⁻¹,F z*(jacobiOuterParametrix a b z)⁻¹,?_,?_,jacobiFiniteError_circle_jump hPdet⟩
  · apply (hSin.mul (hPi.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards [hSelectIn] with w hw
    simp only [jacobiFiniteErrorMatrix,hw]
  · apply (hSout.mul (hOi.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards [hSelectOut] with w hw
    simp only [jacobiFiniteErrorMatrix,hw]

/-- The full radial side filters select the actual local and outer pieces
on a left matching circle, separated from the other disk. -/
theorem jacobiPhysicalLeftCircle_selection {a b r : ℝ} (hrHalf : r<1/2)
    (N : ℕ) (Ψ : ℂ → RHMatrix) {z : ℂ} (hz : ‖z‖=r) :
    (jacobiFiniteErrorParametrix a b r N Ψ =ᶠ[𝓝[{w : ℂ | ‖w‖<r}] z] jacobiLocalParametrix N a b Ψ) ∧
    (jacobiFiniteErrorParametrix a b r N Ψ =ᶠ[𝓝[{w : ℂ | r<‖w‖}] z] jacobiOuterParametrix a b) := by
  have hFar : r<‖z-1‖ := by
    have h := norm_sub_norm_le (1:ℂ) z
    rw [norm_one,hz,norm_sub_rev] at h
    linarith
  have hNear : ∀ᶠ w in 𝓝 z, r<‖w-1‖ :=
    ((continuousAt_id.sub continuousAt_const).norm).eventually (lt_mem_nhds hFar)
  constructor
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hIn : w∈Metric.ball (0:ℂ) r := by simpa [Metric.mem_ball,dist_eq_norm] using hw
    simp only [jacobiFiniteErrorParametrix,ite_eq_left hIn]
  · filter_upwards [self_mem_nhdsWithin,hNear.filter_mono nhdsWithin_le_nhds] with w hw hOther
    have hNot : w∉Metric.ball (0:ℂ) r := by simpa [Metric.mem_ball,dist_eq_norm] using not_lt_of_ge hw.le
    have hNotOther : w∉Metric.ball (1:ℂ) r := by simpa [Metric.mem_ball,dist_eq_norm] using not_lt_of_ge hOther.le
    simp only [jacobiFiniteErrorParametrix,ite_eq_right hNot,ite_eq_right hNotOther]

/-- The full radial side filters select the right local and outer pieces. -/
theorem jacobiPhysicalRightCircle_selection {a b r : ℝ} (hrHalf : r<1/2)
    (N : ℕ) (Ψ : ℂ → RHMatrix) {z : ℂ} (hz : ‖z-1‖=r) :
    (jacobiFiniteErrorParametrix a b r N Ψ =ᶠ[𝓝[{w : ℂ | ‖w-1‖<r}] z] jacobiRightLocalParametrix a b N) ∧
    (jacobiFiniteErrorParametrix a b r N Ψ =ᶠ[𝓝[{w : ℂ | r<‖w-1‖}] z] jacobiOuterParametrix a b) := by
  have hFar : r<‖z‖ := by
    have h := norm_sub_norm_le (1:ℂ) (1-z)
    rw [norm_one,show (1:ℂ)-(1-z)=z by ring,norm_sub_rev,hz] at h
    linarith
  have hNear : ∀ᶠ w in 𝓝 z, r<‖w‖ := continuous_norm.continuousAt.eventually (lt_mem_nhds hFar)
  have hNot (w : ℂ) (hw : r<‖w‖) : w∉Metric.ball (0:ℂ) r := by
    simpa [Metric.mem_ball,dist_eq_norm] using not_lt_of_ge hw.le
  constructor
  · filter_upwards [self_mem_nhdsWithin,hNear.filter_mono nhdsWithin_le_nhds] with w hw hOther
    have hIn : w∈Metric.ball (1:ℂ) r := by simpa [Metric.mem_ball,dist_eq_norm] using hw
    simp only [jacobiFiniteErrorParametrix,ite_eq_right (hNot w hOther),ite_eq_left hIn]
  · filter_upwards [self_mem_nhdsWithin,hNear.filter_mono nhdsWithin_le_nhds] with w hw hOther
    have hNotRight : w∉Metric.ball (1:ℂ) r := by simpa [Metric.mem_ball,dist_eq_norm] using not_lt_of_ge hw.le
    simp only [jacobiFiniteErrorParametrix,ite_eq_right (hNot w hOther),ite_eq_right hNotRight]

private theorem physicalLeftCircle_slit {z : ℂ} (hz : z∈jacobiOuterDomain) (hn : ‖z‖<1/2) :
    -z∈Complex.slitPlane ∧ 1-z∈Complex.slitPlane := by
  have hzr := Complex.re_le_norm z
  refine ⟨?_,Or.inl (by simp; linarith)⟩
  rcases hz with hi | hr | hr
  · exact Or.inr (by simpa using neg_ne_zero.mpr hi)
  · exact Or.inl (by simpa using neg_pos.mpr hr)
  · linarith

/-- On one fixed small left circle, the actual local model and FIK matrix
have ordinary clockwise error traces. The radius is chosen before the
finite rank and before the model time; only lens membership is supplied. -/
theorem exists_jacobiPhysicalLeftCircle_traces {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r : ℝ, 0<r → r<δ → ∀ upper lower : Set ℂ,
      ∀ {t x : ℝ} (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix), ModelRH a x Ψ C →
      ∀ {z : ℂ} {u l : Bool}, ‖z‖=r → z∈jacobiOuterDomain → jacobiLocalCoordinate (n+1) z∈rhDomain →
      ((u=true ∨ l=true) → z.im≠0) →
      (∀ᶠ w in 𝓝[{w : ℂ | ‖w‖<r}] z, (w∈upper ↔ u=true) ∧ (w∈lower ↔ l=true)) →
      (∀ᶠ w in 𝓝[{w : ℂ | r<‖w‖}] z, (w∈upper ↔ u=true) ∧ (w∈lower ↔ l=true)) →
      ∃ Rminus Rplus : RHMatrix,
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
          (𝓝[{w : ℂ | ‖w‖<r}] z) (𝓝 Rminus) ∧
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
          (𝓝[{w : ℂ | r<‖w‖}] z) (𝓝 Rplus) ∧
        Rplus=Rminus*(jacobiLocalParametrix (n+1) a b Ψ z*(jacobiOuterParametrix a b z)⁻¹) := by
  obtain ⟨δE,hδE,hδHalf,hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhase.eventually_analyticAt
  refine ⟨min δE δC,lt_min hδE hδC,(min_le_left _ _).trans hδHalf,?_⟩
  intro r hr hrδ upper lower t x ht n Ψ C hModel z u l hzNorm hzOuter hξ hActive hRegionIn hRegionOut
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
  have hSel := jacobiPhysicalLeftCircle_selection (a := a) (b := b) (by rw [←hzNorm]; exact hn) (n+1) Ψ hzNorm
  simpa only [sub_zero] using jacobiPhysicalCircle_traces_of_continuous_local ha hb ht n Ψ upper lower
    (c := 0) hr (by simpa only [sub_zero] using hzNorm) hzOuter hActive (by simpa only [sub_zero] using hRegionIn) (by simpa only [sub_zero] using hRegionOut)
    (by simpa only [sub_zero] using hSel.1) (by simpa only [sub_zero] using hSel.2) hP.continuousAt hPdet

/-- On one fixed small right circle the actual static Bessel parametrix
has the ordinary clockwise error jump, uniformly in the finite rank.
No local-model or determinant premise is supplied. -/
theorem exists_jacobiPhysicalRightCircle_traces {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r : ℝ, 0<r → r<δ → ∀ upper lower : Set ℂ,
      ∀ {t : ℝ} (ht : 0≤t) (n : ℕ) (Ψ : ℂ → RHMatrix),
      ∀ {z : ℂ} {u l : Bool}, ‖z-1‖=r → z∈jacobiOuterDomain → jacobiRightCoordinate (n+1) z∈rhDomain →
      ((u=true ∨ l=true) → z.im≠0) →
      (∀ᶠ w in 𝓝[{w : ℂ | ‖w-1‖<r}] z, (w∈upper ↔ u=true) ∧ (w∈lower ↔ l=true)) →
      (∀ᶠ w in 𝓝[{w : ℂ | r<‖w-1‖}] z, (w∈upper ↔ u=true) ∧ (w∈lower ↔ l=true)) →
      ∃ Rminus Rplus : RHMatrix,
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
          (𝓝[{w : ℂ | ‖w-1‖<r}] z) (𝓝 Rminus) ∧
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
          (𝓝[{w : ℂ | r<‖w-1‖}] z) (𝓝 Rplus) ∧
        Rplus=Rminus*(jacobiRightLocalParametrix a b (n+1) z*(jacobiOuterParametrix a b z)⁻¹) := by
  obtain ⟨δA,hδA,hA⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_analyticAt_jacobiRightLocal a hb).and (eventually_det_jacobiRightLocal a hb))
  let δ := min δA (1/2)
  refine ⟨δ,lt_min hδA (by norm_num),min_le_right _ _,?_⟩
  intro r hr hrδ upper lower t ht n Ψ z u l hzNorm hzOuter hξ hActive hRegionIn hRegionOut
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
  have hP := hLocal.1 (n+1) hN hSide hξ
  have hPdet := hLocal.2 (n+1) hN hzOuter hξ.1
  have hSel := jacobiPhysicalRightCircle_selection (a := a) (b := b) hHalf (n+1) Ψ hzNorm
  exact jacobiPhysicalCircle_traces_of_continuous_local ha hb ht n Ψ upper lower
    (c := 1) hr hzNorm hzOuter hActive hRegionIn hRegionOut hSel.1 hSel.2 hP.continuousAt hPdet

end
end PainleveOrthogonalSymplectic
