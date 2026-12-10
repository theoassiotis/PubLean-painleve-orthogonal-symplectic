import PainleveOrthogonalSymplectic.JacobiFiniteErrorMatrix
import PainleveOrthogonalSymplectic.JacobiPhysicalContourChoice
import PainleveOrthogonalSymplectic.RHUniqueness
import PainleveOrthogonalSymplectic.JacobiEndpointEntryProduct
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Local boundedness and sub-pole vertex growth for the actual finite error.
All branch bounds and extension agreements used below are explicit. -/

open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
namespace PainleveOrthogonalSymplectic
set_option backward.isDefEq.respectTransparency false

/-- Two bounded one-sided branches give a bound on their union. -/
theorem isBoundedUnder_norm_nhdsWithin_union {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {A B : Set ℂ} {p : ℂ}
    (hA : IsBoundedUnder (· ≤ ·) (𝓝[A] p) (fun z => ‖f z‖))
    (hB : IsBoundedUnder (· ≤ ·) (𝓝[B] p) (fun z => ‖f z‖)) :
    IsBoundedUnder (· ≤ ·) (𝓝[A ∪ B] p) (fun z => ‖f z‖) := by
  obtain ⟨a,ha⟩ := hA.eventually_le
  obtain ⟨b,hb⟩ := hB.eventually_le
  refine ⟨max a b, ?_⟩
  change ∀ᶠ z in 𝓝[A ∪ B] p, ‖f z‖ ≤ max a b
  rw [nhdsWithin_union, eventually_sup]
  exact ⟨ha.mono fun z hz => hz.trans (le_max_left _ _),
    hb.mono fun z hz => hz.trans (le_max_right _ _)⟩

/-- Actual ordinary model traces imply boundedness at every nonzero point,
including points on any one of the three model rays. -/
theorem ModelRH.isBoundedUnder_norm_nhdsWithin_domain {a x : ℝ}
    {Ψ : ℂ → RHMatrix} {C : RHMatrix} (hM : ModelRH a x Ψ C)
    {p : ℂ} (hp : p ≠ 0) :
    IsBoundedUnder (· ≤ ·) (𝓝[rhDomain] p) (fun z => ‖Ψ z‖) := by
  by_cases hD : p ∈ rhDomain
  · exact (((hM.analytic p hD).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm).isBoundedUnder_le
  · have hj : ∃ j : Fin 3, p ∈ rhRay j := by
      have hn : ¬ ∀ j : Fin 3, p ∉ rhRay j := fun hh => hD ⟨hp,hh⟩
      simpa only [not_forall,not_not] using hn
    obtain ⟨j,hj⟩ := hj
    obtain ⟨m,q,hm,hq,_⟩ := hM.jumps j p hj
    rw [rhDomain_side_union_nhds hj]
    exact isBoundedUnder_norm_nhdsWithin_union hm.norm.isBoundedUnder_le hq.norm.isBoundedUnder_le

/-- The zero extension in the actual model also bounds the literal values
on the rays themselves. -/
theorem ModelRH.isBoundedUnder_norm_nhds {a x : ℝ}
    {Ψ : ℂ → RHMatrix} {C : RHMatrix} (hM : ModelRH a x Ψ C)
    {p : ℂ} (hp : p ≠ 0) :
    IsBoundedUnder (· ≤ ·) (𝓝 p) (fun z => ‖Ψ z‖) := by
  have hD := hM.isBoundedUnder_norm_nhdsWithin_domain hp
  have hZ : IsBoundedUnder (· ≤ ·) (𝓝[rhDomainᶜ] p) (fun z => ‖Ψ z‖) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ z in 𝓝[rhDomainᶜ] p, ‖Ψ z‖ ≤ 0
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hM.extension z hz, norm_zero]
  have h := isBoundedUnder_norm_nhdsWithin_union hD hZ
  simpa only [union_compl_self,nhdsWithin_univ] using h

/-- A local norm bound gives the exact sub-pole condition used in finite
contour removal, in any complex normed target. -/
theorem tendsto_sub_smul_zero_of_isBoundedUnder_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {D : Set ℂ} {p : ℂ}
    (hB : IsBoundedUnder (· ≤ ·) (𝓝[D] p) (fun z => ‖f z‖)) :
    Tendsto (fun z => (z-p) • f z) (𝓝[D] p) (𝓝 0) := by
  have hZ : Tendsto (fun z : ℂ => z-p) (𝓝[D] p) (𝓝 0) := by
    simpa only [sub_self] using
      (show ContinuousAt (fun z : ℂ => z-p) p from
        continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  exact hZ.zero_smul_isBoundedUnder_le hB

private theorem norm_adjugate_le_two (A : RHMatrix) : ‖A.adjugate‖ ≤ 2*‖A‖ := by
  have h : ∀ i j, ‖A.adjugate i j‖ ≤ ‖A‖ := by
    intro i j
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · simpa using norm_rhEntry_le A 1 1
    · simpa using norm_rhEntry_le A 0 1
    · simpa using norm_rhEntry_le A 1 0
    · simpa using norm_rhEntry_le A 0 0
  rw [Matrix.linfty_opNorm_def]
  change ((↑(Finset.univ.sup (fun i => ∑ j, ‖A.adjugate i j‖₊)) : ℝ)) ≤ ((↑(2*‖A‖₊) : ℝ))
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  calc
    (∑ j : Fin 2, ‖A.adjugate i j‖₊) ≤ ∑ _j : Fin 2, ‖A‖₊ :=
      Finset.sum_le_sum fun j _ => NNReal.coe_le_coe.mp (h i j)
    _ = _ := by simp [two_mul]

/-- On any branch where the local matrix has determinant one, its inverse
inherits its norm bound. A zero extension is also allowed. -/
theorem isBoundedUnder_norm_matrix_inv_of_det_one_or_zero
    {ι : Type*} {l : Filter ι} {P : ι → RHMatrix}
    (hP : IsBoundedUnder (· ≤ ·) l (fun z => ‖P z‖))
    (hDet : ∀ᶠ z in l, (P z).det=1 ∨ P z=0) :
    IsBoundedUnder (· ≤ ·) l (fun z => ‖(P z)⁻¹‖) := by
  obtain ⟨B,hB⟩ := hP.eventually_le
  refine ⟨2*max B 0, ?_⟩
  change ∀ᶠ z in l, ‖(P z)⁻¹‖ ≤ 2*max B 0
  filter_upwards [hB,hDet] with z hz hd
  rcases hd with hd | hd
  · have he : (P z)⁻¹=(P z).adjugate := by simp [Matrix.inv_def,hd]
    rw [he]
    exact (norm_adjugate_le_two _).trans (by gcongr; exact hz.trans (le_max_left _ _))
  · simp only [hd,Matrix.inv_zero,norm_zero]
    positivity

/-- A finite selection among three bounded inverse parametrices is bounded;
this applies directly to the literal disk selection in (68). -/
theorem isBoundedUnder_norm_jacobiFiniteErrorParametrix_inv
    {a b r : ℝ} (N : ℕ) (Ψ : ℂ → RHMatrix) {l : Filter ℂ}
    (hL : IsBoundedUnder (· ≤ ·) l (fun z => ‖(jacobiLocalParametrix N a b Ψ z)⁻¹‖))
    (hR : IsBoundedUnder (· ≤ ·) l (fun z => ‖(jacobiRightLocalParametrix a b N z)⁻¹‖))
    (hO : IsBoundedUnder (· ≤ ·) l (fun z => ‖(jacobiOuterParametrix a b z)⁻¹‖)) :
    IsBoundedUnder (· ≤ ·) l
      (fun z => ‖(jacobiFiniteErrorParametrix a b r N Ψ z)⁻¹‖) := by
  obtain ⟨L,hL⟩ := hL.eventually_le
  obtain ⟨R,hR⟩ := hR.eventually_le
  obtain ⟨O,hO⟩ := hO.eventually_le
  refine ⟨max L (max R O), ?_⟩
  change ∀ᶠ z in l, ‖(jacobiFiniteErrorParametrix a b r N Ψ z)⁻¹‖ ≤ max L (max R O)
  filter_upwards [hL,hR,hO] with z hzL hzR hzO
  unfold jacobiFiniteErrorParametrix
  split_ifs
  · exact hzL.trans (le_max_left _ _)
  · exact hzR.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact hzO.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Actual finite error sub-pole growth from explicit bounded opened-matrix
and inverse-parametrix branches. No RH existence or Cauchy estimate is assumed. -/
theorem jacobiFiniteErrorMatrix_sub_smul_tendsto_zero_of_branch_bounds
    {a b t r : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    (Ψ : ℂ → RHMatrix) (upper lower D : Set ℂ) (p : ℂ)
    (hS : IsBoundedUnder (· ≤ ·) (𝓝[D] p)
      (fun z => ‖jacobiLensS ha hb ht n upper lower z‖))
    (hP : IsBoundedUnder (· ≤ ·) (𝓝[D] p)
      (fun z => ‖(jacobiFiniteErrorParametrix a b r (n+1) Ψ z)⁻¹‖)) :
    Tendsto (fun z => (z-p) • jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower z)
      (𝓝[D] p) (𝓝 0) := by
  apply tendsto_sub_smul_zero_of_isBoundedUnder_norm
  obtain ⟨S,hS⟩ := hS.eventually_le
  obtain ⟨P,hP⟩ := hP.eventually_le
  refine ⟨max S 0 * max P 0, ?_⟩
  change ∀ᶠ z in 𝓝[D] p, ‖jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower z‖ ≤ max S 0 * max P 0
  filter_upwards [hS,hP] with z hzS hzP
  exact (norm_mul_le _ _).trans (mul_le_mul
    (hzS.trans (le_max_left _ _)) (hzP.trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _))


/-- Products preserve local norm bounds. -/
theorem isBoundedUnder_norm_matrix_mul {ι : Type*} {l : Filter ι}
    {A B : ι → RHMatrix}
    (hA : IsBoundedUnder (· ≤ ·) l (fun z => ‖A z‖))
    (hB : IsBoundedUnder (· ≤ ·) l (fun z => ‖B z‖)) :
    IsBoundedUnder (· ≤ ·) l (fun z => ‖A z * B z‖) := by
  obtain ⟨a,ha⟩ := hA.eventually_le
  obtain ⟨b,hb⟩ := hB.eventually_le
  refine isBoundedUnder_of_eventually_le (a := max a 0 * max b 0) ?_
  filter_upwards [ha,hb] with z hza hzb
  exact (norm_mul_le _ _).trans (mul_le_mul
    (hza.trans (le_max_left _ _)) (hzb.trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _))

open private analyticAt_jacobiLensWeight continuous_rhLower
  from PainleveOrthogonalSymplectic.JacobiLensOpening

/-- All three literal lens branches are bounded at any nonreal point;
no geometric membership or regularity of the lens sets is needed. -/
theorem isBoundedUnder_norm_jacobiLensS_nonreal
    {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    (upper lower : Set ℂ) {p : ℂ} (hp : p.im ≠ 0) :
    IsBoundedUnder (· ≤ ·) (𝓝 p)
      (fun z => ‖jacobiLensS ha hb ht n upper lower z‖) := by
  have hD : p ∈ jacobiOuterDomain := Or.inl hp
  have hT := (analyticOnNhd_jacobiLensT ha hb ht n p hD).continuousAt
  have hd : ContinuousAt (jacobiLensDecay (n+1) a b) p := by
    exact (((analyticOnNhd_jacobiLensPhase p hD).continuousAt.pow _).inv₀
      (pow_ne_zero _ (jacobiLensPhase_ne_zero hD))).div
      (analyticAt_jacobiLensWeight a b (Or.inr hp)
        (Or.inr (by simpa using neg_ne_zero.mpr hp))).continuousAt
      (jacobiLensWeight_ne_zero a b hD)
  have hPlus := hT.mul (continuous_rhLower.continuousAt.comp hd)
  have hMinus := hT.mul (continuous_rhLower.continuousAt.comp hd.neg)
  obtain ⟨A,hA⟩ := hT.tendsto.norm.isBoundedUnder_le.eventually_le
  obtain ⟨B,hB⟩ := hPlus.tendsto.norm.isBoundedUnder_le.eventually_le
  obtain ⟨C,hC⟩ := hMinus.tendsto.norm.isBoundedUnder_le.eventually_le
  refine isBoundedUnder_of_eventually_le (a := max A (max B C)) ?_
  filter_upwards [hA,hB,hC] with z hzA hzB hzC
  unfold jacobiLensS
  split_ifs
  · exact hzC.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact hzB.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact hzA.trans (le_max_left _ _)

/-- The actual left local parametrix is bounded at a nonreal point whenever
its analytic prefactor and coordinate are defined there and the coordinate
is nonzero. This includes pullbacks of model-ray points. -/
theorem isBoundedUnder_norm_jacobiLocalParametrix_nonreal
    {a x : ℝ} (b : ℝ) (N : ℕ) {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (hM : ModelRH a x Ψ C) {p : ℂ} (hp : p.im ≠ 0)
    (hE : ContinuousAt (jacobiLocalAnalyticPrefactor N a b) p)
    (hCoord : ContinuousAt (jacobiLocalCoordinate N) p)
    (hξ : jacobiLocalCoordinate N p ≠ 0) :
    IsBoundedUnder (· ≤ ·) (𝓝 p)
      (fun z => ‖jacobiLocalParametrix N a b Ψ z‖) := by
  have hModel := hCoord.tendsto.isBoundedUnder_comp (hM.isBoundedUnder_norm_nhds hξ)
  have hGauge := (analyticAt_jacobiLocalPhysicalGauge N a b hp).continuousAt.tendsto.norm.isBoundedUnder_le
  exact isBoundedUnder_norm_matrix_mul
    (isBoundedUnder_norm_matrix_mul hE.tendsto.norm.isBoundedUnder_le hModel) hGauge

/-- An actual left inverse bound, with the prefactor determinant premise
stated locally. The model's zero extension handles all excluded rays. -/
theorem isBoundedUnder_norm_jacobiLocalParametrix_inv_nonreal
    {a x : ℝ} (b : ℝ) (N : ℕ) {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (hM : ModelRH a x Ψ C) {p : ℂ} (hp : p.im ≠ 0)
    (hE : ContinuousAt (jacobiLocalAnalyticPrefactor N a b) p)
    (hDet : ∀ᶠ z in 𝓝 p, (jacobiLocalAnalyticPrefactor N a b z).det=1)
    (hCoord : ContinuousAt (jacobiLocalCoordinate N) p)
    (hξ : jacobiLocalCoordinate N p ≠ 0) :
    IsBoundedUnder (· ≤ ·) (𝓝 p)
      (fun z => ‖(jacobiLocalParametrix N a b Ψ z)⁻¹‖) := by
  apply isBoundedUnder_norm_matrix_inv_of_det_one_or_zero
    (isBoundedUnder_norm_jacobiLocalParametrix_nonreal b N hM hp hE hCoord hξ)
  filter_upwards [hDet,continuous_im.continuousAt.eventually_ne hp] with z hz hzi
  by_cases hD : jacobiLocalCoordinate N z ∈ rhDomain
  · left
    have hz0 : z ≠ 0 := fun h => hzi (by simp [h])
    have hz1 : z ≠ 1 := fun h => hzi (by simp [h])
    simp only [jacobiLocalParametrix,Matrix.det_mul,hz,hM.det_eq_one hD,
      det_jacobiLocalPhysicalGauge N a b hz0 hz1,one_mul]
  · right
    simp only [jacobiLocalParametrix,hM.extension _ hD,mul_zero,zero_mul]

/-- Dense-domain branch bounds pass to a continuous glued representative.
Continuity is required only on the open set where the representative is used. -/
theorem isBoundedUnder_norm_of_dense_agreement
    {E : Type*} [NormedAddCommGroup E] {f F : ℂ → E} {D U : Set ℂ} {p : ℂ}
    (hD : Dense D) (hU : IsOpen U) (hF : ContinuousOn F U)
    (hEq : EqOn F f (U ∩ D))
    (hB : IsBoundedUnder (· ≤ ·) (𝓝[D] p) (fun z => ‖f z‖)) :
    IsBoundedUnder (· ≤ ·) (𝓝[U] p) (fun z => ‖F z‖) := by
  obtain ⟨B,hB⟩ := hB.eventually_le
  rw [eventually_nhdsWithin_iff] at hB
  obtain ⟨ε,hε,hBound⟩ := Metric.eventually_nhds_iff.mp hB
  refine isBoundedUnder_of_eventually_le (a := B) ?_
  filter_upwards [show ∀ᶠ z in 𝓝[U] p, z ∈ Metric.ball p ε from nhdsWithin_le_nhds (Metric.ball_mem_nhds p hε),
    self_mem_nhdsWithin] with z hz hzU
  have hNear : ∀ᶠ w in 𝓝 z, dist w p < ε ∧ w ∈ U :=
    ((isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter hU).mem_nhds ⟨hz,hzU⟩
  haveI : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hD z)
  apply le_of_tendsto (x := 𝓝[D] z) ((hF.continuousAt (hU.mem_nhds hzU)).tendsto.norm.mono_left nhdsWithin_le_nhds)
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hwD
  rw [hEq ⟨hw.2,hwD⟩]
  exact hBound hw.1 hwD

/-- The bounded dense-branch criterion supplies the exact removal limit
for any continuous glued physical error representative. -/
theorem tendsto_sub_smul_zero_of_dense_bounded_branches
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f F : ℂ → E} {D U : Set ℂ} {p : ℂ}
    (hD : Dense D) (hU : IsOpen U) (hF : ContinuousOn F U)
    (hEq : EqOn F f (U ∩ D))
    (hB : IsBoundedUnder (· ≤ ·) (𝓝[D] p) (fun z => ‖f z‖)) :
    Tendsto (fun z => (z-p) • F z) (𝓝[U] p) (𝓝 0) :=
  tendsto_sub_smul_zero_of_isBoundedUnder_norm
    (isBoundedUnder_norm_of_dense_agreement hD hU hF hEq hB)

end PainleveOrthogonalSymplectic
