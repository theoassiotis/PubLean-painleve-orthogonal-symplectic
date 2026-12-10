import PainleveOrthogonalSymplectic.JacobiPhysicalVertexGrowth

/-! The opened FIK matrix is locally bounded even when approached through
both sides of the physical interval. The modulus of the lens weights is
continuous away from the endpoints. -/

open Complex Filter Metric Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

open private continuous_rhLower from PainleveOrthogonalSymplectic.JacobiLensOpening

private theorem isBoundedUnder_norm_jacobiLensDecay_outer (N : ℕ) (a b : ℝ)
    {p : ℂ} (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) :
    IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] p)
      (fun z => ‖jacobiLensDecay N a b z‖) := by
  let W (z : ℂ) := ‖z‖^a * ‖1-z‖^b
  have hw₀ : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp₀
  have hw₁ : ‖(1:ℂ)-p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp₁.symm)
  have hW : ContinuousAt W p :=
    (continuousAt_id.norm.rpow_const (Or.inl hw₀)).mul
      ((continuousAt_const.sub continuousAt_id).norm.rpow_const (Or.inl hw₁))
  have hPos : 0 < W p := mul_pos
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp₀) _)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp₁.symm)) _)
  obtain ⟨K,hK⟩ := (hW.inv₀ hPos.ne').tendsto.isBoundedUnder_le.eventually_le
  refine isBoundedUnder_of_eventually_le (a := K) ?_
  filter_upwards [hK.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzo
  have hPhase : ‖(jacobiLensPhase z ^ (2*N))⁻¹‖ ≤ 1 := by
    rw [norm_inv,norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_lt_norm_jacobiLensPhase hzo).le)
  rw [jacobiLensDecay,norm_div]
  calc
    _ ≤ 1 / ‖jacobiLensWeight a b z‖ := div_le_div_of_nonneg_right hPhase (norm_nonneg _)
    _ = (W z)⁻¹ := by rw [jacobiLensWeight,norm_mul,Complex.norm_cpow_real,Complex.norm_cpow_real,one_div]
    _ ≤ K := hz

private theorem isBoundedUnder_norm_jacobiLensT_real
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    {p : ℂ} (hp : p.im = 0) (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) :
    IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] p)
      (fun z => ‖jacobiLensT ha hb ht n z‖) := by
  by_cases hOuter : p ∈ jacobiOuterDomain
  · exact (analyticOnNhd_jacobiLensT ha hb ht n p hOuter).continuousAt.tendsto.norm
      |>.isBoundedUnder_le.mono nhdsWithin_le_nhds
  have he : p = (p.re : ℂ) := Complex.ext rfl (by simpa using hp)
  have hx : p.re ∈ Ioo (0:ℝ) 1 := by
    refine ⟨?_,?_⟩
    · by_contra h
      rcases eq_or_lt_of_le (le_of_not_gt h) with h'|h'
      · exact hp₀ (by simpa only [h',ofReal_zero] using he)
      · exact hOuter (Or.inr (Or.inl h'))
    · by_contra h
      rcases eq_or_lt_of_le (le_of_not_gt h) with h'|h'
      · exact hp₁ (by simpa only [←h',ofReal_one] using he)
      · exact hOuter (Or.inr (Or.inr h'))
  obtain ⟨U,L,hU,hL,_⟩ := jacobiLensT_trace_jump ha hb ht n hx
  have hB := isBoundedUnder_norm_nhdsWithin_union hU.norm.isBoundedUnder_le hL.norm.isBoundedUnder_le
  obtain ⟨K,hK⟩ := hB.eventually_le
  rw [← he,eventually_nhdsWithin_iff] at hK
  have hNear : ∀ᶠ z in 𝓝 p, 0 < z.re ∧ z.re < 1 :=
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)).mem_nhds hx
  refine isBoundedUnder_of_eventually_le (a := K) ?_
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,hK.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hKz hO
  rcases hO with hO|hO
  · rcases lt_or_gt_of_ne hO with h|h
    · exact hKz (Or.inr h)
    · exact hKz (Or.inl h)
  · exact (hO.elim (fun h => h.not_gt hz.1) (fun h => h.not_gt hz.2)).elim

theorem isBoundedUnder_norm_jacobiLensS_real
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (upper lower : Set ℂ) {p : ℂ} (hp : p.im = 0) (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) :
    IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] p)
      (fun z => ‖jacobiLensS ha hb ht n upper lower z‖) := by
  obtain ⟨B,hB⟩ := (isBoundedUnder_norm_jacobiLensDecay_outer (n+1) a b hp₀ hp₁).eventually_le
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) B).exists_bound_of_continuousOn
    continuous_rhLower.continuousOn
  have hLower : IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] p)
      (fun z => ‖rhLower (jacobiLensDecay (n+1) a b z)‖) := by
    apply isBoundedUnder_of_eventually_le (a := K)
    filter_upwards [hB] with z hz
    exact hK _ (by simpa only [mem_closedBall,dist_zero_right] using hz)
  have hNeg : IsBoundedUnder (· ≤ ·) (𝓝[jacobiOuterDomain] p)
      (fun z => ‖rhLower (-jacobiLensDecay (n+1) a b z)‖) := by
    apply isBoundedUnder_of_eventually_le (a := K)
    filter_upwards [hB] with z hz
    exact hK _ (by simpa only [mem_closedBall,dist_zero_right,norm_neg] using hz)
  have hT := isBoundedUnder_norm_jacobiLensT_real ha hb ht n hp hp₀ hp₁
  obtain ⟨A,hA⟩ := hT.eventually_le
  obtain ⟨L,hL⟩ := (isBoundedUnder_norm_matrix_mul hT hLower).eventually_le
  obtain ⟨U,hU⟩ := (isBoundedUnder_norm_matrix_mul hT hNeg).eventually_le
  refine isBoundedUnder_of_eventually_le (a := max U (max L A)) ?_
  filter_upwards [hA,hL,hU] with z hzA hzL hzU
  unfold jacobiLensS
  split_ifs
  · exact hzU.trans (le_max_left _ _)
  · exact hzL.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact hzA.trans ((le_max_right _ _).trans (le_max_right _ _))

end PainleveOrthogonalSymplectic
