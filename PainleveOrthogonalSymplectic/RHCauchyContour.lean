module

public import PainleveOrthogonalSymplectic.RHCauchyCrossRay
public import PainleveOrthogonalSymplectic.RHCauchySameRay

/-! Scalar Cauchy integrals and boundary operators on the inward-oriented model rays. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic
noncomputable section

/-- The scalar contour space with the supremum of the three radial (L^2) norms. -/
abbrev RHContourL2 := Fin 3 → PositiveRayL2

private def onEachRay (T : PositiveRayL2 →L[ℂ] PositiveRayL2) :
    RHContourL2 →L[ℂ] RHContourL2 :=
  ContinuousLinearMap.pi fun j => T.comp (ContinuousLinearMap.proj j)

private theorem norm_onEachRay_le (T : PositiveRayL2 →L[ℂ] PositiveRayL2)
    {C : ℝ} (hC : 0 ≤ C) (hT : ‖T‖ ≤ C) : ‖onEachRay T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg f))).mpr fun j => ?_
  change ‖T (f j)‖ ≤ C * ‖f‖
  exact (T.le_of_opNorm_le hT (f j)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm f j) hC)

/-- The nonsingular part on the same scalar contour space as the diagonal blocks. -/
def rhContourOffDiagonal : RHContourL2 →L[ℂ] RHContourL2 :=
  rhOffDiagonalCauchyOperator

/-- The positive Cauchy boundary operator on the three inward-oriented rays. -/
@[no_expose] def rhContourCauchyPlus : RHContourL2 →L[ℂ] RHContourL2 :=
  onEachRay (positiveRayCauchyPlus false) + rhContourOffDiagonal

/-- The negative Cauchy boundary operator on the three inward-oriented rays. -/
@[no_expose] def rhContourCauchyMinus : RHContourL2 →L[ℂ] RHContourL2 :=
  onEachRay (positiveRayCauchyMinus false) + rhContourOffDiagonal

theorem rhContourCauchyPlus_apply (f : RHContourL2) (j : Fin 3) :
    rhContourCauchyPlus f j = positiveRayCauchyPlus false (f j) + rhContourOffDiagonal f j := by
  simp [rhContourCauchyPlus, onEachRay]

theorem rhContourCauchyMinus_apply (f : RHContourL2) (j : Fin 3) :
    rhContourCauchyMinus f j = positiveRayCauchyMinus false (f j) + rhContourOffDiagonal f j := by
  simp [rhContourCauchyMinus, onEachRay]

theorem norm_rhContourCauchyPlus_le : ‖rhContourCauchyPlus‖ ≤ 1 + 8 / Real.pi :=
  (norm_add_le _ _).trans (add_le_add
    (norm_onEachRay_le _ zero_le_one (norm_positiveRayCauchyPlus_le false))
    (norm_rhOffDiagonalCauchyOperator_le (E := ℂ)))

theorem norm_rhContourCauchyMinus_le : ‖rhContourCauchyMinus‖ ≤ 1 + 8 / Real.pi :=
  (norm_add_le _ _).trans (add_le_add
    (norm_onEachRay_le _ zero_le_one (norm_positiveRayCauchyMinus_le false))
    (norm_rhOffDiagonalCauchyOperator_le (E := ℂ)))

/-- The exact Plemelj identity on the model contour. The common off-diagonal
operator cancels and the same-ray jump is the density on each ray. -/
theorem rhContourCauchyPlus_sub_rhContourCauchyMinus :
    rhContourCauchyPlus - rhContourCauchyMinus = ContinuousLinearMap.id ℂ RHContourL2 := by
  ext1 f
  funext j
  have h : positiveRayCauchyPlus false (f j) - positiveRayCauchyMinus false (f j) = f j :=
    DFunLike.congr_fun (positiveRayCauchyPlus_sub_positiveRayCauchyMinus false) (f j)
  simp only [sub_apply, ContinuousLinearMap.id_apply, Pi.sub_apply,
    rhContourCauchyPlus_apply, rhContourCauchyMinus_apply, add_sub_add_right_eq_sub, h]

/-- The physical inward Cauchy integral, as a sum over the radial parametrizations. -/
def rhContourCauchyIntegral (f : RHContourL2) (z : ℂ) : ℂ :=
  ∑ i : Fin 3, positiveRayCauchyIntegral false (rhRayDir i) (f i) z

/-- With target on ray `j`, the physical `i`th contribution has exactly the
source/target order and inward sign of the cross-ray Schur kernel. -/
theorem positiveRayCauchyIntegral_eq_rhCrossRayIntegral (i j : Fin 3) (f : PositiveRayL2) (r : ℝ) :
    positiveRayCauchyIntegral false (rhRayDir i) f ((r : ℂ) * rhRayDir j) =
      rhCrossRayIntegral i j f r := by
  simp only [positiveRayCauchyIntegral, Bool.false_eq_true, ite_false, neg_one_mul, ← integral_neg,
    rhCrossRayIntegral, rhPositiveRayMeasure]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    simp only [rhCrossRayCauchyKernel, smul_eq_mul, neg_mul,
      mul_comm (rhRayDir i) (s : ℂ), div_eq_mul_inv]
    ring

/-- Each off-diagonal term is absolutely integrable at every positive target radius. -/
theorem integrable_rhContourCauchyCrossTerm {i j : Fin 3} (hij : i ≠ j)
    (f : RHContourL2) {r : ℝ} (hr : 0 < r) :
    Integrable (fun s => rhCrossRayCauchyKernel i j r s * f i s) rhPositiveRayMeasure := by
  simpa only [smul_eq_mul] using integrable_rhCrossRayIntegrand hij hr (Lp.memLp (f i))

theorem rhContourCauchyIntegral_eq_add_offDiagonal (f : RHContourL2) (j : Fin 3) (z : ℂ) :
    rhContourCauchyIntegral f z =
      positiveRayCauchyIntegral false (rhRayDir j) (f j) z +
        ∑ i ∈ Finset.univ.erase j, positiveRayCauchyIntegral false (rhRayDir i) (f i) z := by
  unfold rhContourCauchyIntegral
  rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ j)]

/-- The off-diagonal operator on each target ray equals the sum of the two
actual nonsingular Cauchy integrals almost everywhere in the radial variable. -/
theorem coeFn_rhContourOffDiagonal_eq_integral (f : RHContourL2) (j : Fin 3) :
    (rhContourOffDiagonal f j : ℝ → ℂ) =ᵐ[rhPositiveRayMeasure]
      fun r => ∑ i ∈ Finset.univ.erase j,
        positiveRayCauchyIntegral false (rhRayDir i) (f i) ((r : ℂ) * rhRayDir j) := by
  let g : Fin 3 → Lp ℂ 2 rhPositiveRayMeasure := f
  change (rhOffDiagonalCauchyOperator (E := ℂ) g j : ℝ → ℂ) =ᵐ[_] _
  rw [rhOffDiagonalCauchyOperator_apply]
  let S : Finset (Fin 3) := Finset.univ.erase j
  let T (i : Fin 3) : Lp ℂ 2 rhPositiveRayMeasure :=
    if hij : i ≠ j then rhCrossRayCauchyOperator hij (g i) else 0
  refine (Lp.coeFn_fun_finsetSum S T).trans ?_
  have h (i : Fin 3) (hi : i ∈ S) :
      (T i : ℝ → ℂ) =ᵐ[rhPositiveRayMeasure]
        fun r => positiveRayCauchyIntegral false (rhRayDir i) (f i) ((r : ℂ) * rhRayDir j) := by
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    change (⇑(if hij' : i ≠ j then rhCrossRayCauchyOperator hij' (g i) else 0) : ℝ → ℂ) =ᵐ[_] _
    rw [dite_eq_left hij]
    refine (coeFn_rhCrossRayCauchyOperator hij (f i)).trans ?_
    exact Eventually.of_forall fun r => (positiveRayCauchyIntegral_eq_rhCrossRayIntegral i j (f i) r).symm
  filter_upwards [S.eventually_all.mpr h] with r hr
  exact Finset.sum_congr rfl hr

private theorem rhRayDir_ne_zero (j : Fin 3) : rhRayDir j ≠ 0 := by
  simp [← norm_pos_iff, norm_rhRayDir]

private theorem mem_rhRay_of_mem_closed_parametrization {z : ℂ} {i : Fin 3} (hz : z ≠ 0)
    (h : z ∈ Set.range (fun s : Ici (0 : ℝ) => rhRayDir i * (s.1 : ℂ))) : z ∈ rhRay i := by
  obtain ⟨⟨s, hs⟩, rfl⟩ := h
  have hs₀ : s ≠ 0 := by
    intro he
    exact hz (by simp [he])
  exact ⟨s, lt_of_le_of_ne hs (Ne.symm hs₀), mul_comm _ _⟩

/-- The physical sum is holomorphic on the complement of the closed model contour. -/
theorem analyticOnNhd_rhContourCauchyIntegral (f : RHContourL2) :
    AnalyticOnNhd ℂ (rhContourCauchyIntegral f) rhDomain := by
  unfold rhContourCauchyIntegral
  refine Finset.analyticOnNhd_fun_sum _ fun i _ z hz => ?_
  refine analyticOnNhd_positiveRayCauchyIntegral false (rhRayDir_ne_zero i) (f i) z ?_
  exact fun hi => hz.2 i (mem_rhRay_of_mem_closed_parametrization hz.1 hi)

/-- Every off-diagonal term is holomorphic across the interior of its target ray. -/
theorem analyticAt_rhContourCauchyCrossTerm {i j : Fin 3} (hij : i ≠ j)
    (f : RHContourL2) {r : ℝ} (hr : 0 < r) :
    AnalyticAt ℂ (positiveRayCauchyIntegral false (rhRayDir i) (f i)) ((r : ℂ) * rhRayDir j) := by
  have hz : (r : ℂ) * rhRayDir j ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (rhRayDir_ne_zero j)
  refine analyticOnNhd_positiveRayCauchyIntegral false (rhRayDir_ne_zero i) (f i) _ ?_
  intro hi
  exact Set.disjoint_left.mp (rhRay_disjoint hij)
    (mem_rhRay_of_mem_closed_parametrization hz hi) ⟨r, hr, rfl⟩

/-- Normal displacement from a target ray, with positive heights on the left
of the inward orientation. -/
def rhContourTransversePoint (j : Fin 3) (y r : ℝ) : ℂ :=
  rhRayDir j * ((r : ℂ) + (rayCauchyTransverseHeight false y : ℂ) * Complex.I)

@[simp] theorem rhContourTransversePoint_zero (j : Fin 3) (r : ℝ) :
    rhContourTransversePoint j 0 r = (r : ℂ) * rhRayDir j := by
  simp [rhContourTransversePoint, rayCauchyTransverseHeight, mul_comm]

private theorem norm_rhContourTransversePoint_sub (j : Fin 3) (y r : ℝ) :
    ‖rhContourTransversePoint j y r - (r : ℂ) * rhRayDir j‖ = |y| := by
  rw [show rhContourTransversePoint j y r - (r : ℂ) * rhRayDir j =
      rhRayDir j * ((-y : ℝ) : ℂ) * Complex.I by
    simp only [rhContourTransversePoint, rayCauchyTransverseHeight, Bool.false_eq_true, ite_false]
    ring]
  simp [norm_rhRayDir, Complex.norm_real, Real.norm_eq_abs]

private theorem rhContourTransversePoint_off_other_ray {i j : Fin 3} (hij : i ≠ j)
    {u y r : ℝ} (hu : 0 < u) (hr : u ≤ r) (hy : |y| ≤ u / 4) :
    rhContourTransversePoint j y r ∉ Set.range
      (fun s : Ici (0 : ℝ) => rhRayDir i * (s.1 : ℂ)) := by
  rintro ⟨⟨s, hs⟩, he⟩
  have hsep := rhCrossRaySeparation_le i j hs (hu.le.trans hr)
  have hs₀ : 0 ≤ s := hs
  have he' : (s : ℂ) * rhRayDir i = rhContourTransversePoint j y r := by
    simpa only [mul_comm (rhRayDir i) (s : ℂ)] using he
  rw [he', norm_rhContourTransversePoint_sub] at hsep
  have h := mul_le_mul (one_half_le_rhCrossRaySeparation hij)
    (hr.trans (le_add_of_nonneg_left hs₀)) hu.le (rhCrossRaySeparation_pos hij).le
  linarith

/-- The off-diagonal sum, viewed as a physical function in a neighborhood of
an interior point of the target ray. -/
def rhContourOffDiagonalIntegral (f : RHContourL2) (j : Fin 3) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.univ.erase j, positiveRayCauchyIntegral false (rhRayDir i) (f i) z

private theorem analyticAt_rhContourOffDiagonalIntegral_on_strip (f : RHContourL2) (j : Fin 3)
    {u y r : ℝ} (hu : 0 < u) (hr : u ≤ r) (hy : |y| ≤ u / 4) :
    AnalyticAt ℂ (rhContourOffDiagonalIntegral f j) (rhContourTransversePoint j y r) := by
  have h : AnalyticOnNhd ℂ (rhContourOffDiagonalIntegral f j)
      {rhContourTransversePoint j y r} := by
    unfold rhContourOffDiagonalIntegral
    refine Finset.analyticOnNhd_fun_sum _ fun i hi z hz => ?_
    rw [mem_singleton_iff.mp hz]
    exact analyticOnNhd_positiveRayCauchyIntegral false (rhRayDir_ne_zero i) (f i) _
      (rhContourTransversePoint_off_other_ray (Finset.ne_of_mem_erase hi) hu hr hy)
  exact h _ (mem_singleton _)

/-- Radial L² on a compact interior window of a ray. -/
abbrev RHCauchyWindowL2 (u v : ℝ) := Lp ℂ 2 (rhPositiveRayMeasure.restrict (Icc u v))

/-- The usual restriction of radial L² to a compact window. -/
def restrictRHCauchyWindow (u v : ℝ) : PositiveRayL2 →L[ℂ] RHCauchyWindowL2 u v :=
  LpToLpRestrictCLM ℝ ℂ ℂ rhPositiveRayMeasure 2 (Icc u v)

private theorem isFiniteMeasure_rhCauchyWindow {u v : ℝ} (hu : 0 < u) :
    IsFiniteMeasure (rhPositiveRayMeasure.restrict (Icc u v)) := by
  have hsub : Icc u v ⊆ Ioi 0 := fun _ hr => hu.trans_le hr.1
  refine ⟨?_⟩
  rw [rhPositiveRayMeasure, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr hsub, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private theorem continuous_rhContourTransversePoint_prod (j : Fin 3) :
    Continuous (fun p : ℝ × ℝ => rhContourTransversePoint j p.1 p.2) := by
  simp only [rhContourTransversePoint, rayCauchyTransverseHeight, Bool.false_eq_true, ite_false]
  fun_prop

private theorem continuousOn_rhContourOffDiagonalIntegral_strip (f : RHContourL2) (j : Fin 3)
    {u v : ℝ} (hu : 0 < u) :
    ContinuousOn (fun p : ℝ × ℝ => rhContourOffDiagonalIntegral f j
      (rhContourTransversePoint j p.1 p.2)) (Icc (-(u / 4)) (u / 4) ×ˢ Icc u v) := by
  intro p hp
  have hc := analyticAt_rhContourOffDiagonalIntegral_on_strip f j hu hp.2.1 (abs_le.mpr hp.1)
  have hpoint : ContinuousAt (fun p : ℝ × ℝ => rhContourTransversePoint j p.1 p.2) p :=
    (continuous_rhContourTransversePoint_prod j).continuousAt
  exact (ContinuousAt.comp' (x := p) (f := fun p : ℝ × ℝ => rhContourTransversePoint j p.1 p.2)
    (g := rhContourOffDiagonalIntegral f j) hc.continuousAt hpoint).continuousWithinAt

private theorem continuous_rhContourTransversePoint_height (j : Fin 3) (r : ℝ) :
    Continuous (fun y => rhContourTransversePoint j y r) := by
  simp only [rhContourTransversePoint, rayCauchyTransverseHeight, Bool.false_eq_true, ite_false]
  fun_prop

private theorem continuous_rhContourTransversePoint_radius (j : Fin 3) (y : ℝ) :
    Continuous (rhContourTransversePoint j y) := by
  change Continuous (fun r : ℝ =>
    rhRayDir j * ((r : ℂ) + (rayCauchyTransverseHeight false y : ℂ) * Complex.I))
  fun_prop

private theorem norm_sq_rhCauchyWindow_eq_integral {u v : ℝ} (f : RHCauchyWindowL2 u v) :
    ‖f‖ ^ 2 = ∫ r, ‖f r‖ ^ 2 ∂rhPositiveRayMeasure.restrict (Icc u v) := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) f f
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  change ((‖f‖ : ℝ) : ℂ) ^ 2 =
    ∫ r, ((‖f r‖ : ℝ) : ℂ) ^ 2 ∂rhPositiveRayMeasure.restrict (Icc u v) at h
  simp only [← Complex.ofReal_pow, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

private theorem eventually_abs_le_quarter {u : ℝ} (hu : 0 < u) :
    ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), |y| ≤ u / 4 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < u / 4 by positivity)] with y hy
  have h : |y| < u / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
  exact h.le

private theorem exists_rhContourOffDiagonalWindow (f : RHContourL2) (j : Fin 3)
    {u v : ℝ} (hu : 0 < u) :
    ∃ G : ℝ → RHCauchyWindowL2 u v,
      (∀ᶠ y in 𝓝 (0 : ℝ), (G y : ℝ → ℂ) =ᵐ[rhPositiveRayMeasure.restrict (Icc u v)]
        fun r => rhContourOffDiagonalIntegral f j (rhContourTransversePoint j y r)) ∧
      Tendsto G (𝓝 (0 : ℝ)) (𝓝 (restrictRHCauchyWindow u v (rhContourOffDiagonal f j))) := by
  let μ := rhPositiveRayMeasure.restrict (Icc u v)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_rhCauchyWindow hu
  let off (y r : ℝ) : ℂ := if |y| ≤ u / 4 then
    rhContourOffDiagonalIntegral f j (rhContourTransversePoint j y r) else 0
  have hstrip := continuousOn_rhContourOffDiagonalIntegral_strip f j (v := v) hu
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hstrip.norm
  have hmeas (y : ℝ) : AEStronglyMeasurable (off y) μ := by
    by_cases hy : |y| ≤ u / 4
    · have hcont : ContinuousOn (fun r => rhContourOffDiagonalIntegral f j
          (rhContourTransversePoint j y r)) (Icc u v) := by
        intro r hr
        have ha := analyticAt_rhContourOffDiagonalIntegral_on_strip f j hu hr.1 hy
        exact (ContinuousAt.comp' (x := r) (f := rhContourTransversePoint j y)
          (g := rhContourOffDiagonalIntegral f j) ha.continuousAt
          (continuous_rhContourTransversePoint_radius j y).continuousAt).continuousWithinAt
      simpa only [off, ite_eq_left hy] using
        hcont.aestronglyMeasurable (μ := rhPositiveRayMeasure) measurableSet_Icc
    · simp [off, hy, aestronglyMeasurable_const]
  have hNorm (y : ℝ) : ∀ᵐ r ∂μ, ‖off y r‖ ≤ max C 0 := by
    filter_upwards [ae_restrict_mem (μ := rhPositiveRayMeasure) measurableSet_Icc] with r hr
    by_cases hy : |y| ≤ u / 4
    · simp only [off, ite_eq_left hy]
      exact (hC (mem_image_of_mem _ (show
        (y, r) ∈ Icc (-(u / 4)) (u / 4) ×ˢ Icc u v from ⟨abs_le.mp hy, hr⟩))).trans
        (le_max_left _ _)
    · simp [off, hy]
  have hMem (y : ℝ) : MemLp (off y) 2 μ :=
    (memLp_top_of_bound (hmeas y) (max C 0) (hNorm y)).mono_exponent le_top
  let G (y : ℝ) : RHCauchyWindowL2 u v := (hMem y).toLp (off y)
  have hG (y : ℝ) : (G y : ℝ → ℂ) =ᵐ[μ] off y := (hMem y).coeFn_toLp
  have hnear := eventually_abs_le_quarter hu
  refine ⟨G, hnear.mono fun y hy => ?_, ?_⟩
  · simpa only [off, ite_eq_left hy] using hG y
  have hGzero : G 0 = restrictRHCauchyWindow u v (rhContourOffDiagonal f j) := by
    apply Lp.ext
    have hR := LpToLpRestrictCLM_coeFn ℂ (μ := rhPositiveRayMeasure) (Icc u v)
      (rhContourOffDiagonal f j)
    have hO := ae_restrict_of_ae (s := Icc u v) (coeFn_rhContourOffDiagonal_eq_integral f j)
    have hz : |(0 : ℝ)| ≤ u / 4 := by rw [abs_zero]; positivity
    filter_upwards [hG 0, hR, hO] with r h0 hRr hOr
    have hzero : off 0 r = ∑ i ∈ Finset.univ.erase j,
        positiveRayCauchyIntegral false (rhRayDir i) (f i) ((r : ℂ) * rhRayDir j) := by
      simp only [off, ite_eq_left hz, rhContourTransversePoint_zero, rhContourOffDiagonalIntegral]
    exact h0.trans (hzero.trans (hOr.symm.trans hRr.symm))
  rw [← hGzero]
  let F (y r : ℝ) : ℝ := ‖off y r - off 0 r‖ ^ 2
  have hEq (y : ℝ) : ‖G y - G 0‖ ^ 2 = ∫ r, F y r ∂μ := by
    rw [norm_sq_rhCauchyWindow_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (G y) (G 0), hG y, hG 0] with r hsub hy h0
    rw [hsub, Pi.sub_apply, hy, h0]
  have hDCT : Tendsto (fun y => ∫ r, F y r ∂μ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    suffices h : Tendsto (fun y => ∫ r, F y r ∂μ) (𝓝 (0 : ℝ))
        (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) by simpa only [integral_zero] using h
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * max C 0) ^ 2)
    · exact Eventually.of_forall fun y => ((hmeas y).sub (hmeas 0)).norm.pow 2
    · exact Eventually.of_forall fun y => by
        filter_upwards [hNorm y, hNorm 0] with r hy h0
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hD := (norm_sub_le (off y r) (off 0 r)).trans (add_le_add hy h0)
        rw [← two_mul] at hD
        exact pow_le_pow_left₀ (norm_nonneg _) hD 2
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem (μ := rhPositiveRayMeasure) measurableSet_Icc] with r hr
      have hz : |(0 : ℝ)| ≤ u / 4 := by rw [abs_zero]; positivity
      have hcont := analyticAt_rhContourOffDiagonalIntegral_on_strip f j hu hr.1 hz
      have hpt : ContinuousAt (fun y => rhContourTransversePoint j y r) (0 : ℝ) :=
        (continuous_rhContourTransversePoint_height j r).continuousAt
      have hpoint := ContinuousAt.comp' (x := (0 : ℝ)) (f := fun y => rhContourTransversePoint j y r)
        (g := rhContourOffDiagonalIntegral f j) hcont.continuousAt hpt
      have hlim : Tendsto (fun y => off y r) (𝓝 (0 : ℝ)) (𝓝 (off 0 r)) := by
        convert hpoint.tendsto.congr' (hnear.mono fun y hy => (ite_eq_left hy).symm) using 1
        simp only [off, ite_eq_left hz]
      simpa only [F, Pi.zero_apply, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hlim.sub_const (off 0 r)).norm.pow 2
  have hSq : Tendsto (fun y => ‖G y - G 0‖ ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    hDCT.congr fun y => (hEq y).symm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_norm] using
    (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hSq

/-- On every compact radial window bounded away from the junction, the physical
inward Cauchy integral has the indicated positive and negative L² boundary values. -/
theorem exists_rhContourCauchyIntegral_localL2_traces (f : RHContourL2) (j : Fin 3)
    {u v : ℝ} (hu : 0 < u) :
    ∃ C : ℝ → RHCauchyWindowL2 u v,
      (∀ᶠ y in 𝓝[≠] (0 : ℝ), (C y : ℝ → ℂ) =ᵐ[rhPositiveRayMeasure.restrict (Icc u v)]
        fun r => rhContourCauchyIntegral f (rhContourTransversePoint j y r)) ∧
      Tendsto C (𝓝[>] (0 : ℝ)) (𝓝 (restrictRHCauchyWindow u v (rhContourCauchyPlus f j))) ∧
      Tendsto C (𝓝[<] (0 : ℝ)) (𝓝 (restrictRHCauchyWindow u v (rhContourCauchyMinus f j))) := by
  obtain ⟨G, hG, hlim⟩ := exists_rhContourOffDiagonalWindow f j (v := v) hu
  let D := fun y => restrictRHCauchyWindow u v (positiveRayCauchyAtHeight false y (f j))
  let C := fun y => D y + G y
  refine ⟨C, ?_, ?_, ?_⟩
  · have hne : ∀ᶠ y in 𝓝[≠] (0 : ℝ), y ≠ 0 := by
      exact eventually_nhdsWithin_of_forall fun _ hy => mem_compl_singleton_iff.mp hy
    filter_upwards [hne, hG.filter_mono nhdsWithin_le_nhds] with y hy hoy
    have hD := LpToLpRestrictCLM_coeFn ℂ (μ := rhPositiveRayMeasure) (Icc u v)
      (positiveRayCauchyAtHeight false y (f j))
    have hA := ae_restrict_of_ae (s := Icc u v)
      (coeFn_positiveRayCauchyAtHeight_eq_integral false (rhRayDir_ne_zero j) hy (f j))
    filter_upwards [Lp.coeFn_add (D y) (G y), hD, hA, hoy] with r hsum hDr hAr hOr
    have hdiag : D y r =
        positiveRayCauchyIntegral false (rhRayDir j) (f j) (rhContourTransversePoint j y r) :=
      hDr.trans hAr
    calc
      C y r = D y r + G y r := hsum
      _ = positiveRayCauchyIntegral false (rhRayDir j) (f j) (rhContourTransversePoint j y r) +
          rhContourOffDiagonalIntegral f j (rhContourTransversePoint j y r) :=
        congrArg₂ (· + ·) hdiag hOr
      _ = rhContourCauchyIntegral f (rhContourTransversePoint j y r) :=
        (rhContourCauchyIntegral_eq_add_offDiagonal f j _).symm
  · rw [rhContourCauchyPlus_apply, map_add]
    have hD : Tendsto D (𝓝[>] (0 : ℝ))
        (𝓝 (restrictRHCauchyWindow u v (positiveRayCauchyPlus false (f j)))) :=
      (restrictRHCauchyWindow u v).continuous.continuousAt.tendsto.comp
        (tendsto_positiveRayCauchyAtHeight_plus false (f j))
    exact hD.add (hlim.mono_left nhdsWithin_le_nhds)
  · rw [rhContourCauchyMinus_apply, map_add]
    have hD : Tendsto D (𝓝[<] (0 : ℝ))
        (𝓝 (restrictRHCauchyWindow u v (positiveRayCauchyMinus false (f j)))) :=
      (restrictRHCauchyWindow u v).continuous.continuousAt.tendsto.comp
        (tendsto_positiveRayCauchyAtHeight_minus false (f j))
    exact hD.add (hlim.mono_left nhdsWithin_le_nhds)

end
end PainleveOrthogonalSymplectic
