module

public import PainleveOrthogonalSymplectic.RHMatchingIntegerCircle
public import PainleveOrthogonalSymplectic.CircleFourierRegularity
public import PainleveOrthogonalSymplectic.RHMatrixReflection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The holomorphic representative of the matching jump across the rays.
The cut-point convention in the L∞ representative is not used at the cut itself. -/

open Filter Set Complex MeasureTheory
open scoped Classical Topology NNReal Matrix.Norms.Operator

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The relative local factor before taking its continuous trace values. -/
def rhMatchingRelative (A : ℂ → RHMatrix) (a x : ℝ) (z : ℂ) : RHMatrix :=
  rhQuotient (rhLocalTheta A a x z) (rhLocalTheta A a 0 z)

private theorem analyticAt_rhMatchingRelative_domain {a x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ rhDomain ∩ Metric.ball 0 1) :
    AnalyticAt ℂ (rhMatchingRelative A a x) z :=
  analyticAt_rhQuotient (analyticOnNhd_rhLocalTheta ha hx hA z hz)
    (analyticOnNhd_rhLocalTheta ha le_rfl hA z hz)

private theorem rhMatchingRelative_limit {a x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) (hz₀ : z ≠ 0) :
    ∃ L : RHMatrix, Tendsto (rhMatchingRelative A a x) (𝓝[rhDomain] z) (𝓝 L) := by
  by_cases hzd : z ∈ rhDomain
  · exact ⟨_, (analyticAt_rhMatchingRelative_domain ha hx hA ⟨hzd, hz⟩).continuousAt.continuousWithinAt⟩
  · obtain ⟨j, hj⟩ : ∃ j, z ∈ rhRay j := by
      by_contra! hn
      exact hzd ⟨hz₀, hn⟩
    obtain ⟨V, hm, hp⟩ := rhLocalTheta_matchingJump_sameTrace ha hx hA j hj hz
    refine ⟨V, ?_⟩
    rw [rhDomain_side_union_nhds hj, nhdsWithin_union]
    exact hm.sup hp

/-- Full identical traces define the holomorphic representative, including
on the negative cut, away from the singular origin. -/
def rhMatchingExtension (A : ℂ → RHMatrix) (a x : ℝ) : ℂ → RHMatrix :=
  dense_rhDomain.extend (fun z : rhDomain => rhMatchingRelative A a x z)

private theorem rhMatchingExtension_continuousAt {a x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) (hz₀ : z ≠ 0) :
    ContinuousAt (rhMatchingExtension A a x) z := by
  apply dense_rhDomain.continuousAt_extend
  filter_upwards [(Metric.isOpen_ball.inter isOpen_ne).mem_nhds ⟨hz, hz₀⟩] with w hw
  obtain ⟨L, hL⟩ := rhMatchingRelative_limit ha hx hA hw.1 hw.2
  refine ⟨L, hL.comp ?_⟩
  change map Subtype.val (comap Subtype.val (𝓝 w)) ≤ 𝓝[rhDomain] w
  rw [Filter.subtype_coe_map_comap]
  exact le_rfl

theorem rhMatchingExtension_eq_domain {a x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ rhDomain ∩ Metric.ball 0 1) :
    rhMatchingExtension A a x z = rhMatchingRelative A a x z := by
  apply dense_rhDomain.extend_eq_of_tendsto
  apply (analyticAt_rhMatchingRelative_domain ha hx hA hz).continuousAt.tendsto.comp
  exact Filter.map_comap_le

/-- The matching quotient glues across all three rays on the punctured disk.
Only the actual full trace theorem is used, without a supplied gluing assumption. -/
theorem analyticOnNhd_rhMatchingExtension {a x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (rhMatchingExtension A a x)
      (Metric.ball 0 1 ∩ {z : ℂ | z ≠ 0}) := by
  let V : Set ℂ := Metric.ball 0 1 ∩ {z : ℂ | z ≠ 0}
  have hV : IsOpen V := Metric.isOpen_ball.inter isOpen_ne
  have hd (z : ℂ) (hzd : z ∈ rhDomain) (hz : z ∈ Metric.ball 0 1) :
      DifferentiableAt ℂ (rhMatchingExtension A a x) z := by
    apply (analyticAt_rhMatchingRelative_domain ha hx hA ⟨hzd, hz⟩).differentiableAt.congr_of_eventuallyEq
    filter_upwards [isOpen_rhDomain.mem_nhds hzd, Metric.isOpen_ball.mem_nhds hz] with w hw hwb
    exact rhMatchingExtension_eq_domain ha hx hA ⟨hw, hwb⟩
  apply DifferentiableOn.analyticOnNhd _ hV
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  by_cases hzd : z ∈ rhDomain
  · exact hd z hzd hz.1
  · obtain ⟨j, hj⟩ : ∃ j, z ∈ rhRay j := by
      by_contra! hn
      exact hzd ⟨hz.2, hn⟩
    obtain ⟨U, hU, hzU, hline⟩ := rhRay_local_line hj
    have ho : IsOpen (U ∩ V) := hU.inter hV
    have hg := differentiableOn_of_continuousOn_off_affine_line ho
      (fun w hw => (rhMatchingExtension_continuousAt ha hx hA hw.2.1 hw.2.2).continuousWithinAt)
      z (rhRayDir j) (Complex.exp_ne_zero _) (fun w hw hi => hd w (hline w hw.1 hi) hw.2.1)
    exact hg.differentiableAt (ho.mem_nhds ⟨hzU, hz⟩)

private theorem analyticAt_rhMatchingRelative_slit {a x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball 0 1 ∩ Complex.slitPlane) :
    AnalyticAt ℂ (rhMatchingRelative A a x) z := by
  have hz₀ := Complex.slitPlane_ne_zero hz.2
  have hW : AnalyticAt ℂ (fun w : ℂ => (x : ℂ) / w) z :=
    analyticAt_const.div analyticAt_id hz₀
  have hp := hW.cexp
  have hm := hW.neg.cexp
  have hF := analyticOnNhd_rhOriginCauchy ha hx z hz.2
  have hF₀ := analyticOnNhd_rhOriginCauchy ha le_rfl z hz.2
  have hcore : AnalyticAt ℂ (fun w => rhMatchingCore (rhOriginCauchy a 0 w)
      (rhOriginCauchy a x w) ((x : ℂ) / w)) z := by
    simp only [rhMatchingCore_eq_basis]
    exact ((hp.smul analyticAt_const).add
      (((hF.fun_mul hm).fun_sub (hF₀.fun_mul hp)).smul analyticAt_const)).add
      (hm.smul analyticAt_const)
  apply (analyticAt_rhQuotient ((hA z hz.1).fun_mul hcore) (hA z hz.1)).congr
  filter_upwards [isOpen_ne.mem_nhds hz₀] with w hw
  exact (rhLocalTheta_jump_eq_conj a x hw).symm

/-- The holomorphic representative agrees with the literal quotient on the
entire slit disk, including its two lateral rays. -/
theorem rhMatchingExtension_eq_slit {a x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball 0 1 ∩ Complex.slitPlane) :
    rhMatchingExtension A a x z = rhMatchingRelative A a x z := by
  apply dense_rhDomain.extend_eq_of_tendsto
  exact (analyticAt_rhMatchingRelative_slit ha hx hA hz).continuousAt.tendsto.comp Filter.map_comap_le

/-- The continuous representative is the full jump J_R, not its perturbation
J_R-I. Its determinant is one even at the trace points on the rays. -/
theorem det_rhMatchingExtension {a x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1)
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) (hz₀ : z ≠ 0) :
    (rhMatchingExtension A a x z).det = 1 := by
  haveI : NeBot (𝓝[rhDomain] z) := mem_closure_iff_nhdsWithin_neBot.mp (dense_rhDomain z)
  have hc := (analyticAt_rhDet (analyticOnNhd_rhMatchingExtension ha hx hA z ⟨hz, hz₀⟩)).continuousAt
  have he : (fun w => (rhMatchingExtension A a x w).det) =ᶠ[𝓝[rhDomain] z]
      fun _ => (1 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)] with w hwd hwb
    rw [rhMatchingExtension_eq_domain ha hx hA ⟨hwd, hwb⟩]
    simp only [rhMatchingRelative, rhQuotient, Matrix.det_mul, Matrix.det_adjugate,
      Fintype.card_fin, Nat.reduceSub, pow_one, rhLocalTheta,
      hdet w hwb, det_rhOriginFactor _ _ hwd.1, mul_one]
  exact tendsto_nhds_unique hc.continuousWithinAt.tendsto (tendsto_const_nhds.congr' he.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The glued relative jump has a global Lipschitz angular representative on
every matching circle. Constants may depend on a,x,R and the analytic prefactor. -/
theorem exists_lipschitzWith_rhMatchingExtension_circle {a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun θ : ℝ => rhMatchingExtension A a x (circleMap 0 R θ)) := by
  letI : NormedSpace ℝ RHMatrix := NormedSpace.restrictScalars ℝ ℂ RHMatrix
  let Q := rhMatchingExtension A a x
  have hsub : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 ∩ {z : ℂ | z ≠ 0} := by
    intro z hz
    have hn : ‖z‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    exact ⟨by simpa only [Metric.mem_ball, dist_zero_right, hn] using hR₁,
      norm_pos_iff.mp (by simpa only [hn] using hR)⟩
  have hAn := analyticOnNhd_rhMatchingExtension ha hx hA
  have hdc : ContinuousOn (deriv Q) (Metric.sphere (0 : ℂ) R) := by
    intro z hz
    exact (hAn z (hsub hz)).deriv.continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : ℂ) R).image_of_continuousOn hdc).isBounded.exists_norm_le
  have hcircle (θ : ℝ) : circleMap 0 R θ ∈ Metric.sphere (0 : ℂ) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_circleMap_zero, abs_of_pos hR]
  have hd (θ : ℝ) : HasDerivAt (fun t : ℝ => Q (circleMap 0 R t))
      ((circleMap 0 R θ * Complex.I) • deriv Q (circleMap 0 R θ)) θ := by
    simpa only [Q, Function.comp_def] using
      (hAn _ (hsub (hcircle θ))).differentiableAt.hasDerivAt.scomp θ
        (hasDerivAt_circleMap 0 R θ)
  refine ⟨⟨R * max M 1, by positivity⟩,
    lipschitzWith_of_nnnorm_deriv_le (fun θ => (hd θ).differentiableAt) (fun θ => ?_)⟩
  apply NNReal.coe_le_coe.mp
  change ‖deriv (fun t : ℝ => Q (circleMap 0 R t)) θ‖ ≤ R * max M 1
  rw [(hd θ).deriv, norm_smul, norm_mul, norm_circleMap_zero,
    abs_of_pos hR, Complex.norm_I, mul_one]
  exact mul_le_mul_of_nonneg_left ((hM _ ⟨_, hcircle θ, rfl⟩).trans (le_max_left _ _)) hR.le

/-- The full jump is Lipschitz even in the ambient chord metric on the circle. -/
theorem exists_lipschitzOnWith_rhMatchingExtension_sphere {a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (rhMatchingExtension A a x) (Metric.sphere 0 R) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  intro z hz
  have hn : ‖z‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  have hb : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, hn] using hR₁
  have h0 : z ≠ 0 := norm_pos_iff.mp (by simpa only [hn] using hR)
  obtain ⟨L, U, hU, hLip⟩ :=
    (analyticOnNhd_rhMatchingExtension ha hx hA z ⟨hb, h0⟩).contDiffAt.exists_lipschitzOnWith
  exact ⟨L, U, nhdsWithin_le_nhds hU, hLip⟩

private theorem circleRadialPoint_injective {T R : ℝ} (hT : T ≠ 0) (hR : R ≠ 0) :
    Function.Injective (circleRadialPoint (T := T) R) := by
  intro s t he
  apply AddCircle.injective_toCircle hT
  apply Subtype.coe_injective
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR)
  simpa only [circleRadialPoint, fourier_one] using he

private theorem circleRadialPoint_eq_neg_of_not_slit {T R : ℝ} (hR : 0 < R)
    {t : AddCircle T} (ht : circleRadialPoint R t ∉ Complex.slitPlane) :
    circleRadialPoint R t = -(R : ℂ) := by
  let z := circleRadialPoint R t
  have he : ¬ (0 < z.re ∨ z.im ≠ 0) := by simpa only [Complex.mem_slitPlane_iff] using ht
  have hre : z.re ≤ 0 := le_of_not_gt (not_or.mp he).1
  have him : z.im = 0 := not_not.mp (not_or.mp he).2
  have hzre : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
  have hn : ‖z‖ = R := by simpa only [z, norm_circleRadialPoint, abs_of_pos hR]
  rw [hzre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre] at hn
  change z = -(R : ℂ)
  rw [hzre]
  have hr : z.re = -R := by linarith
  simp only [hr, Complex.ofReal_neg]

/-- Only one angular point lies on the excluded cut, so the continuous trace
representative has exactly the same L∞ class as the actual circle perturbation. -/
theorem ae_rhMatchingExtension_sub_one_eq_relativeCircleJump {T : ℝ} [Fact (0 < T)]
    {a x R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hx : 0 ≤ x)
    (hR : 0 < R) (hR₁ : R < 1) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    (fun t : AddCircle T => rhMatchingExtension A a x (circleRadialPoint R t) - 1)
      =ᵐ[AddCircle.haarAddCircle] relativeCircleJump A a x R := by
  have hsingle : Set.Subsingleton {t : AddCircle T | circleRadialPoint R t ∉ Complex.slitPlane} := by
    intro s hs t ht
    apply circleRadialPoint_injective (Fact.out : 0 < T).ne' hR.ne'
    rw [circleRadialPoint_eq_neg_of_not_slit hR hs, circleRadialPoint_eq_neg_of_not_slit hR ht]
  haveI : NullSingletonClass (@AddCircle.haarAddCircle T _) := by
    constructor
    intro t
    have hv : (volume : Measure (AddCircle T)) {t} = 0 := by
      rw [← Metric.closedBall_zero]
      simp only [AddCircle.volume_closedBall, mul_zero, min_eq_right (Fact.out : 0 < T).le, ENNReal.ofReal_zero]
    rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (ENNReal.ofReal_pos.mpr (Fact.out : 0 < T)).ne'
  have hAe : ∀ᵐ t : AddCircle T ∂AddCircle.haarAddCircle,
      circleRadialPoint R t ∈ Complex.slitPlane := by
    rw [ae_iff]
    exact hsingle.measure_zero _
  filter_upwards [hAe] with t ht
  have hb : circleRadialPoint R t ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_circleRadialPoint, abs_of_pos hR] using hR₁
  rw [relativeCircleJump, ite_eq_left ⟨hb, ht⟩, rhMatchingExtension_eq_slit ha hx hA ⟨hb, ht⟩]
  rfl

/-- Actual Bessel data supply the holomorphic full matching jump on the
punctured disk, with determinant one and global angular Lipschitz regularity. -/
theorem exists_besselMatchingJump_regular {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x) :
    ∃ A J : ℂ → RHMatrix, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      EqOn (besselThetaModel a) (rhLocalTheta A a 0) (Metric.ball 0 1 ∩ Complex.slitPlane) ∧
      AnalyticOnNhd ℂ J (Metric.ball 0 1 ∩ {z : ℂ | z ≠ 0}) ∧
      (∀ z ∈ Metric.ball 0 1 ∩ {z : ℂ | z ≠ 0}, (J z).det = 1) ∧
      EqOn J (rhMatchingRelative A a x) (Metric.ball 0 1 ∩ Complex.slitPlane) ∧
      ∀ R : ℝ, 0 < R → R < 1 → ∃ L : ℝ≥0,
        LipschitzWith L (fun θ : ℝ => J (circleMap 0 R θ)) := by
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  refine ⟨A, rhMatchingExtension A a x, hA, he,
    analyticOnNhd_rhMatchingExtension ha hx hA,
    fun z hz => det_rhMatchingExtension ha hx hA hdet hz.1 hz.2,
    fun z hz => rhMatchingExtension_eq_slit ha hx hA hz, ?_⟩
  exact fun R hR hR₁ => exists_lipschitzWith_rhMatchingExtension_circle ha hx hR hR₁ hA

/-- The actual continuous full jump on the angular circle. Its perturbation
is `J-1`, which represents the same L∞ class as `relativeCircleJump`. -/
theorem continuous_rhMatchingExtension_circle {T a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    Continuous (fun t : AddCircle T => rhMatchingExtension A a x (circleRadialPoint R t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hb : circleRadialPoint R t ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_circleRadialPoint, abs_of_pos hR] using hR₁
  have h0 : circleRadialPoint R t ≠ 0 := norm_pos_iff.mp (by
    simpa only [norm_circleRadialPoint, abs_of_pos hR] using hR)
  exact (rhMatchingExtension_continuousAt ha hx hA hb h0).comp
    (continuous_circleRadialPoint R).continuousAt

/-- Exact determinant one at every angular point, including the cut point. -/
theorem det_rhMatchingExtension_circle {T a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1) (t : AddCircle T) :
    (rhMatchingExtension A a x (circleRadialPoint R t)).det = 1 := by
  apply det_rhMatchingExtension ha hx hA hdet
  · simpa only [Metric.mem_ball, dist_zero_right, norm_circleRadialPoint, abs_of_pos hR] using hR₁
  · exact norm_pos_iff.mp (by simpa only [norm_circleRadialPoint, abs_of_pos hR] using hR)

/-- The continuous representative is the actual local/Bessel quotient. -/
theorem rhMatchingExtension_eq_besselQuotient {a x : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (he : EqOn (besselThetaModel a) (rhLocalTheta A a 0)
      (Metric.ball 0 1 ∩ Complex.slitPlane))
    {z : ℂ} (hz : z ∈ Metric.ball 0 1 ∩ Complex.slitPlane) :
    rhMatchingExtension A a x z = rhQuotient (rhLocalTheta A a x z) (besselThetaModel a z) := by
  rw [rhMatchingExtension_eq_slit ha hx hA hz, rhMatchingRelative, he hz]

/-- The angular full jump has the exact 2π period. -/
theorem rhMatchingExtension_circle_periodic (A : ℂ → RHMatrix) (a x R : ℝ) :
    Function.Periodic (fun θ : ℝ => rhMatchingExtension A a x (circleMap 0 R θ)) (2 * Real.pi) :=
  (periodic_circleMap 0 R).comp (rhMatchingExtension A a x)

/-- Subtracting the identity preserves the Lipschitz angular representative. -/
theorem exists_lipschitzWith_rhMatchingPerturbation_circle {a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun θ : ℝ => rhMatchingExtension A a x (circleMap 0 R θ) - 1) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_rhMatchingExtension_circle ha hx hR hR₁ hA
  refine ⟨L, LipschitzWith.of_dist_le_mul fun θ φ => ?_⟩
  simpa only [dist_sub_right] using hL.dist_le_mul θ φ

/-- The full jump has ordinary two-sided limits at every circle point. -/
theorem rhMatchingExtension_circle_full_trace {a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.sphere 0 R) :
    Tendsto (rhMatchingExtension A a x) (𝓝[Metric.ball 0 R] z)
      (𝓝 (rhMatchingExtension A a x z)) ∧
    Tendsto (rhMatchingExtension A a x) (𝓝[{w : ℂ | R < ‖w‖}] z)
      (𝓝 (rhMatchingExtension A a x z)) := by
  have hn : ‖z‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  have hb : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, hn] using hR₁
  have h0 : z ≠ 0 := norm_pos_iff.mp (by simpa only [hn] using hR)
  have hc := rhMatchingExtension_continuousAt ha hx hA hb h0
  exact ⟨hc.continuousWithinAt, hc.continuousWithinAt⟩

/-- Entrywise adapter in the orientation used by the L∞ jump constructor. -/
theorem relativeCircleJump_ae_eq_rhMatchingExtension_entry {T : ℝ} [Fact (0 < T)]
    {a x R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hx : 0 ≤ x)
    (hR : 0 < R) (hR₁ : R < 1) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) (i j : Fin 2) :
    (fun t : AddCircle T => relativeCircleJump A a x R t i j)
      =ᵐ[AddCircle.haarAddCircle]
        fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j := by
  filter_upwards [(ae_rhMatchingExtension_sub_one_eq_relativeCircleJump (T := T) ha hx hR hR₁ hA).symm]
    with t ht
  exact congrArg (fun M : RHMatrix => M i j) ht

private theorem norm_circleRadialPoint_sub_angularShift_le {T : ℝ} [Fact (0 < T)]
    {R : ℝ} (hR : 0 < R) (s : AddCircle T) (t : ℝ) :
    ‖circleRadialPoint R (s + circleAngularShift T t) - circleRadialPoint R s‖ ≤ R * |t| := by
  have he : circleRadialPoint R (s + circleAngularShift T t) - circleRadialPoint R s =
      (R : ℂ) * (circleRadialPoint 1 (s + circleAngularShift T t) - circleRadialPoint 1 s) := by
    simp only [circleRadialPoint, Complex.ofReal_one, one_mul]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_left (norm_unit_circleRadialPoint_sub_angularShift_le s t) hR.le

/-- The actual defect supplies precisely the angular translation Lipschitz
hypothesis used by the circle L² difference-quotient regularity theorem. -/
theorem exists_rhMatchingDefect_angularShift_le {T : ℝ} [Fact (0 < T)]
    {a x R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hx : 0 ≤ x)
    (hR : 0 < R) (hR₁ : R < 1) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    ∃ L ≥ (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : Fin 2, ∀ s : AddCircle T,
      ‖(rhMatchingExtension A a x (circleRadialPoint R (s + circleAngularShift T t)) - 1) i j -
        (rhMatchingExtension A a x (circleRadialPoint R s) - 1) i j‖ ≤ L * t := by
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_rhMatchingExtension_sphere ha hx hR hR₁ hA
  have hsphere (s : AddCircle T) : circleRadialPoint R s ∈ Metric.sphere (0 : ℂ) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_circleRadialPoint, abs_of_pos hR]
  refine ⟨(C : ℝ) * R, mul_nonneg C.coe_nonneg hR.le, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht i j s
  have ht₀ : 0 < t := ht
  have hb := hC.dist_le_mul _ (hsphere (s + circleAngularShift T t)) _ (hsphere s)
  simp only [dist_eq_norm] at hb
  have hc := norm_circleRadialPoint_sub_angularShift_le hR s t
  rw [abs_of_pos ht₀] at hc
  have he := norm_rhEntry_le
    (rhMatchingExtension A a x (circleRadialPoint R (s + circleAngularShift T t)) -
      rhMatchingExtension A a x (circleRadialPoint R s)) i j
  have hf := he.trans (hb.trans (mul_le_mul_of_nonneg_left hc C.coe_nonneg))
  simpa only [Matrix.sub_apply, sub_sub_sub_cancel_right, mul_assoc] using hf

end PainleveOrthogonalSymplectic
end
