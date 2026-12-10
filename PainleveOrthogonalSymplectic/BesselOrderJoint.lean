module

public import PainleveOrthogonalSymplectic.BesselKInteger
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Normal convergence in order and argument, and spatial analyticity of the order derivative. -/

open Filter Set
open scoped Topology

namespace PainleveOrthogonalSymplectic

@[expose] public noncomputable section

private theorem norm_besselIOrderTerm_le_real (n : ℕ) (b z : ℂ) {Z : ℝ}
    (hZ : 0 ≤ Z) (hz : ‖z‖ ≤ Z) :
    ‖besselIOrderTerm z n b‖ ≤ ‖besselIOrderTerm (Z : ℂ) n b‖ := by
  simp only [besselIOrderTerm, norm_div, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hZ]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity)

theorem analyticAt_besselIOrderTerm_joint (n : ℕ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => besselIOrderTerm q.2 n q.1) p := by
  have he : (fun q : ℂ × ℂ => besselIOrderTerm q.2 n q.1) =
      fun q => q.2 ^ n * besselIOrderTerm 1 n q.1 := by
    funext q
    simp only [besselIOrderTerm, one_pow, div_eq_mul_inv]
    ring
  rw [he]
  have hc := (analyticAt_besselIOrderTerm 1 n p.1).comp
    (f := fun q : ℂ × ℂ => q.1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p)
  exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p).pow n |>.fun_mul hc

/-- A summable majorant uniform in both variables, including every finite initial term. -/
theorem exists_besselIOrderTerm_joint_majorant (b₀ : ℂ) (R Z : ℝ)
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ b ∈ Metric.closedBall b₀ R,
      ∀ z : ℂ, ‖z‖ ≤ Z → ‖besselIOrderTerm z n b‖ ≤ u n := by
  obtain ⟨C, _, M, htail⟩ := exists_besselIOrderTerm_geometric_bound (Z : ℂ) b₀ R hR
  have hfinite (n : ℕ) : ∃ B : ℝ, ∀ b ∈ Metric.closedBall b₀ R,
      ‖besselIOrderTerm (Z : ℂ) n b‖ ≤ B := by
    have hc : Continuous (besselIOrderTerm (Z : ℂ) n) :=
      continuous_iff_continuousAt.mpr fun b => (analyticAt_besselIOrderTerm _ _ b).continuousAt
    obtain ⟨B, hB⟩ := ((isCompact_closedBall b₀ R).image hc).isBounded.exists_norm_le
    exact ⟨B, fun b hb => hB _ ⟨b, hb, rfl⟩⟩
  choose B hB using hfinite
  let u (n : ℕ) := if n < M then B n else C * (1 / 2 : ℝ) ^ n
  have hu : Summable u := by
    apply (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left C |>.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop M] with n hn
    exact (ite_eq_right (not_lt.mpr hn)).symm
  refine ⟨u, hu, fun n b hb z hz => (norm_besselIOrderTerm_le_real n b z hZ hz).trans ?_⟩
  dsimp only [u]
  split_ifs with hn
  · exact hB n b hb
  · exact htail n (le_of_not_gt hn) b hb

/-- Local uniform convergence of the defining series on products of compact balls. -/
theorem besselIRegular_joint_uniform (b₀ z₀ : ℂ) (R S : ℝ)
    (hR : 0 ≤ R) (hS : 0 ≤ S) :
    TendstoUniformlyOn (fun N : ℕ => fun p : ℂ × ℂ =>
      ∑ n ∈ Finset.range N, besselIOrderTerm p.2 n p.1)
      (fun p => besselIRegular p.1 p.2) atTop
      (Metric.closedBall b₀ R ×ˢ Metric.closedBall z₀ S) := by
  obtain ⟨u, hu, hbound⟩ := exists_besselIOrderTerm_joint_majorant b₀ R (‖z₀‖ + S) hR (by positivity)
  have h : TendstoUniformlyOn (fun N : ℕ => fun p : ℂ × ℂ =>
      ∑ n ∈ Finset.range N, besselIOrderTerm p.2 n p.1)
      (fun p => ∑' n, besselIOrderTerm p.2 n p.1) atTop
      (Metric.closedBall b₀ R ×ˢ Metric.closedBall z₀ S) :=
    tendstoUniformlyOn_tsum_nat hu (fun n p hp => hbound n p.1 hp.1 p.2 (by
    have hd := Metric.mem_closedBall.mp hp.2
    rw [dist_eq_norm] at hd
    have ht := norm_add_le (p.2 - z₀) z₀
    rw [sub_add_cancel] at ht
    linarith))
  convert h using 1
  funext p
  exact besselIRegular_eq_tsum p.1 p.2

/-- Joint continuity follows from normal convergence on every product neighborhood. -/
theorem continuous_besselIRegular_joint : Continuous (fun p : ℂ × ℂ => besselIRegular p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let U := Metric.ball p.1 1 ×ˢ Metric.ball p.2 1
  have hlim := (besselIRegular_joint_uniform p.1 p.2 1 1 zero_le_one zero_le_one).mono
    (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hc : ContinuousOn (fun q : ℂ × ℂ => besselIRegular q.1 q.2) U := by
    apply hlim.continuousOn (Eventually.of_forall fun N => ?_).frequently
    exact (continuous_finsetSum _ fun n _ => continuous_iff_continuousAt.mpr
      (fun q => (analyticAt_besselIOrderTerm_joint n q).continuousAt)).continuousOn
  exact hc.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
    ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩)

/-- The joint regularized function is holomorphic along every complex affine line.
This formulation also allows order and spatial argument to vary simultaneously. -/
theorem analyticAt_besselIRegular_affine (b z u v c : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => besselIRegular (b + u * t) (z + v * t)) c := by
  obtain ⟨w, hw, hbound⟩ := exists_besselIOrderTerm_joint_majorant (b + u * c) ‖u‖
    (‖z + v * c‖ + ‖v‖) (norm_nonneg _) (by positivity)
  have hB (t : ℂ) (ht : t ∈ Metric.ball c 1) : b + u * t ∈ Metric.closedBall (b + u * c) ‖u‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, show b + u * t - (b + u * c) = u * (t - c) by ring, norm_mul]
    have hd := Metric.mem_ball.mp ht
    rw [dist_eq_norm] at hd
    exact (mul_le_mul_of_nonneg_left hd.le (norm_nonneg u)).trans_eq (mul_one _)
  have hZ (t : ℂ) (ht : t ∈ Metric.ball c 1) : ‖z + v * t‖ ≤ ‖z + v * c‖ + ‖v‖ := by
    have hd := Metric.mem_ball.mp ht
    rw [dist_eq_norm] at hd
    calc
      _ = ‖(z + v * c) + v * (t - c)‖ := by congr 1; ring
      _ ≤ ‖z + v * c‖ + ‖v * (t - c)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hd.le (norm_nonneg v)).trans_eq (mul_one _))
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm hw
    (fun n t _ => ((analyticAt_besselIOrderTerm_joint n (b + u * t, z + v * t)).comp
      (f := fun s : ℂ => (b + u * s, z + v * s)) (by fun_prop)).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball (fun n t ht => hbound n _ (hB t ht) _ (hZ t ht))
  have he : (fun t : ℂ => ∑' n, besselIOrderTerm (z + v * t) n (b + u * t)) =
      fun t => besselIRegular (b + u * t) (z + v * t) := by
    funext t
    exact (besselIRegular_eq_tsum _ _).symm
  simp only [Function.comp_apply] at hdiff
  rw [he] at hdiff
  exact hdiff.analyticOnNhd Metric.isOpen_ball c (Metric.mem_ball_self zero_lt_one)

private theorem norm_fderiv_prod_le {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} {C : ℝ}
    (hf : DifferentiableAt ℂ f p) (hC : 0 ≤ C)
    (hb : ‖deriv (fun b => f (b, p.2)) p.1‖ ≤ C)
    (hz : ‖deriv (fun z => f (p.1, z)) p.2‖ ≤ C) :
    ‖fderiv ℂ f p‖ ≤ 2 * C := by
  let L := fderiv ℂ f p
  have hpairB : HasDerivAt (fun b : ℂ => (b, p.2)) ((1 : ℂ), 0) p.1 :=
    HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
  have hpairZ : HasDerivAt (fun z : ℂ => (p.1, z)) ((0 : ℂ), 1) p.2 :=
    HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
  have hB : deriv (fun b => f (b, p.2)) p.1 = L (1, 0) :=
    (hf.hasFDerivAt.comp_hasDerivAt p.1 hpairB).deriv
  have hZ : deriv (fun z => f (p.1, z)) p.2 = L (0, 1) :=
    (hf.hasFDerivAt.comp_hasDerivAt p.2 hpairZ).deriv
  rw [hB] at hb
  rw [hZ] at hz
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  have he : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
  calc
    ‖L q‖ = ‖q.1 • L (1, 0) + q.2 • L (0, 1)‖ := by
      have heL := congrArg L he
      simp only [map_add, map_smul] at heL
      exact congrArg norm heL
    _ ≤ ‖q.1‖ * ‖L (1, 0)‖ + ‖q.2‖ * ‖L (0, 1)‖ := by
      simpa only [norm_smul] using norm_add_le (q.1 • L (1, 0)) (q.2 • L (0, 1))
    _ ≤ ‖q‖ * C + ‖q‖ * C :=
      add_le_add (mul_le_mul (norm_fst_le q) hb (norm_nonneg _) (norm_nonneg q))
        (mul_le_mul (norm_snd_le q) hz (norm_nonneg _) (norm_nonneg q))
    _ = _ := by ring

/-- The regularized function is jointly complex Fréchet differentiable.
The proof controls the full derivative series using Cauchy estimates in each coordinate. -/
theorem differentiable_besselIRegular_joint :
    Differentiable ℂ (fun p : ℂ × ℂ => besselIRegular p.1 p.2) := by
  intro p
  let U := Metric.ball p.1 1 ×ˢ Metric.ball p.2 1
  let F (n : ℕ) (q : ℂ × ℂ) := besselIOrderTerm q.2 n q.1
  obtain ⟨u, hu, hbound⟩ := exists_besselIOrderTerm_joint_majorant p.1 2 (‖p.2‖ + 2) (by norm_num) (by positivity)
  have hC (n : ℕ) : 0 ≤ u n :=
    (norm_nonneg _).trans (hbound n p.1 (Metric.mem_closedBall_self (by norm_num)) p.2 (by linarith))
  have hcoord {w c : ℂ} (hw : w ∈ Metric.ball c 1) : ‖w - c‖ ≤ 1 :=
    by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hw).le
  have hlarge {q : ℂ × ℂ} (hq : q ∈ U) :
      q.1 ∈ Metric.closedBall p.1 2 ∧ ‖q.2‖ ≤ ‖p.2‖ + 2 := by
    refine ⟨?_, ?_⟩
    · exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hq.1).le.trans (by norm_num))
    · have ht := norm_add_le (q.2 - p.2) p.2
      rw [sub_add_cancel] at ht
      have hd := hcoord hq.2
      linarith
  have hDF (n : ℕ) (q : ℂ × ℂ) (hq : q ∈ U) : ‖fderiv ℂ (F n) q‖ ≤ 2 * u n := by
    apply norm_fderiv_prod_le (analyticAt_besselIOrderTerm_joint n q).differentiableAt (hC n)
    · have hd : Differentiable ℂ (fun b => F n (b, q.2)) := fun b =>
        (analyticAt_besselIOrderTerm q.2 n b).differentiableAt
      simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hd.diffContOnCl
        (fun b hb => hbound n b (by
          apply Metric.mem_closedBall.mpr
          exact (dist_triangle b q.1 p.1).trans (by
            rw [Metric.mem_sphere.mp hb]
            have hq1 := Metric.mem_ball.mp hq.1
            linarith)) q.2 (hlarge hq).2)
    · have hd : Differentiable ℂ (fun z => F n (q.1, z)) := fun z =>
        ((analyticAt_besselIOrderTerm_joint n (q.1, z)).comp
          (f := fun w : ℂ => (q.1, w)) (analyticAt_const.prod analyticAt_id)).differentiableAt
      simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hd.diffContOnCl
        (fun z hz => hbound n q.1 (hlarge hq).1 z (by
          have ht := norm_add_le (z - q.2) q.2
          rw [sub_add_cancel] at ht
          have hq2 := norm_add_le (q.2 - p.2) p.2
          rw [sub_add_cancel] at hq2
          have he : ‖z - q.2‖ = 1 := by simpa only [dist_eq_norm] using Metric.mem_sphere.mp hz
          have hq2d := hcoord hq.2
          linarith))
  have hpU : p ∈ U := ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩
  have hsum : Summable (fun n => F n p) := Summable.of_norm_bounded hu (fun n =>
    hbound n p.1 (Metric.mem_closedBall_self (by norm_num)) p.2 (by linarith))
  have hpre : IsPreconnected U :=
    ((convex_ball p.1 (1 : ℝ) : Convex ℝ (Metric.ball p.1 1)).prod
      (convex_ball p.2 (1 : ℝ))).isPreconnected
  have h := hasFDerivAt_tsum_of_isPreconnected (hu.mul_left 2)
    (Metric.isOpen_ball.prod Metric.isOpen_ball) hpre
    (fun n q _ => (analyticAt_besselIOrderTerm_joint n q).differentiableAt.hasFDerivAt)
    hDF hpU hsum hpU
  have he : (fun q : ℂ × ℂ => ∑' n, F n q) = fun q => besselIRegular q.1 q.2 := by
    funext q
    exact (besselIRegular_eq_tsum q.1 q.2).symm
  rw [he] at h
  exact h.differentiableAt

private theorem deriv_besselIOrderTerm_eq (z b : ℂ) (n : ℕ) :
    deriv (besselIOrderTerm z n) b = z ^ n / (n.factorial : ℂ) *
      deriv (fun c : ℂ => (Complex.Gamma (c + n))⁻¹) b := by
  have he : besselIOrderTerm z n = fun c : ℂ => z ^ n / (n.factorial : ℂ) *
      (Complex.Gamma (c + n))⁻¹ := by
    funext c
    simp only [besselIOrderTerm, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, deriv_const_mul_field]

theorem analyticAt_besselIOrderTerm_orderDeriv (b z : ℂ) (n : ℕ) :
    AnalyticAt ℂ (fun w => deriv (besselIOrderTerm w n) b) z := by
  have he : (fun w => deriv (besselIOrderTerm w n) b) = fun w =>
      w ^ n / (n.factorial : ℂ) * deriv (fun c : ℂ => (Complex.Gamma (c + n))⁻¹) b :=
    funext fun w => deriv_besselIOrderTerm_eq w b n
  rw [he]
  have hfact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact ((analyticAt_id.pow n).div analyticAt_const hfact).fun_mul analyticAt_const

/-- The order derivative is the normally convergent series of order derivatives of the terms. -/
theorem besselIRegular_orderDeriv_eq_tsum (b z : ℂ) :
    deriv (fun c => besselIRegular c z) b = ∑' n, deriv (besselIOrderTerm z n) b := by
  obtain ⟨u, hu, hbound⟩ := exists_besselIOrderTerm_joint_majorant b 1 ‖z‖ zero_le_one (norm_nonneg _)
  have h := Complex.hasSum_deriv_of_summable_norm hu
    (fun n c _ => (analyticAt_besselIOrderTerm z n c).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball (fun n c hc => hbound n c (Metric.ball_subset_closedBall hc) z le_rfl)
    (Metric.mem_ball_self zero_lt_one)
  have he : (fun c => ∑' n, besselIOrderTerm z n c) = fun c => besselIRegular c z := by
    funext c
    exact (besselIRegular_eq_tsum c z).symm
  rw [he] at h
  exact h.tsum_eq.symm

/-- The order derivative of the regularized factor is entire in the spatial argument. -/
theorem analyticAt_besselIRegular_orderDeriv (b z : ℂ) :
    AnalyticAt ℂ (fun w => deriv (fun c => besselIRegular c w) b) z := by
  obtain ⟨u, hu, hbound⟩ := exists_besselIOrderTerm_joint_majorant b 1 (‖z‖ + 1) zero_le_one (by positivity)
  have hderiv (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball z 1) :
      ‖deriv (besselIOrderTerm w n) b‖ ≤ u n := by
    have hnorm : ‖w‖ ≤ ‖z‖ + 1 := by
      have hd := Metric.mem_ball.mp hw
      rw [dist_eq_norm] at hd
      have ht := norm_add_le (w - z) z
      rw [sub_add_cancel] at ht
      linarith
    have hd : Differentiable ℂ (besselIOrderTerm w n) :=
      fun c => (analyticAt_besselIOrderTerm w n c).differentiableAt
    simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      hd.diffContOnCl (fun c hc => hbound n c (Metric.sphere_subset_closedBall hc) w hnorm)
  have hAn := Complex.differentiableOn_tsum_of_summable_norm hu
    (fun n w _ => (analyticAt_besselIOrderTerm_orderDeriv b w n).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball hderiv
  have he : (fun w => ∑' n, deriv (besselIOrderTerm w n) b) =
      fun w => deriv (fun c => besselIRegular c w) b := by
    funext w
    exact (besselIRegular_orderDeriv_eq_tsum b w).symm
  rw [he] at hAn
  exact hAn.analyticOnNhd Metric.isOpen_ball z (Metric.mem_ball_self zero_lt_one)

/-- The integer-order K value is analytic in its spatial variable on the principal slit plane. -/
theorem analyticAt_besselKInteger (m : ℤ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (besselKInteger m) z := by
  have hz₀ := Complex.slitPlane_ne_zero hz
  have hw : z / 2 ∈ Complex.slitPlane := by
    simpa [Complex.slitPlane, div_eq_mul_inv, Complex.mul_re, Complex.mul_im] using hz
  have hhalf : AnalyticAt ℂ (fun w : ℂ => w / 2) z := analyticAt_id.div_const
  have hLog : AnalyticAt ℂ (fun w : ℂ => Complex.log (w / 2)) z :=
    hhalf.clog hw
  have hPow (a : ℂ) : AnalyticAt ℂ (fun w : ℂ => (w / 2) ^ a) z := by
    exact hhalf.cpow analyticAt_const hw
  have hD (b : ℂ) : AnalyticAt ℂ (fun w => deriv (fun c => besselIRegular c ((w / 2) ^ 2)) b) z :=
    (analyticAt_besselIRegular_orderDeriv b ((z / 2) ^ 2)).comp
      (f := fun w : ℂ => (w / 2) ^ 2) (hhalf.pow 2)
  have hc1 : AnalyticAt ℂ (fun _ : ℂ => -((-1 : ℂ) ^ m)) z := analyticAt_const
  have hc2 : AnalyticAt ℂ (fun _ : ℂ => (-1 : ℂ) ^ m / 2) z := analyticAt_const
  have h := ((hc1.fun_mul hLog).fun_mul (analyticAt_besselI (m : ℂ) hz)).fun_sub
    (hc2.fun_mul ((hPow (-(m : ℂ))).fun_mul (hD (-(m : ℂ) + 1)) |>.fun_add
      ((hPow (m : ℂ)).fun_mul (hD ((m : ℂ) + 1)))))
  apply h.congr
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
  exact (besselKInteger_eq_signed_log_deriv_regular m (Complex.slitPlane_ne_zero hw)).symm

end
end PainleveOrthogonalSymplectic
