module

public import PainleveOrthogonalSymplectic.ModifiedBessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Analytic dependence of the principal modified Bessel function on its order.
The regularized series is locally uniform even at the zeros of reciprocal Gamma. -/

open Filter Set
open scoped Topology

namespace PainleveOrthogonalSymplectic

@[expose] public noncomputable section

/-- A term of the regularized modified Bessel series, with variable bottom parameter. -/
def besselIOrderTerm (z : ℂ) (n : ℕ) (b : ℂ) : ℂ :=
  z ^ n / ((n.factorial : ℂ) * Complex.Gamma (b + n))

theorem analyticAt_besselIOrderTerm (z : ℂ) (n : ℕ) (b : ℂ) :
    AnalyticAt ℂ (besselIOrderTerm z n) b := by
  have hG : AnalyticAt ℂ (fun w : ℂ => (Complex.Gamma w)⁻¹) (b + n) :=
    (Complex.differentiable_one_div_Gamma.differentiableOn.analyticOnNhd isOpen_univ) _ (mem_univ _)
  have hcomp : AnalyticAt ℂ (fun w : ℂ => (Complex.Gamma (w + n))⁻¹) b :=
    hG.comp (f := fun w : ℂ => w + n) (analyticAt_id.add analyticAt_const)
  change AnalyticAt ℂ (fun w : ℂ => z ^ n / ((n.factorial : ℂ) * Complex.Gamma (w + n))) b
  simpa only [div_eq_mul_inv, mul_inv_rev] using
    ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => z ^ n) b).fun_mul
      (hcomp.fun_mul (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (n.factorial : ℂ)⁻¹) b)))

theorem besselIOrderTerm_succ (z b : ℂ) (n : ℕ) (hb : b + n ≠ 0) :
    besselIOrderTerm z (n + 1) b =
      besselIOrderTerm z n b * z / ((b + n) * (n + 1)) := by
  unfold besselIOrderTerm
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    show b + ((n : ℂ) + 1) = (b + n) + 1 by ring, Complex.Gamma_add_one _ hb]
  simp only [div_eq_mul_inv, mul_inv_rev, pow_succ]
  ring

private theorem besselIOrderTerm_contract (z b : ℂ) {n : ℕ}
    (hb : ‖b‖ + 1 ≤ (n : ℝ)) (hz : 2 * ‖z‖ ≤ (n : ℝ) + 1) :
    ‖besselIOrderTerm z (n + 1) b‖ ≤ ‖besselIOrderTerm z n b‖ * (1 / 2 : ℝ) := by
  have htri := norm_add_le (b + (n : ℂ)) (-b)
  rw [add_neg_cancel_comm, norm_neg, Complex.norm_natCast] at htri
  have hbn : 1 ≤ ‖b + (n : ℂ)‖ := by linarith
  have hne : b + (n : ℂ) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hbn)
  rw [besselIOrderTerm_succ z b n hne, norm_div, norm_mul, norm_mul]
  have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  rw [hn]
  apply (div_le_iff₀ (mul_pos (zero_lt_one.trans_le hbn) (by positivity : 0 < (n : ℝ) + 1))).mpr
  have hp := mul_le_mul_of_nonneg_right hbn (show 0 ≤ (n : ℝ) + 1 by positivity)
  nlinarith [norm_nonneg (besselIOrderTerm z n b)]

/-- On every compact order ball the terms admit an eventually geometric majorant.
The estimate does not exclude any integer or Gamma pole. -/
theorem exists_besselIOrderTerm_geometric_bound (z b₀ : ℂ) (R : ℝ) (_hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∃ M : ℕ, ∀ n ≥ M, ∀ b ∈ Metric.closedBall b₀ R,
      ‖besselIOrderTerm z n b‖ ≤ C * (1 / 2 : ℝ) ^ n := by
  obtain ⟨M, hM⟩ := exists_nat_ge (max (‖b₀‖ + R + 1) (2 * ‖z‖))
  have hcont : Continuous (besselIOrderTerm z M) :=
    continuous_iff_continuousAt.mpr fun b => (analyticAt_besselIOrderTerm z M b).continuousAt
  obtain ⟨B, hB⟩ := ((isCompact_closedBall b₀ R).image hcont).isBounded.exists_norm_le
  let D : ℝ := max B 0
  refine ⟨D / (1 / 2 : ℝ) ^ M, div_nonneg (le_max_right _ _) (by positivity), M, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      intro b hb
      rw [div_mul_cancel₀ _ (by positivity : (1 / 2 : ℝ) ^ M ≠ 0)]
      exact (hB _ ⟨b, hb, rfl⟩).trans (le_max_left _ _)
  | succ n hn ih =>
      intro b hb
      have hbnd : ‖b‖ ≤ ‖b₀‖ + R := by
        have hd := Metric.mem_closedBall.mp hb
        rw [dist_eq_norm] at hd
        have ht' := norm_add_le (b - b₀) b₀
        rw [sub_add_cancel] at ht'
        linarith
      have hMn : (M : ℝ) ≤ n := by exact_mod_cast hn
      have hc := besselIOrderTerm_contract z b
        (by linarith [(le_max_left (‖b₀‖ + R + 1) (2 * ‖z‖)).trans hM])
        (by linarith [(le_max_right (‖b₀‖ + R + 1) (2 * ‖z‖)).trans hM])
      exact hc.trans ((mul_le_mul_of_nonneg_right (ih b hb) (by norm_num)).trans_eq (by rw [pow_succ]; ring))

/-- The defining regularized series converges uniformly on every compact order ball. -/
theorem besselIRegular_order_uniform (z b₀ : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun N : ℕ => fun b : ℂ =>
      ∑ n ∈ Finset.range N, besselIOrderTerm z n b)
      (fun b => besselIRegular b z) atTop (Metric.closedBall b₀ R) := by
  obtain ⟨C, hC, M, hbound⟩ := exists_besselIOrderTerm_geometric_bound z b₀ R hR
  have hsum : Summable (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left C
  have h := tendstoUniformlyOn_tsum_nat_eventually hsum
    (eventually_atTop.mpr ⟨M, fun n hn => hbound n hn⟩)
  convert h using 1
  funext b
  exact besselIRegular_eq_tsum b z

/-- For every fixed argument the regularized factor is entire in its bottom parameter. -/
theorem analyticAt_besselIRegular_order (z b : ℂ) :
    AnalyticAt ℂ (fun c => besselIRegular c z) b := by
  have hlim := (besselIRegular_order_uniform z b 1 zero_le_one).mono
    Metric.ball_subset_closedBall |>.tendstoLocallyUniformlyOn
  have hdiff : DifferentiableOn ℂ (fun c => besselIRegular c z) (Metric.ball b 1) := by
    apply hlim.differentiableOn (Eventually.of_forall fun N => ?_) Metric.isOpen_ball
    intro c hc
    exact DifferentiableWithinAt.fun_sum fun n _ =>
      (analyticAt_besselIOrderTerm z n c).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd Metric.isOpen_ball b (Metric.mem_ball_self zero_lt_one)

/-- The principal modified Bessel function is entire in its order at any fixed nonzero argument. -/
theorem analyticAt_besselI_order (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun c => besselI c z) a := by
  have hpow : AnalyticAt ℂ (fun c : ℂ => (z / 2) ^ c) a := by
    have he : (fun c : ℂ => (z / 2) ^ c) = fun c => Complex.exp (Complex.log (z / 2) * c) := by
      funext c
      exact Complex.cpow_def_of_ne_zero (div_ne_zero hz (by norm_num)) c
    rw [he]
    exact (analyticAt_const.mul analyticAt_id).cexp
  have hreg := (analyticAt_besselIRegular_order ((z / 2) ^ 2) (a + 1)).comp
    (f := fun c : ℂ => c + 1) (analyticAt_id.add analyticAt_const)
  exact hpow.mul hreg

/-- The entire order dependence, in a form usable for removable-singularity arguments. -/
theorem differentiable_besselI_order {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun a => besselI a z) :=
  fun a => (analyticAt_besselI_order a hz).differentiableAt

/-- The order derivative separates the principal logarithm from the regularized factor. -/
theorem hasDerivAt_besselI_order (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun c => besselI c z)
      (Complex.log (z / 2) * besselI a z + (z / 2) ^ a *
        deriv (fun b => besselIRegular b ((z / 2) ^ 2)) (a + 1)) a := by
  have hw : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  have hp := (hasDerivAt_id a).const_cpow (c := z / 2) (Or.inl hw)
  have hq := (analyticAt_besselIRegular_order ((z / 2) ^ 2) (a + 1)).differentiableAt.hasDerivAt.comp a
    ((hasDerivAt_id a).add_const 1)
  convert hp.mul hq using 1
  · rfl
  · simp only [besselI, mul_one, id_eq, Function.comp_apply]
    ring

/-- Opposite integer orders agree for the modified Bessel function. -/
theorem besselI_neg_nat_order (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    besselI (-(n : ℂ)) z = besselI (n : ℂ) z := by
  have hw : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  have hpow : (z / 2) ^ (n : ℂ) =
      (z / 2) ^ (-(n : ℂ)) * ((z / 2) ^ 2) ^ n := by
    rw [← pow_mul, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hw]
    congr 1
    push_cast
    ring
  unfold besselI besselIRegular
  rw [Complex.regularizedHGFun_zero_singleton_neg_nat_add_one, hpow]
  ring

end
end PainleveOrthogonalSymplectic
