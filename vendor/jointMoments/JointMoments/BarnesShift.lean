import JointMoments.BarnesSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Calculus.Deriv.Slope








 
open Filter
open scoped BigOperators Topology
namespace JointMoments

private theorem cast_harmonic (n : ℕ) :
    (harmonic n : ℝ) = ∑ j ∈ Finset.range n, 1 / ((j : ℝ)+1) := by
  simp [harmonic, Rat.cast_sum, one_div]

private theorem log_add_shift {u : ℝ} (hu : -1 < u) (j : ℕ) :
    Real.log (1+u+(j:ℝ)) =
      Real.log ((j:ℝ)+1) + Real.log (1+u/((j:ℝ)+1)) := by
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hp : 0 < (j:ℝ)+1+u := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hq : 0 < 1+u/((j:ℝ)+1) := by
    rw [show 1+u/((j:ℝ)+1) = (((j:ℝ)+1)+u)/((j:ℝ)+1) by field_simp]
    exact div_pos hp hj
  rw [← Real.log_mul hj.ne' hq.ne']
  congr 1
  field_simp
  ring

theorem tendsto_logGamma_shift_sum {u : ℝ} (hu : -1 < u) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      (u/((j:ℝ)+1)-Real.log (1+u/((j:ℝ)+1)))) atTop
      (𝓝 (Real.log (Real.Gamma (1+u)) + u*Real.eulerMascheroniConstant)) := by
  have hu' : 0 < 1+u := by linarith
  have hG := Real.BohrMollerup.tendsto_log_gamma hu'
  have hH := Real.tendsto_harmonic_sub_log.const_mul u
  have hR : Tendsto (fun n : ℕ => Real.log (1+(1+u)/(n:ℝ))) atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hF := (hi.const_mul (1+u)).const_add (1 : ℝ)
    simp only [mul_zero, add_zero] at hF
    simpa only [div_eq_mul_inv, Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hF
  have hT := (hG.add hH).add hR
  rw [add_zero] at hT
  apply hT.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < 1+u+(n:ℝ) := by linarith
  have hl : Real.log (1+u+(n:ℝ)) =
      Real.log (n:ℝ) + Real.log (1+(1+u)/(n:ℝ)) := by
    have hq : 0 < 1+(1+u)/(n:ℝ) := by positivity
    rw [← Real.log_mul hnr.ne' hq.ne']
    congr 1
    field_simp
    ring
  simp_rw [Real.BohrMollerup.logGammaSeq, Finset.sum_range_succ (n := n), hl,
    Finset.sum_sub_distrib, add_div, cast_harmonic]
  rw [show (∑ j ∈ Finset.range n, Real.log (1+u+(j:ℝ))) =
      Real.log (Nat.factorial n) + ∑ j ∈ Finset.range n, Real.log (1+u/((j:ℝ)+1)) by
    simp_rw [log_add_shift hu, Finset.sum_add_distrib, Real.sum_log_add_one_eq_log_factorial]]
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  ring

private theorem tendsto_log_factorial_centered :
    Tendsto (fun n : ℕ =>
      Real.log (Nat.factorial n) - ((n:ℝ)+1/2)*Real.log (n:ℝ) + n) atTop
      (𝓝 (Real.log (2*Real.pi)/2)) := by
  have h := (Real.continuousAt_log (Real.sqrt_pos_of_pos Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  rw [Real.log_sqrt Real.pi_pos.le] at h
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
  have h' := h.const_add (Real.log 2 / 2)
  convert h'.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    change Real.log 2 / 2 + Real.log (Stirling.stirlingSeq n) = _
    rw [Stirling.log_stirlingSeq_formula, Real.log_mul two_ne_zero hnr.ne',
      Real.log_div hnr.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

theorem tendsto_nat_mul_log_one_add_div (v : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 + v / (n : ℝ)))
      atTop (𝓝 v) := by
  have hd : HasDerivAt (fun x : ℝ => Real.log (1 + v * x)) v 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul v).const_add 1).log (by simp) using 1 <;> simp
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      by filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
         simpa using (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne') : (n : ℝ)⁻¹ ≠ 0)⟩
  have h := hd.tendsto_slope.comp hi
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [slope_def_field, div_eq_mul_inv, mul_comm]

private theorem weighted_telescoping (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (f (j + 1) - f j)) =
      (n : ℝ) * f n - ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

private noncomputable def barnesSeriesTerm (u : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * Real.log (1 + u / ((j : ℝ) + 1)) - u +
    u ^ 2 / (2 * ((j : ℝ) + 1))

private theorem barnesSeriesTerm_shift {u : ℝ} (hu : -1 < u) (j : ℕ) :
    barnesSeriesTerm (u + 1) j - barnesSeriesTerm u j =
      ((j : ℝ) + 1) *
        (Real.log (1 + u + ((j + 1 : ℕ) : ℝ)) - Real.log (1 + u + (j : ℝ))) - 1 +
          (u + 1 / 2) / ((j : ℝ) + 1) := by
  have h1 := log_add_shift hu j
  have h2 := log_add_shift (show -1 < u + 1 by linarith) j
  have he : 1 + (u + 1) + (j : ℝ) = 1 + u + ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [he] at h2
  unfold barnesSeriesTerm
  rw [show Real.log (1 + (u + 1) / ((j : ℝ) + 1)) =
    Real.log (1 + u + ((j + 1 : ℕ) : ℝ)) - Real.log ((j : ℝ) + 1) by linarith only [h2],
    show Real.log (1 + u / ((j : ℝ) + 1)) =
    Real.log (1 + u + (j : ℝ)) - Real.log ((j : ℝ) + 1) by linarith only [h1]]
  field_simp
  ring

private theorem barnesSeriesTerm_partial_shift {u : ℝ} (hu : -1 < u) (n : ℕ) :
    (∑ j ∈ Finset.range n, (barnesSeriesTerm (u + 1) j - barnesSeriesTerm u j)) =
      (n : ℝ) * Real.log (1 + u + (n : ℝ)) - Real.log (Nat.factorial n) -
        (∑ j ∈ Finset.range n, Real.log (1 + u / ((j : ℝ) + 1))) - n +
          (u + 1 / 2) * (harmonic n : ℝ) := by
  simp_rw [barnesSeriesTerm_shift hu]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    weighted_telescoping (fun j => Real.log (1 + u + (j : ℝ))) n]
  have hs : (∑ j ∈ Finset.range n, Real.log (1 + u + (j : ℝ))) =
      Real.log (Nat.factorial n) +
        (∑ j ∈ Finset.range n, Real.log (1 + u / ((j : ℝ) + 1))) := by
    simp_rw [log_add_shift hu, Finset.sum_add_distrib,
      Real.sum_log_add_one_eq_log_factorial]
  rw [hs, cast_harmonic]
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  ring


theorem logBarnesGOneAdd_add_one {u : ℝ} (hu : -1 < u) :
    logBarnesGOneAdd (u + 1) = logBarnesGOneAdd u + Real.log (Real.Gamma (1 + u)) := by
  have hs0 : Summable (barnesSeriesTerm u) := summable_logBarnesGOneAdd_terms u
  have hs1 : Summable (barnesSeriesTerm (u + 1)) := summable_logBarnesGOneAdd_terms (u + 1)
  have hSeries := hs1.hasSum.tendsto_sum_nat.sub hs0.hasSum.tendsto_sum_nat
  have hMain := (((tendsto_log_factorial_centered.neg.add
    (tendsto_nat_mul_log_one_add_div (1 + u))).add
      (tendsto_logGamma_shift_sum hu)).add
        (Real.tendsto_harmonic_sub_log.const_mul (1 / 2 : ℝ)))
  have hMain' : Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, barnesSeriesTerm (u + 1) j) -
        ∑ j ∈ Finset.range n, barnesSeriesTerm u j) atTop
      (𝓝 (-(Real.log (2 * Real.pi) / 2) + (1 + u) +
        (Real.log (Real.Gamma (1 + u)) + u * Real.eulerMascheroniConstant) +
          (1 / 2 : ℝ) * Real.eulerMascheroniConstant)) := by
    apply hMain.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hq : 0 < 1 + (1 + u) / (n : ℝ) := by
      have : 0 < 1 + u := by linarith
      positivity
    have hl : Real.log (1 + u + (n : ℝ)) =
        Real.log (n : ℝ) + Real.log (1 + (1 + u) / (n : ℝ)) := by
      rw [← Real.log_mul hn'.ne' hq.ne']
      congr 1
      field_simp
      ring
    rw [← Finset.sum_sub_distrib, barnesSeriesTerm_partial_shift hu, hl]
    simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.mul_sum, cast_harmonic]
    ring
  have hEqual := tendsto_nhds_unique hSeries hMain'
  dsimp [barnesSeriesTerm] at hEqual
  unfold logBarnesGOneAdd
  nlinarith only [hEqual]

/-- The functional equation of the literal real Weierstrass Barnes function. -/
theorem barnesG_add_one {t : ℝ} (ht : 0 < t) :
    barnesG (t + 1) = Real.Gamma t * barnesG t := by
  have h := logBarnesGOneAdd_add_one (show -1 < t - 1 by linarith)
  have htG : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht
  have he : t - 1 + 1 = t := by ring
  have he' : 1 + (t - 1) = t := by ring
  rw [he, he'] at h
  simp only [barnesG, add_sub_cancel_right]
  rw [h, Real.exp_add, Real.exp_log htG, mul_comm]

@[simp] theorem barnesG_one : barnesG 1 = 1 := by
  simp [barnesG, logBarnesGOneAdd]

theorem barnesG_pos (t : ℝ) : 0 < barnesG t := Real.exp_pos _

end JointMoments
