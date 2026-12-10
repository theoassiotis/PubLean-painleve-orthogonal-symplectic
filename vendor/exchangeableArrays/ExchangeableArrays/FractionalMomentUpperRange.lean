import ExchangeableArrays.HuaPickrellExplicitMoments

/-! The upper-range finiteness bound for the fractional moment in
Corollary 1.13, by domination by checked signed integer moments. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace ExchangeableArrays

private theorem proposal_Y_one_eq_neg_q (C : JointMoments.Configuration) :
    Proposal.Y 1 C = -Proposal.q 1 C := by
  rw [proposal_Y_eq_configurationNewton, newtonY_succ _ 0]
  simp [proposal_q_eq_configurationQ]

private theorem proposal_q_two_eq_sq_sub_Y (C : JointMoments.Configuration) :
    Proposal.q 2 C = Proposal.q 1 C ^ 2 - Proposal.Y 2 C := by
  have h1 : newtonY (configurationQ C) 1 = -configurationQ C 1 := by
    simpa only [proposal_Y_eq_configurationNewton, proposal_q_eq_configurationQ] using
      proposal_Y_one_eq_neg_q C
  rw [proposal_Y_eq_configurationNewton, newtonY_succ _ 1, Fin.sum_univ_two]
  norm_num [proposal_q_eq_configurationQ, h1]
  ring

theorem measurable_fractionalSecondMomentObservable (p : ℝ) (hp : 0 ≤ p) :
    Measurable (fun C : JointMoments.Configuration =>
      |Proposal.q 1 C| ^ p * Proposal.q 2 C ^ 2) := by
  have hq (j : ℕ) : Measurable (fun C => Proposal.q j C) := by
    simp_rw [proposal_q_eq_configurationQ]
    exact measurable_configurationQ j
  have ha : Measurable (fun C => |Proposal.q 1 C|) := continuous_abs.measurable.comp (hq 1)
  exact ((Real.continuous_rpow_const hp).measurable.comp ha).mul ((hq 2).pow_const 2)

theorem fractionalSecondMomentObservable_nonneg (p : ℝ) (C : JointMoments.Configuration) :
    0 ≤ |Proposal.q 1 C| ^ p * Proposal.q 2 C ^ 2 :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)

private theorem abs_rpow_le_one_add_sq (x p : ℝ) (hp : 0 ≤ p) (hp₂ : p ≤ 2) :
    |x| ^ p ≤ 1 + x^2 := by
  by_cases h : |x| ≤ 1
  · exact (Real.rpow_le_one (abs_nonneg x) h hp).trans (le_add_of_nonneg_right (sq_nonneg x))
  · have h' := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) hp₂
    rw [Real.rpow_two, sq_abs] at h'
    exact h'.trans (le_add_of_nonneg_left zero_le_one)

private theorem integrable_proposal_Y_pow (s : ℝ) (hs : 0 ≤ s)
    (j r : ℕ) (hr : 0 < r) (hBudget : (r : ℝ) < 2*s+1) :
    Integrable (fun C => Proposal.Y j C ^ r) (Proposal.pointLaw s hs).toMeasure := by
  let n : Fin 1 → ℕ := fun _ => j
  have hn : StrictAnti n := by
    intro i i' h
    exact (h.ne (Subsingleton.elim i i')).elim
  let R : Fin 1 → ℕ := fun _ => r
  have hR : (((∑ i, R i : ℕ) : ℝ)-1)/2 < s := by simp [R]; linarith
  simpa [n, R] using ((theorem1_5 1 n R Nat.one_pos hn (fun _ => hr)).1 s hR hs).2.1

private theorem integrable_proposal_q_one_sq_mul_Y_two_sq (s : ℝ) (hs : 0 ≤ s)
    (hBudget : (4 : ℝ) < 2*s+1) :
    Integrable (fun C => Proposal.q 1 C ^ 2 * Proposal.Y 2 C ^ 2)
      (Proposal.pointLaw s hs).toMeasure := by
  let n : Fin 2 → ℕ := ![2, 1]
  have hn : StrictAnti n := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i
    decide
  let R : Fin 2 → ℕ := fun _ => 2
  have hR : (((∑ i, R i : ℕ) : ℝ)-1)/2 < s := by
    simp [R]
    linarith
  simpa [n, R, Fin.prod_univ_two, proposal_Y_one_eq_neg_q, mul_comm] using
    ((theorem1_5 2 n R (by decide) hn (fun _ => by decide)).1 s hR hs).2.1

/-- The fractional second-power moment is integrable throughout the upper
parameter range, including the endpoint powers zero and two. -/
theorem integrable_fractionalSecondMoment_upperRange (s : ℝ) (hs : 5/2 < s)
    (hs₀ : 0 ≤ s) (p : ℝ) (hp : 0 ≤ p) (hp₂ : p ≤ 2) :
    Integrable (fun C => |Proposal.q 1 C| ^ p * Proposal.q 2 C ^ 2)
      (Proposal.pointLaw s hs₀).toMeasure := by
  have h4 := integrable_proposal_Y_pow s hs₀ 1 4 (by decide) (by norm_num; linarith)
  have h6 := integrable_proposal_Y_pow s hs₀ 1 6 (by decide) (by norm_num; linarith)
  have hY := integrable_proposal_Y_pow s hs₀ 2 2 (by decide) (by norm_num; linarith)
  simp only [proposal_Y_one_eq_neg_q, (show Even (4 : ℕ) by decide).neg_pow,
    (show Even (6 : ℕ) by decide).neg_pow] at h4 h6
  have hMix := integrable_proposal_q_one_sq_mul_Y_two_sq s hs₀ (by linarith)
  have hBound := (((h4.add hY).add h6).add hMix).const_mul 2
  apply hBound.mono' (measurable_fractionalSecondMomentObservable p hp).aestronglyMeasurable
  refine ae_of_all _ fun C => ?_
  rw [Real.norm_of_nonneg (fractionalSecondMomentObservable_nonneg p C)]
  let x := Proposal.q 1 C
  let y := Proposal.Y 2 C
  have hq : Proposal.q 2 C ^ 2 ≤ 2*(x^4+y^2) := by
    rw [proposal_q_two_eq_sq_sub_Y]
    change (x^2-y)^2 ≤ 2*(x^4+y^2)
    nlinarith only [sq_nonneg (x^2+y)]
  calc
    _ ≤ (1+x^2) * Proposal.q 2 C ^ 2 :=
      mul_le_mul_of_nonneg_right (abs_rpow_le_one_add_sq x p hp hp₂) (sq_nonneg _)
    _ ≤ (1+x^2) * (2*(x^4+y^2)) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by dsimp [x, y]; ring

/-- For every integer parameter at least three, the nonnegative extended
moment in Corollary 1.13 is finite. -/
theorem lintegral_fractionalSecondMoment_lt_top (s : ℕ) (hs : 3 ≤ s)
    (p : ℝ) (hp : 0 < p) (hp₂ : p < 2) :
    (∫⁻ C, ENNReal.ofReal (|Proposal.q 1 C| ^ p * Proposal.q 2 C ^ 2)
      ∂(Proposal.pointLaw (s : ℝ) (Nat.cast_nonneg s)).toMeasure) < ∞ := by
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hint := integrable_fractionalSecondMoment_upperRange (s : ℝ) (by linarith)
    (Nat.cast_nonneg s) p hp.le hp₂.le
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    (fractionalSecondMomentObservable_nonneg p))).mp hint.hasFiniteIntegral

end ExchangeableArrays
