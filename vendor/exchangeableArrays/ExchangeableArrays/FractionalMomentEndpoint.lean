import ExchangeableArrays.SectionFourPainleve
import ExchangeableArrays.FractionalMomentDefinitions

/-! The first right derivative at zero of the squared second-power Fourier moment
at parameter two. The proof uses the analytic extension of the positive-time
Bessel determinant. -/

open Asymptotics Filter Finset MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace ExchangeableArrays

noncomputable section

private def scaledBessel (m : ℕ) (t : ℝ) : ℝ :=
  DistinguishedPainleve.modifiedBesselSeries m (2*t)

private def scaledBesselCoeff (m n : ℕ) : ℝ :=
  (2 : ℝ)^n / ((n.factorial : ℝ) * ((n+m).factorial : ℝ))

private theorem scaledBessel_eq_sum (m : ℕ) :
    scaledBessel m = (FormalMultilinearSeries.ofScalars ℝ (scaledBesselCoeff m)).sum := by
  funext t
  rw [show (FormalMultilinearSeries.ofScalars ℝ (scaledBesselCoeff m)).sum t =
      ∑' n, scaledBesselCoeff m n • t^n from FormalMultilinearSeries.ofScalars_sum_eq _ _]
  unfold scaledBessel DistinguishedPainleve.modifiedBesselSeries
  apply tsum_congr
  intro n
  simp only [scaledBesselCoeff, mul_pow, smul_eq_mul]
  ring

private theorem scaledBessel_hasFPowerSeriesOnBall (m : ℕ) :
    HasFPowerSeriesOnBall (scaledBessel m)
      (FormalMultilinearSeries.ofScalars ℝ (scaledBesselCoeff m)) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℝ (scaledBesselCoeff m)
  have hr : p.radius = ⊤ := by
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    apply Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      (Real.summable_pow_div_factorial (2*(r : ℝ)))
    intro n
    rw [show ‖p n‖ = ‖scaledBesselCoeff m n‖ from FormalMultilinearSeries.ofScalars_norm _ _ _]
    have hn : (0 : ℝ) < n.factorial := by positivity
    have hm : (1 : ℝ) ≤ (n+m).factorial := by
      exact_mod_cast (Nat.factorial_pos (n+m))
    rw [Real.norm_of_nonneg (by unfold scaledBesselCoeff; positivity), scaledBesselCoeff, mul_pow]
    calc
      _ ≤ (2 : ℝ)^n / (n.factorial : ℝ) * (r : ℝ)^n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) hn (le_mul_of_one_le_right hn.le hm)
      _ = _ := by ring
  rw [← hr, scaledBessel_eq_sum]
  exact p.hasFPowerSeriesOnBall (by simp [hr])

private theorem contDiff_scaledBessel (m : ℕ) (n : ℕ∞ω) : ContDiff ℝ n (scaledBessel m) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact ((scaledBessel_hasFPowerSeriesOnBall m).analyticAt_of_mem
    (show t ∈ Metric.eball (0 : ℝ) ⊤ by simp)).contDiffAt

private theorem iteratedDeriv_scaledBessel_zero (m n : ℕ) :
    iteratedDeriv n (scaledBessel m) 0 = (n.factorial : ℝ) * scaledBesselCoeff m n := by
  have h := (scaledBessel_hasFPowerSeriesOnBall m).factorial_smul (1 : ℝ) n
  simpa only [iteratedDeriv, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul,
    mul_one, nsmul_eq_mul] using h.symm

private def phiTwoExtension (t : ℝ) : ℝ :=
  -12 * (Real.exp (-t) * (scaledBessel 1 t * scaledBessel 3 t - scaledBessel 2 t * scaledBessel 2 t))

private theorem barnesConstant_two : JointMoments.barnesConstant 2 = 1/12 := by
  have h := DistinguishedPainleve.det_modifiedBesselSeries_zero 2
  norm_num [Matrix.det_fin_two, DistinguishedPainleve.modifiedBesselSeries_zero,
    Nat.factorial] at h
  linarith

private theorem phiTwoExtension_eq (t : ℝ) (ht : 0 ≤ t) :
    Proposal.limitPhi 2 (by norm_num) t = (phiTwoExtension t : ℂ) := by
  have h := proposal_limitPhi_integer_besselSeries 2 (by decide) t
  norm_num only [Nat.cast_ofNat] at h
  rw [barnesConstant_two, abs_of_nonneg ht, Matrix.det_fin_two] at h
  rw [h]
  congr 1
  norm_num [phiTwoExtension, scaledBessel, Matrix.of_apply]
  ring

private theorem contDiff_phiTwoExtension (n : ℕ∞ω) : ContDiff ℝ n phiTwoExtension := by
  unfold phiTwoExtension
  exact contDiff_const.mul ((Real.contDiff_exp.comp contDiff_id.neg).mul
    (((contDiff_scaledBessel 1 n).mul (contDiff_scaledBessel 3 n)).sub
      ((contDiff_scaledBessel 2 n).mul (contDiff_scaledBessel 2 n))))

private theorem iteratedDeriv_phiTwoExtension_formula (n : ℕ) :
    iteratedDeriv n phiTwoExtension 0 =
      -12 * ∑ i ∈ range (n+1), (n.choose i : ℝ) * (-1)^i *
        ((∑ j ∈ range (n-i+1), ((n-i).choose j : ℝ) *
            ((j.factorial : ℝ) * scaledBesselCoeff 1 j) *
            ((((n-i-j).factorial : ℕ) : ℝ) * scaledBesselCoeff 3 (n-i-j))) -
          ∑ j ∈ range (n-i+1), ((n-i).choose j : ℝ) *
            ((j.factorial : ℝ) * scaledBesselCoeff 2 j) *
            ((((n-i-j).factorial : ℕ) : ℝ) * scaledBesselCoeff 2 (n-i-j))) := by
  have hB (m k : ℕ) : ContDiffAt ℝ k (scaledBessel m) 0 := (contDiff_scaledBessel m k).contDiffAt
  let A : ℝ → ℝ := fun t => scaledBessel 1 t * scaledBessel 3 t
  let B : ℝ → ℝ := fun t => scaledBessel 2 t * scaledBessel 2 t
  have hA (k : ℕ) : ContDiffAt ℝ k A 0 := (hB 1 k).mul (hB 3 k)
  have hB' (k : ℕ) : ContDiffAt ℝ k B 0 := (hB 2 k).mul (hB 2 k)
  have hExp : ContDiffAt ℝ n (fun t : ℝ => Real.exp (-1*t)) 0 := by
    fun_prop
  have hExt : phiTwoExtension = fun t => -12*(Real.exp (-1*t)*(A t-B t)) := by
    funext t
    simp [phiTwoExtension, A, B]
  rw [hExt, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hExp ((hA n).sub (hB' n))]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [iteratedDeriv_exp_const_mul]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [iteratedDeriv_fun_sub (hA (n-i)) (hB' (n-i))]
  dsimp only [A, B]
  rw [iteratedDeriv_fun_mul (hB 1 (n-i)) (hB 3 (n-i)),
    iteratedDeriv_fun_mul (hB 2 (n-i)) (hB 2 (n-i))]
  simp only [iteratedDeriv_scaledBessel_zero, Nat.sub_sub]

private def phiTwoDerivativeAtZero : ℕ → ℝ
  | 0 => 1
  | 2 => -1/15
  | 4 => 1/35
  | 5 => -1/45
  | _ => 0

private theorem iteratedDeriv_phiTwoExtension_zero (n : ℕ) (hn : n ≤ 5) :
    iteratedDeriv n phiTwoExtension 0 = phiTwoDerivativeAtZero n := by
  rw [iteratedDeriv_phiTwoExtension_formula]
  interval_cases n <;>
    norm_num [phiTwoDerivativeAtZero, scaledBesselCoeff, Finset.sum_range_succ, Nat.factorial,
      Nat.choose]

private theorem contDiff_phiTwoIteratedDeriv (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j phiTwoExtension) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using contDiff_phiTwoExtension ∞
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem iteratedDeriv_iteratedDeriv_real (n k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv n (iteratedDeriv k f) = iteratedDeriv (n+k) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private theorem iteratedDeriv_mul_id_zero {f : ℝ → ℝ} {n : ℕ}
    (h : ContDiffAt ℝ n f 0) :
    iteratedDeriv n (fun t => t*f t) 0 = if n = 0 then 0 else (n : ℝ) * iteratedDeriv (n-1) f 0 := by
  have hId : ContDiffAt ℝ n (fun t : ℝ => t) 0 := contDiffAt_id
  rw [iteratedDeriv_fun_mul hId h]
  obtain rfl | hn := eq_or_ne n 0
  · simp [iteratedDeriv_fun_id_zero]
  simp only [ite_eq_right hn]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp [iteratedDeriv_fun_id_zero, Nat.choose_one_right]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]

/-- Multiply by the common denominator before taking the Taylor expansion. -/
private def endpointNumerator (t : ℝ) : ℝ :=
  (2/21)*t^3 - 18*(t*iteratedDeriv 2 phiTwoExtension t) +
    48*iteratedDeriv 1 phiTwoExtension t + 2*(t*phiTwoExtension t)

private theorem contDiff_endpointNumerator (n : ℕ) : ContDiff ℝ n endpointNumerator := by
  have h0 : ContDiff ℝ n phiTwoExtension := contDiff_phiTwoExtension n
  have h1 : ContDiff ℝ n (iteratedDeriv 1 phiTwoExtension) :=
    (contDiff_phiTwoIteratedDeriv 1).of_le (by simp)
  have h2 : ContDiff ℝ n (iteratedDeriv 2 phiTwoExtension) :=
    (contDiff_phiTwoIteratedDeriv 2).of_le (by simp)
  unfold endpointNumerator
  fun_prop

private theorem iteratedDeriv_endpointNumerator_formula (n : ℕ) :
    iteratedDeriv n endpointNumerator 0 =
      (2/21 : ℝ) * (if n = 3 then 6 else 0) -
      18*(if n = 0 then 0 else (n : ℝ)*iteratedDeriv (n-1+2) phiTwoExtension 0) +
      48*iteratedDeriv (n+1) phiTwoExtension 0 +
      2*(if n = 0 then 0 else (n : ℝ)*iteratedDeriv (n-1) phiTwoExtension 0) := by
  have hF : ContDiffAt ℝ n phiTwoExtension 0 := (contDiff_phiTwoExtension n).contDiffAt
  have hD (j : ℕ) : ContDiffAt ℝ n (iteratedDeriv j phiTwoExtension) 0 :=
    ((contDiff_phiTwoIteratedDeriv j).of_le (by simp)).contDiffAt
  have h0 : ContDiffAt ℝ n (fun t : ℝ => (2/21)*t^3) 0 := by fun_prop
  have h1 : ContDiffAt ℝ n (fun t : ℝ => 18*(t*iteratedDeriv 2 phiTwoExtension t)) 0 :=
    contDiffAt_const.mul (contDiffAt_id.mul (hD 2))
  have h2 : ContDiffAt ℝ n (fun t => (48 : ℝ)*iteratedDeriv 1 phiTwoExtension t) 0 :=
    contDiffAt_const.mul (hD 1)
  have h3 : ContDiffAt ℝ n (fun t => (2 : ℝ)*(t*phiTwoExtension t)) 0 :=
    contDiffAt_const.mul (contDiffAt_id.mul hF)
  unfold endpointNumerator
  rw [iteratedDeriv_fun_add ((h0.sub h1).add h2) h3,
    iteratedDeriv_fun_add (h0.sub h1) h2, iteratedDeriv_fun_sub h0 h1]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_mul_id_zero (hD 2),
    iteratedDeriv_mul_id_zero hF, iteratedDeriv_iteratedDeriv_real, iteratedDeriv_fun_pow_zero]
  norm_num

private theorem iteratedDeriv_endpointNumerator_zero (n : ℕ) (hn : n ≤ 4) :
    iteratedDeriv n endpointNumerator 0 = if n = 4 then 8/15 else 0 := by
  rw [iteratedDeriv_endpointNumerator_formula]
  interval_cases n <;> norm_num [iteratedDeriv_phiTwoExtension_zero, phiTwoDerivativeAtZero]

private theorem taylor_endpointNumerator (t : ℝ) :
    taylorWithinEval endpointNumerator 4 univ 0 t = (1/45 : ℝ)*t^4 := by
  rw [taylor_within_apply]
  simp only [iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
  norm_num [Finset.sum_range_succ, iteratedDeriv_endpointNumerator_zero, Nat.factorial]
  ring

private theorem tendsto_endpointNumerator_div :
    Tendsto (fun t : ℝ => endpointNumerator t / t^4) (𝓝[>] (0 : ℝ)) (𝓝 (1/45)) := by
  have h := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (contDiff_endpointNumerator 4)
  simp only [taylor_endpointNumerator, sub_zero] at h
  have hf : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have h' := (isLittleO_iff_tendsto' (hf.mono fun t ht hz =>
    (pow_ne_zero _ ht.ne' hz).elim)).mp (h.mono nhdsWithin_le_nhds)
  have h'' := h'.add_const (1/45)
  rw [zero_add] at h''
  refine h''.congr' ?_
  filter_upwards [hf] with t ht
  field_simp [ht.ne']
  ring

private theorem iteratedDeriv_complex_phiTwoExtension (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun u => (phiTwoExtension u : ℂ)) t = ((iteratedDeriv n phiTwoExtension t : ℝ) : ℂ) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    rw [funext ih]
    exact (((contDiff_phiTwoIteratedDeriv n).differentiable (by simp) t).hasDerivAt.ofReal_comp).deriv

private theorem fractionalMomentOperator_two_eq_real (t : ℝ) (ht : 0 < t) :
    (fractionalMomentOperator 2 (Proposal.limitPhi 2 (by norm_num)) t).re =
      18 / t^2 * iteratedDeriv 2 phiTwoExtension t - 48 / t^3 * iteratedDeriv 1 phiTwoExtension t -
        2 / t^2 * phiTwoExtension t := by
  have hEq : Set.EqOn (Proposal.limitPhi 2 (by norm_num)) (fun u => (phiTwoExtension u : ℂ))
      (Ioi 0) := fun t ht => phiTwoExtension_eq t (le_of_lt ht)
  have h1 := (hEq.iteratedDeriv_of_isOpen isOpen_Ioi 1 ht).trans (iteratedDeriv_complex_phiTwoExtension 1 t)
  have h2 := (hEq.iteratedDeriv_of_isOpen isOpen_Ioi 2 ht).trans (iteratedDeriv_complex_phiTwoExtension 2 t)
  rw [iteratedDeriv_one] at h1
  unfold fractionalMomentOperator
  rw [h1, h2, hEq ht]
  rw [← Complex.ofReal_re (18 / t^2 * iteratedDeriv 2 phiTwoExtension t -
    48 / t^3 * iteratedDeriv 1 phiTwoExtension t - 2 / t^2 * phiTwoExtension t)]
  congr 1
  push_cast
  norm_num [iteratedDeriv_one]

/-- At parameter two the regularized difference of the paper's operator and
its constant value has a strictly positive linear coefficient at zero. -/
theorem tendsto_fractionalMomentOperator_two_difference_div :
    Tendsto (fun t : ℝ => (2/21 - (fractionalMomentOperator 2 (Proposal.limitPhi 2 (by norm_num)) t).re) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (1/45)) := by
  refine tendsto_endpointNumerator_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [fractionalMomentOperator_two_eq_real t (mem_Ioi.mp ht), endpointNumerator]
  field_simp [(mem_Ioi.mp ht).ne']
  ring

/-- The constant removed in the fractional integral is the actual limit
of the positive-time transform at parameter two. -/
theorem fractionalSecondPowerDensity_two_zero : fractionalSecondPowerDensity 2 0 = 2/21 := by
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := continuous_id.continuousWithinAt
  have h := tendsto_fractionalMomentOperator_two_difference_div.mul hId
  have h' : Tendsto (fun t : ℝ => 2/21 - fractionalSecondPowerDensity 2 t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [fractionalSecondPowerDensity, ite_eq_right (mem_Ioi.mp ht).ne', Nat.cast_ofNat]
    exact div_mul_cancel₀ _ (mem_Ioi.mp ht).ne'
  have h'' := (tendsto_const_nhds (x := (2/21 : ℝ))).sub h'
  rw [sub_zero] at h''
  apply tendsto_nhds_unique (tendsto_fractionalSecondPowerDensity_from_right 2 (by decide))
  simpa only [sub_sub_cancel] using h''

/-- The numerator of the regularized fractional moment at parameter two has
right derivative `1/45` at the origin. -/
theorem tendsto_fractionalMomentDifference_two_div :
    Tendsto (fun t : ℝ => fractionalMomentDifference 2 t / t) (𝓝[>] (0 : ℝ)) (𝓝 (1/45)) := by
  refine tendsto_fractionalMomentOperator_two_difference_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [fractionalMomentDifference, fractionalSecondPowerDensity_two_zero]
  simp only [fractionalSecondPowerDensity, ite_eq_right (mem_Ioi.mp ht).ne', Nat.cast_ofNat]

end

end ExchangeableArrays
