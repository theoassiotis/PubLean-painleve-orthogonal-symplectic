module

public import SineBetaBKT.FiniteResolvent
public import SineBetaBKT.PhysicalComparison
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite entrance trajectories of (32), constructed by their convergent time power series.
For positive power m the recurrence uses the nonsingular resolvent m I - H. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.FiniteEnergy

open Complex Fourier Filter Set
open scoped BigOperators Matrix Topology

/-- The projected angular entrance vector. -/
noncomputable def entranceCoordinates (a : ℂ) (N : ℕ) : Coordinates N :=
  fun i => entranceFourierWeight a ((i.val : ℤ) + 1)

/-- The diagonal drift i times the physical-mode index. -/
noncomputable def drift (N : ℕ) (u : Coordinates N) : Coordinates N :=
  fun i => I * ((i.val : ℂ) + 1) * u i

theorem finiteNorm_drift_le (N : ℕ) (u : Coordinates N) :
    finiteNorm N (extend (drift N u)) ≤ ((N : ℝ) + 1) * finiteNorm N (extend u) := by
  apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by
    exact mul_nonneg (by positivity) (finiteNorm_nonneg _ _))
  rw [mul_pow, sq_finiteNorm, sq_finiteNorm, normSq, normSq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  let i : Fin (N + 1) := ⟨k, Finset.mem_range.mp hk⟩
  rw [show k = i.val from rfl, extend_apply, extend_apply]
  have hk' : (i.val : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)
  rw [← Complex.sq_norm, ← Complex.sq_norm]
  have hnorm : ‖drift N u i‖ = ((i.val : ℝ) + 1) * ‖u i‖ := by
    rw [drift, norm_mul, norm_mul, norm_I, one_mul, ← Nat.cast_succ,
      Complex.norm_natCast, Nat.cast_succ]
  rw [hnorm, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk' 2) (sq_nonneg _)

theorem finiteNorm_drift_entrance_le {a : ℂ} (ha : a ∈ continuationDomain) (N : ℕ) :
    finiteNorm N (extend (drift N (entranceCoordinates a N))) ≤ ‖a‖ := by
  apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _)
  rw [sq_finiteNorm, normSq]
  let e : ℕ ↪ ℤ := ⟨fun k => (k : ℤ) + 1, by
    intro i j h
    change (i : ℤ) + 1 = (j : ℤ) + 1 at h
    omega⟩
  have hb := entranceFourierWeight_weighted_l2_bound ha ((Finset.range (N + 1)).map e)
  rw [Finset.sum_map] at hb
  refine (Finset.sum_le_sum (fun k hk => ?_)).trans hb
  let i : Fin (N + 1) := ⟨k, Finset.mem_range.mp hk⟩
  rw [show k = i.val from rfl, extend_apply, ← Complex.sq_norm]
  have hnorm : ‖drift N (entranceCoordinates a N) i‖ =
      ((i.val : ℝ) + 1) * ‖entranceFourierWeight a ((i.val : ℤ) + 1)‖ := by
    rw [drift, norm_mul, norm_mul, norm_I, one_mul, ← Nat.cast_succ,
      Complex.norm_natCast, Nat.cast_succ]
    rfl
  rw [hnorm, mul_pow]
  change _ ≤ (↑((i.val : ℤ) + 1) : ℝ) ^ 2 *
    ‖entranceFourierWeight a ((i.val : ℤ) + 1)‖ ^ 2
  simp

/-- Power coefficients from the entrance value and the Euler recurrence. -/
noncomputable def timeCoefficient (a : ℂ) (N : ℕ) : ℕ → Coordinates N
  | 0 => entranceCoordinates a N
  | n + 1 => applyResolvent a N (n + 1) (drift N (timeCoefficient a N n))

theorem differentiableOn_timeCoefficient (N m : ℕ) (i : Fin (N + 1)) :
    DifferentiableOn ℂ (fun a => timeCoefficient a N m i) continuationDomain := by
  induction m generalizing i with
  | zero =>
      exact (analyticOnNhd_entranceFourierWeight ((i.val : ℤ) + 1)).differentiableOn
  | succ m ih =>
      apply differentiableOn_applyResolvent N (m + 1) (by omega)
      intro j
      exact (ih j).const_mul (I * ((j.val : ℂ) + 1))

theorem timeCoefficient_recurrence {a : ℂ} (ha : a ∈ continuationDomain) (N m : ℕ)
    (i : Fin (N + 1)) :
    ((m : ℂ) + 1) * timeCoefficient a N (m + 1) i -
      hierarchy a N (extend (timeCoefficient a N (m + 1))) i.val =
        drift N (timeCoefficient a N m) i := by
  have h := congrFun (resolventMatrix_mulVec_applyResolvent ha N (m + 1)
    (by omega) (drift N (timeCoefficient a N m))) i
  rw [resolventMatrix_mulVec] at h
  simpa only [timeCoefficient, Nat.cast_add, Nat.cast_one] using h

noncomputable def coefficientBound (a : ℂ) : ℝ := ‖a‖ / (1 - kappa a)

theorem coefficientBound_nonneg {a : ℂ} (ha : a ∈ continuationDomain) :
    0 ≤ coefficientBound a :=
  div_nonneg (norm_nonneg _) (sub_nonneg.mpr (kappa_lt_one_of_mem ha).le)

theorem finiteNorm_timeCoefficient_le {a : ℂ} (ha : a ∈ continuationDomain) (N n : ℕ) :
    finiteNorm N (extend (timeCoefficient a N (n + 1))) ≤
      coefficientBound a * (((N : ℝ) + 1) ^ n / n.factorial) := by
  induction n with
  | zero =>
      have hgap : 0 ≤ ((1 : ℕ) : ℝ) - kappa a := by
        simpa using sub_nonneg.mpr (kappa_lt_one_of_mem ha).le
      simpa [timeCoefficient, coefficientBound] using
        (finiteNorm_applyResolvent_le ha N 1 (by omega) (drift N (entranceCoordinates a N))).trans
          (div_le_div_of_nonneg_right (finiteNorm_drift_entrance_le ha N)
            hgap)
  | succ n ih =>
      change finiteNorm N (extend (applyResolvent a N (n + 1 + 1)
        (drift N (timeCoefficient a N (n + 1))))) ≤ _
      have hgap := kappa_lt_one_of_mem ha
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hden : (n : ℝ) + 1 ≤ ((n + 1 + 1 : ℕ) : ℝ) - kappa a := by
        push_cast
        linarith
      calc
        _ ≤ finiteNorm N (extend (drift N (timeCoefficient a N (n + 1)))) /
            (((n + 1 + 1 : ℕ) : ℝ) - kappa a) :=
          finiteNorm_applyResolvent_le ha N _ (by omega) _
        _ ≤ (((N : ℝ) + 1) * finiteNorm N (extend (timeCoefficient a N (n + 1)))) /
            (((n + 1 + 1 : ℕ) : ℝ) - kappa a) :=
          div_le_div_of_nonneg_right (finiteNorm_drift_le _ _) (hn.le.trans hden)
        _ ≤ (((N : ℝ) + 1) * finiteNorm N (extend (timeCoefficient a N (n + 1)))) /
            ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) (finiteNorm_nonneg _ _)) hn hden
        _ ≤ (((N : ℝ) + 1) * (coefficientBound a * (((N : ℝ) + 1) ^ n / n.factorial))) /
            ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ih (by positivity)) hn.le
        _ = _ := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          have hf : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hn.ne', hf]

theorem norm_timeCoefficient_le {a : ℂ} (ha : a ∈ continuationDomain)
    (N n : ℕ) (i : Fin (N + 1)) :
    ‖timeCoefficient a N (n + 1) i‖ ≤
      coefficientBound a * (((N : ℝ) + 1) ^ n / n.factorial) := by
  have h := norm_le_finiteNorm (Nat.le_of_lt_succ i.isLt) (extend (timeCoefficient a N (n + 1)))
  rw [extend_apply] at h
  exact h.trans (finiteNorm_timeCoefficient_le ha N n)

noncomputable def trajectoryCoordinates (a : ℂ) (N : ℕ) (x : ℝ) : Coordinates N :=
  fun i => entranceCoordinates a N i + ∑' n : ℕ, (x : ℂ) ^ (n + 1) * timeCoefficient a N (n + 1) i

noncomputable def finiteTrajectory (a : ℂ) (N : ℕ) (x : ℝ) : ℕ → ℂ :=
  extend (trajectoryCoordinates a N x)

theorem finiteTrajectory_apply {a : ℂ} {N k : ℕ} (hk : k ≤ N) (x : ℝ) :
    finiteTrajectory a N x k = trajectoryCoordinates a N x ⟨k, Nat.lt_succ_of_le hk⟩ :=
  dite_eq_left (Nat.lt_succ_of_le hk)

theorem summable_time_series {a : ℂ} (ha : a ∈ continuationDomain)
    (N : ℕ) (x : ℝ) (i : Fin (N + 1)) :
    Summable (fun n : ℕ => (x : ℂ) ^ (n + 1) * timeCoefficient a N (n + 1) i) := by
  refine .of_norm_bounded ((Real.summable_pow_div_factorial
    (|x| * ((N : ℝ) + 1))).mul_left (|x| * coefficientBound a)) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_succ]
  calc
    _ ≤ (|x| ^ n * |x|) *
        (coefficientBound a * (((N : ℝ) + 1) ^ n / n.factorial)) :=
      mul_le_mul_of_nonneg_left (norm_timeCoefficient_le ha N n i) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem differentiableOn_trajectoryCoordinates (N : ℕ) (x : ℝ) (i : Fin (N + 1)) :
    DifferentiableOn ℂ (fun a => trajectoryCoordinates a N x i) continuationDomain := by
  apply DifferentiableOn.fun_add (differentiableOn_timeCoefficient N 0 i)
  intro a ha
  have hane : a ≠ 0 := by
    change 1 < a.re at ha
    intro h
    norm_num [h] at ha
  have hc : ContinuousAt coefficientBound a := by
    unfold coefficientBound kappa
    fun_prop (disch := first | exact hane | linarith [(inv_re_bounds ha).1])
  have h₁ := hc.eventually_lt continuousAt_const
    (show coefficientBound a < coefficientBound a + 1 by linarith)
  have h₂ := isOpen_continuationDomain.mem_nhds ha
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
  have hdomain : Metric.ball a ε ⊆ continuationDomain := fun _ hz => (hball hz).2
  refine (differentiableOn_tsum_of_summable_norm
    ((Real.summable_pow_div_factorial (|x| * ((N : ℝ) + 1))).mul_left
      (|x| * (coefficientBound a + 1)))
    (fun n => ((differentiableOn_timeCoefficient N (n + 1) i).mono hdomain).const_mul _)
    Metric.isOpen_ball (fun n z hz => ?_)
    a (Metric.mem_ball_self hε)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)) |>.differentiableWithinAt
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_succ]
  calc
    _ ≤ (|x| ^ n * |x|) *
        (coefficientBound z * (((N : ℝ) + 1) ^ n / n.factorial)) :=
      mul_le_mul_of_nonneg_left (norm_timeCoefficient_le (hdomain hz) N n i) (by positivity)
    _ ≤ (|x| ^ n * |x|) *
        ((coefficientBound a + 1) * (((N : ℝ) + 1) ^ n / n.factorial)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hball hz).1.le (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring


/-- The derivative term corresponding to the (n+1)st power. -/
noncomputable def timeDerivativeTerm (a : ℂ) (N : ℕ) (i : Fin (N + 1)) (n : ℕ) (x : ℝ) : ℂ :=
  ((n : ℂ) + 1) * (x : ℂ) ^ n * timeCoefficient a N (n + 1) i

private theorem nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      omega

theorem norm_timeDerivativeTerm_le {a : ℂ} (ha : a ∈ continuationDomain)
    (N : ℕ) (i : Fin (N + 1)) (n : ℕ) {x B : ℝ} (hx : |x| ≤ B) :
    ‖timeDerivativeTerm a N i n x‖ ≤
      coefficientBound a * ((2 * B * ((N : ℝ) + 1)) ^ n / n.factorial) := by
  have hB := (abs_nonneg x).trans hx
  have hn : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast nat_succ_le_two_pow n
  rw [timeDerivativeTerm, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  calc
    _ ≤ ((n : ℝ) + 1) * |x| ^ n *
        (coefficientBound a * (((N : ℝ) + 1) ^ n / n.factorial)) :=
      mul_le_mul_of_nonneg_left (norm_timeCoefficient_le ha N n i) (by positivity)
    _ ≤ (2 : ℝ) ^ n * B ^ n *
        (coefficientBound a * (((N : ℝ) + 1) ^ n / n.factorial)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hn (pow_le_pow_left₀ (abs_nonneg x) hx n) (by positivity) (by positivity))
        (mul_nonneg (coefficientBound_nonneg ha) (by positivity))
    _ = _ := by simp only [mul_pow]; ring

theorem summable_timeDerivativeTerm {a : ℂ} (ha : a ∈ continuationDomain)
    (N : ℕ) (i : Fin (N + 1)) (x : ℝ) :
    Summable (fun n => timeDerivativeTerm a N i n x) :=
  .of_norm_bounded ((Real.summable_pow_div_factorial
    (2 * |x| * ((N : ℝ) + 1))).mul_left (coefficientBound a))
      (fun n => norm_timeDerivativeTerm_le ha N i n le_rfl)

theorem hasDerivAt_trajectoryCoordinates {a : ℂ} (ha : a ∈ continuationDomain)
    (N : ℕ) (i : Fin (N + 1)) (x : ℝ) :
    HasDerivAt (fun y => trajectoryCoordinates a N y i)
      (∑' n, timeDerivativeTerm a N i n x) x := by
  let B := |x| + 1
  have hx : x ∈ Ioo (-B) B := abs_lt.mp (lt_add_one _)
  have h := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
    ((Real.summable_pow_div_factorial (2 * B * ((N : ℝ) + 1))).mul_left (coefficientBound a))
    isOpen_Ioo isPreconnected_Ioo (g := fun n y =>
      (y : ℂ) ^ (n + 1) * timeCoefficient a N (n + 1) i)
    (g' := fun n y => timeDerivativeTerm a N i n y)
    (fun n y _ => ?_) (fun n y hy =>
      norm_timeDerivativeTerm_le ha N i n ((abs_lt.mpr hy).le))
    hx (summable_time_series ha N x i) hx
  · exact h.const_add (entranceCoordinates a N i)
  · simpa only [timeDerivativeTerm, Nat.add_sub_cancel, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one] using
      (((hasDerivAt_pow (n + 1) y).ofReal_comp).mul_const (timeCoefficient a N (n + 1) i))


private theorem summable_coefficient_power {a : ℂ} (ha : a ∈ continuationDomain)
    (N : ℕ) (x : ℝ) (i : Fin (N + 1)) :
    Summable (fun n => (x : ℂ) ^ n * timeCoefficient a N n i) :=
  (summable_nat_add_iff 1).mp (summable_time_series ha N x i)

private theorem trajectory_eq_tsum {a : ℂ} (ha : a ∈ continuationDomain)
    (N : ℕ) (x : ℝ) (i : Fin (N + 1)) :
    (∑' n, (x : ℂ) ^ n * timeCoefficient a N n i) = trajectoryCoordinates a N x i := by
  rw [(summable_coefficient_power ha N x i).tsum_eq_zero_add, pow_zero, one_mul]
  rfl

private theorem trajectory_slope_identity {a : ℂ} (ha : a ∈ continuationDomain)
    (N : ℕ) (i : Fin (N + 1)) {x : ℝ} (hx : 0 < x) :
    (∑' n, timeDerivativeTerm a N i n x) =
      homogeneousSlope a N x (finiteTrajectory a N x) i.val +
        finiteEntranceSource a x i.val := by
  let terms : ℕ → Coordinates N := fun n => (x : ℂ) ^ (n + 1) • timeCoefficient a N (n + 1)
  have hterms : Summable terms := Pi.summable.mpr (fun j => summable_time_series ha N x j)
  let H := LinearMap.toContinuousLinearMap (hierarchyLinear a N)
  have hH (v : Coordinates N) (j : Fin (N + 1)) :
      H v j = hierarchy a N (extend v) j.val := rfl
  have hZ : trajectoryCoordinates a N x = entranceCoordinates a N + ∑' n, terms n := by
    funext j
    rw [Pi.add_apply, Pi.tsum_apply hterms]
    rfl
  have hb : H (entranceCoordinates a N) i + entranceForcing a i.val = 0 := by
    rw [hH]
    have hcongr (k : ℕ) (hk : k < N + 1) :
        extend (entranceCoordinates a N) k = projectModes (entranceFourierWeight a) k :=
      dite_eq_left hk
    have hrow :
        hierarchy a N (extend (entranceCoordinates a N)) i.val =
          hierarchy a N (projectModes (entranceFourierWeight a)) i.val := by
      simp only [hierarchy, hcongr _ i.isLt]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j hj => by
          rw [hcongr _ (by have := Finset.mem_range.mp hj; omega)]
      · exact Finset.sum_congr rfl fun j hj => by
          rw [hcongr _ (by have := Finset.mem_range.mp hj; omega)]
    rw [hrow]
    exact finite_entrance_balance ha N i.val (Nat.le_of_lt_succ i.isLt)
  have hHsum : Summable (fun n => H (terms n)) :=
    hterms.map H.toAddMonoidHom H.continuous
  have hh : hierarchy a N (finiteTrajectory a N x) i.val + entranceForcing a i.val =
      ∑' n, H (terms n) i := by
    rw [finiteTrajectory, ← hH, hZ, map_add, H.map_tsum hterms, Pi.add_apply,
      Pi.tsum_apply hHsum, add_right_comm, hb, zero_add]
  have hc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  apply (mul_right_inj' hc).mp
  rw [← (summable_timeDerivativeTerm ha N i x).tsum_mul_left]
  have hHr (n : ℕ) :
      H (terms n) i + ((x : ℂ) ^ n * drift N (timeCoefficient a N n) i) * (x : ℂ) =
        (x : ℂ) * timeDerivativeTerm a N i n x := by
    have h := timeCoefficient_recurrence ha N n i
    dsimp only [terms]
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hH, timeDerivativeTerm, pow_succ]
    linear_combination -((x : ℂ) ^ n * (x : ℂ)) * h
  simp_rw [← hHr]
  let v := fun n : ℕ => (x : ℂ) ^ n * timeCoefficient a N n i
  have hv : Summable v := summable_coefficient_power ha N x i
  have hterm (n : ℕ) :
      (x : ℂ) ^ n * drift N (timeCoefficient a N n) i * (x : ℂ) =
        ((x : ℂ) * (I * ((i.val : ℂ) + 1))) * v n := by
    unfold drift v
    ring
  simp_rw [hterm]
  rw [(Pi.summable.mp hHsum i).tsum_add (hv.mul_left _), hv.tsum_mul_left,
    show (∑' n, v n) = trajectoryCoordinates a N x i from trajectory_eq_tsum ha N x i,
    ← hh, homogeneousSlope, finiteEntranceSource]
  rw [show finiteTrajectory a N x i.val = trajectoryCoordinates a N x i from
    extend_apply _ i]
  field_simp [hc]
  ring

/-- The trajectory defined by the convergent series satisfies (32) at every positive time. -/
theorem hasInhomogeneousDerivAt_finiteTrajectory {a : ℂ} (ha : a ∈ continuationDomain)
    (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasInhomogeneousDerivAt a N (finiteEntranceSource a) (finiteTrajectory a N) x := by
  intro k hk
  let i : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  simp_rw [finiteTrajectory_apply hk]
  have h := hasDerivAt_trajectoryCoordinates ha N i x
  rwa [trajectory_slope_identity ha N i hx] at h

theorem finiteTrajectory_zero {a : ℂ} {N k : ℕ} (hk : k ≤ N) :
    finiteTrajectory a N 0 k = projectModes (entranceFourierWeight a) k := by
  rw [finiteTrajectory_apply hk, trajectoryCoordinates, entranceCoordinates, projectModes]
  simp

theorem differentiableOn_finiteTrajectory (N : ℕ) (x : ℝ) (k : ℕ) :
    DifferentiableOn ℂ (fun a => finiteTrajectory a N x k) continuationDomain := by
  by_cases hk : k ≤ N
  · simp_rw [finiteTrajectory_apply hk]
    exact differentiableOn_trajectoryCoordinates N x _
  · have h (a : ℂ) : finiteTrajectory a N x k = 0 := by
      simp [finiteTrajectory, extend, show ¬ k < N + 1 by omega]
    simp_rw [h]
    exact differentiableOn_const _

end SineBetaBKT.FiniteEnergy
