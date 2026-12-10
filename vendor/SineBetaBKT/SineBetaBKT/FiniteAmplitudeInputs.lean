module

public import SineBetaBKT.TrajectoryEntrance
public import SineBetaBKT.FiniteLargeTime
public import SineBetaBKT.WeightedCorrection
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rank-uniform bounds and amplitude dynamics of the constructed finite trajectories. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.FiniteEnergy

open Complex Fourier MeasureTheory Set
open scoped BigOperators

/-- The finite effective exponent on the continuation domain. -/
noncomputable def continuationExponent (a : ℂ) : ℂ := 2 / a

theorem re_continuationExponent (a : ℂ) : (continuationExponent a).re = 2 * a⁻¹.re := by
  simp [continuationExponent, div_eq_mul_inv, Complex.mul_re]

theorem norm_inv_le_one {a : ℂ} (ha : a ∈ continuationDomain) : ‖a⁻¹‖ ≤ 1 := by
  have hr : 1 ≤ ‖a‖ := ha.le.trans (Complex.re_le_norm a)
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hr

private def withZerothMode (ψ₀ : ℂ) (u : ℕ → ℂ) (n : ℤ) : ℂ :=
  if n = 0 then ψ₀ else u (n - 1).toNat

private theorem projectModes_withZerothMode (ψ₀ : ℂ) (u : ℕ → ℂ) :
    projectModes (withZerothMode ψ₀ u) = u := by
  funext k
  have hk : (k : ℤ) + 1 ≠ 0 := by omega
  simp [projectModes, withZerothMode, hk]

private theorem finite_row_zero {a : ℂ} (ha : a ∈ continuationDomain) {N : ℕ}
    (hN : 2 ≤ N) (u : ℕ → ℂ) :
    hierarchy a N u 0 + entranceForcing a 0 =
      -continuationExponent a * u 0 - entranceFourierWeight a 0 +
        (1 + continuationExponent a) * u 1 := by
  have hane : a ≠ 0 := by intro h; change 1 < a.re at ha; norm_num [h] at ha
  let z := withZerothMode (entranceFourierWeight a 0) u
  have hz : z 0 = entranceFourierWeight a 0 := by simp [z, withZerothMode]
  have hr := finite_hierarchy_eq_weightedRow hane N 0 (by omega) z hz
  rw [projectModes_withZerothMode] at hr
  rw [hr]
  simp [show (0 : ℕ) ≠ N by omega, weightedRow, weightedDiagonal, weightedLower,
    weightedUpper, continuationExponent, z, withZerothMode]
  field_simp
  ring

private theorem finite_row_one {a : ℂ} (ha : a ∈ continuationDomain) {N : ℕ}
    (hN : 2 ≤ N) (u : ℕ → ℂ) :
    hierarchy a N u 1 + entranceForcing a 1 =
      -4 * continuationExponent a * u 1 +
        (continuationExponent a - 2) * u 0 + (3 * continuationExponent a + 2) * u 2 := by
  have hane : a ≠ 0 := by intro h; change 1 < a.re at ha; norm_num [h] at ha
  let z := withZerothMode (entranceFourierWeight a 0) u
  have hz : z 0 = entranceFourierWeight a 0 := by simp [z, withZerothMode]
  have hr := finite_hierarchy_eq_weightedRow hane N 1 (by omega) z hz
  rw [projectModes_withZerothMode] at hr
  rw [hr]
  norm_num [show (1 : ℕ) ≠ N by omega, weightedRow, weightedDiagonal, weightedLower,
    weightedUpper, continuationExponent, z, withZerothMode]
  field_simp
  ring

noncomputable def finiteCorrectedExpression (a : ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  weightedIntegratingFactor (continuationExponent a) x *
    weightedFirstCorrection (continuationExponent a) (entranceFourierWeight a 0)
      (finiteTrajectory a N) x

theorem hasDerivAt_finiteCorrectedExpression {a : ℂ} (ha : a ∈ continuationDomain)
    {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (finiteCorrectedExpression a N)
      (weightedIntegratingFactor (continuationExponent a - 2) x *
        (I * (continuationExponent a - 1) * entranceFourierWeight a 0 +
          weightedCorrectionForcing (continuationExponent a) (finiteTrajectory a N x))) x := by
  have h := hasInhomogeneousDerivAt_finiteTrajectory ha N hx
  apply hasDerivAt_weightedCorrectedAmplitude hx
  · convert h 0 (by omega) using 1
    simp only [homogeneousSlope, finiteEntranceSource, Nat.cast_zero, zero_add, mul_one]
    linear_combination -(x : ℂ)⁻¹ * finite_row_zero ha hN (finiteTrajectory a N x)
  · convert h 1 (by omega) using 1
    simp only [homogeneousSlope, finiteEntranceSource, Nat.cast_one, one_add_one_eq_two]
    linear_combination -(x : ℂ)⁻¹ * finite_row_one ha hN (finiteTrajectory a N x)

theorem differentiableOn_finiteCorrectedExpression (N : ℕ) (x : ℝ) :
    DifferentiableOn ℂ (fun a => finiteCorrectedExpression a N x) continuationDomain := by
  have hne (a : ℂ) (ha : a ∈ continuationDomain) : a ≠ 0 := by
    intro h
    change 1 < a.re at ha
    norm_num [h] at ha
  have hp : DifferentiableOn ℂ continuationExponent continuationDomain :=
    DifferentiableOn.fun_div (differentiableOn_const 2) differentiableOn_id hne
  have hz := differentiableOn_finiteTrajectory N x
  have hψ := (analyticOnNhd_entranceFourierWeight 0).differentiableOn
  unfold finiteCorrectedExpression weightedIntegratingFactor weightedFirstCorrection timePower
  fun_prop

theorem finiteNorm_entrance_le_one {a : ℂ} (ha : a ∈ continuationDomain) (N : ℕ) :
    finiteNorm N (projectModes (entranceFourierWeight a)) ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num : (0 : ℝ) ≤ 1)
  rw [sq_finiteNorm, normSq]
  let e : ℕ ↪ ℤ := ⟨fun k => (k : ℤ) + 1, by
    intro i j h
    change (i : ℤ) + 1 = (j : ℤ) + 1 at h
    omega⟩
  have h := entranceFourierWeight_l2_bound ha ((Finset.range (N + 1)).map e)
  rw [Finset.sum_map] at h
  change (∑ k ∈ Finset.range (N + 1), ‖entranceFourierWeight a ((k : ℤ) + 1)‖ ^ 2) ≤ 1 at h
  simpa only [one_pow, ← Complex.sq_norm, projectModes] using h

theorem initial_subleading_finiteTrajectory_le {a : ℂ} (ha : a ∈ continuationDomain)
    (N : ℕ) :
    finiteNorm N (subleadingTrajectory (entranceFourierWeight a 0) (finiteTrajectory a N) 1) ≤
      2 + coefficientBound a := by
  let ψ := projectModes (entranceFourierWeight a)
  let c := leadingVector (entranceFourierWeight a 0)
  have hψ := finiteNorm_entrance_le_one ha N
  have hc : finiteNorm N (fun k => -c k) ≤ 1 := by
    have he : (fun k => -c k) = (fun k => (-1 : ℂ) * c k) := by funext k; simp
    rw [he, finiteNorm_const_mul, norm_neg, norm_one, one_mul, finiteNorm_leadingVector]
    exact norm_entranceFourierWeight_le_one ha 0
  have h0 := finiteNorm_trajectory_sub_entrance_le ha N zero_lt_one
  rw [one_mul] at h0
  have he :
      subleadingTrajectory (entranceFourierWeight a 0) (finiteTrajectory a N) 1 =
        fun k => (finiteTrajectory a N 1 k - ψ k) + (ψ k + -c k) := by
    funext k
    simp [subleadingTrajectory, ψ, c]
    ring
  rw [he]
  have hsum := finiteNorm_add_le N (fun k => finiteTrajectory a N 1 k - ψ k)
    (fun k => ψ k + -c k)
  have hsum' := finiteNorm_add_le N ψ (fun k => -c k)
  linarith

theorem continuousOn_coefficientBound : ContinuousOn coefficientBound continuationDomain := by
  intro a ha
  have hane : a ≠ 0 := by intro h; change 1 < a.re at ha; norm_num [h] at ha
  apply ContinuousAt.continuousWithinAt
  unfold coefficientBound kappa
  fun_prop (disch := first | exact hane | linarith [(inv_re_bounds ha).1])

theorem continuousOn_re_inv : ContinuousOn (fun a : ℂ => a⁻¹.re) continuationDomain := by
  apply Complex.continuous_re.comp_continuousOn
  exact continuousOn_id.inv₀ (fun a ha => by
    intro h
    change a = 0 at h
    change 1 < a.re at ha
    norm_num [h] at ha)

/-- Uniform large-time majorants for the constructed solutions on every compact subset of Ω. -/
theorem finiteTrajectory_compact_majorant
    {K : Set ℂ} (hK : IsCompact K) (hΩ : K ⊆ continuationDomain) :
    ∃ C m M : ℝ, 0 ≤ C ∧ 0 < m ∧ M < 1 ∧
      ∀ a ∈ K, ∀ N : ℕ, 2 ≤ N → ∀ x : ℝ, 1 ≤ x →
        x ^ (2 * a⁻¹.re - 2) * finiteNorm N (finiteTrajectory a N x) ≤
          C * largeTimeMajorant m M x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 1, 0, le_rfl, zero_lt_one, zero_lt_one, by simp⟩
  have hcont := continuousOn_re_inv.mono hΩ
  obtain ⟨amin, hamin, hmin⟩ := hK.exists_isMinOn hne hcont
  obtain ⟨amax, hamax, hmax⟩ := hK.exists_isMaxOn hne hcont
  obtain ⟨b, hb⟩ := hK.bddAbove_image (continuousOn_coefficientBound.mono hΩ)
  let B := 2 + max 0 b
  have hB : 0 ≤ B := by dsimp [B]; linarith [le_max_left (0 : ℝ) b]
  refine ⟨B + 6, amin⁻¹.re, amax⁻¹.re, by linarith,
    (inv_re_bounds (hΩ hamin)).1, (inv_re_bounds (hΩ hamax)).2, ?_⟩
  intro a ha N hN x hx
  have ha' := hΩ ha
  have hσ := inv_re_bounds ha'
  have h₀ := initial_subleading_finiteTrajectory_le ha' N
  have h₁ : coefficientBound a ≤ b := hb (mem_image_of_mem _ ha)
  unfold largeTimeMajorant
  rw [← mul_assoc]
  apply weighted_finiteNorm_z_le_majorant hN hx hB hσ.1.le hσ.2.le (hmin ha) (hmax ha)
    (norm_inv_le_one ha') (norm_entranceFourierWeight_le_one ha' 0)
  · intro t ht
    exact hasInhomogeneousDerivAt_finiteTrajectory ha' N (zero_lt_one.trans_le ht.1)
  · dsimp [B]
    linarith [le_max_right (0 : ℝ) b]

/-- The global integrated bound for the constructed trajectories on Re a>3. -/
theorem finiteTrajectory_integrated_degree_five {a : ℂ} (ha : 3 < a.re) {N : ℕ} (hN : 2 ≤ N) :
    IntegrableOn (fun x : ℝ => x ^ (2 * a⁻¹.re - 2) * finiteNorm N (finiteTrajectory a N x)) (Ioi 1) ∧
      (∫ x in Ioi (1 : ℝ), x ^ (2 * a⁻¹.re - 2) * finiteNorm N (finiteTrajectory a N x)) ≤
        100 * (1 + ‖a‖) ^ 5 := by
  have ha' : a ∈ continuationDomain := by change 1 < a.re; linarith
  exact integrated_finiteNorm_z_le_degree_five hN ha
    (norm_entranceFourierWeight_le_one ha' 0)
    (fun _ hx => hasInhomogeneousDerivAt_finiteTrajectory ha' N (zero_lt_one.trans_le hx))
    (initial_subleading_finiteTrajectory_le ha' N)

end SineBetaBKT.FiniteEnergy
