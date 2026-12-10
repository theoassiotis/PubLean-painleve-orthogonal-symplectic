module

public import SineBetaBKT.EntranceEstimate
public import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-! Entrance estimates for the physical Fourier moments in the proof of (41). -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaBKT.Fourier

open Complex

/-- The unit-circle phase at angle θ. -/
noncomputable def phase (θ : ℝ) : ℂ := Complex.exp (I * (θ : ℂ))

@[simp] theorem norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

theorem phase_pow_eq_exp (θ : ℝ) (n : ℕ) :
    phase θ ^ n = Complex.exp (I * ((n : ℕ) : ℂ) * (θ : ℂ)) := by
  rw [phase, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Only one-time real phase marginals are used by the deterministic entrance comparison. -/
def HasPhaseMarginals (q : ℝ → Modes) : Prop :=
  ∀ x : ℝ, 0 < x → ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    ∀ n : ℕ, q x (n : ℤ) = ∫ θ, phase θ ^ n ∂μ

private theorem integrable_phase_pow (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    Integrable (fun θ => phase θ ^ n) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    (continuous_phase.pow n).aestronglyMeasurable ?_
  exact ae_of_all _ (fun θ => by simp [norm_pow])

private theorem norm_phase_sub_one_sq (θ : ℝ) :
    ‖phase θ - 1‖ ^ 2 = 2 * (1 - (phase θ).re) := by
  have h : Complex.normSq (phase θ) = 1 := by simpa using
    (Complex.sq_norm (phase θ)).symm
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im, sub_zero] at h ⊢
  nlinarith

private theorem expected_phase_distance_le {q : ℝ → Modes} {x : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : q x 1 = ∫ θ, phase θ ∂μ) :
    (∫ θ, ‖phase θ - 1‖ ∂μ) ≤ Real.sqrt (2 * firstDeficit q x) := by
  have hcont : Continuous (fun θ => ‖phase θ - 1‖) := (continuous_phase.sub continuous_const).norm
  have hb (θ : ℝ) : ‖phase θ - 1‖ ≤ 2 := by
    simpa [one_add_one_eq_two] using norm_sub_le (phase θ) 1
  have hdist : Integrable (fun θ => ‖phase θ - 1‖) μ := by
    refine (integrable_const (μ := μ) (2 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    exact ae_of_all _ (fun θ => by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hb θ)
  have hsq : Integrable (fun θ => ‖phase θ - 1‖ ^ 2) μ := by
    refine (integrable_const (μ := μ) (4 : ℝ)).mono' (hcont.pow 2).aestronglyMeasurable ?_
    refine ae_of_all _ (fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hb θ, norm_nonneg (phase θ - 1), mul_nonneg (norm_nonneg (phase θ - 1)) (sub_nonneg.mpr (hb θ))]
  have hj := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    ((continuous_id.pow 2).continuousOn) isClosed_Ici (ae_of_all μ (fun θ => norm_nonneg (phase θ - 1)))
    hdist hsq
  change (∫ θ, ‖phase θ - 1‖ ∂μ) ^ 2 ≤ ∫ θ, ‖phase θ - 1‖ ^ 2 ∂μ at hj
  simp_rw [norm_phase_sub_one_sq] at hj
  have hp : Integrable phase μ := by simpa using integrable_phase_pow μ 1
  have hreal := Complex.reCLM.integrable_comp hp
  rw [integral_const_mul] at hj
  change _ ≤ 2 * ∫ θ, 1 - Complex.reCLM (phase θ) ∂μ at hj
  rw [integral_sub (integrable_const _) hreal] at hj
  rw [Complex.reCLM.integral_comp_comm hp, ← hm] at hj
  simp only [integral_const, probReal_univ, one_smul, Complex.reCLM_apply] at hj
  exact Real.le_sqrt_of_sq_le hj

/-- The phase-moment difference bound preceding (41) in the proof of Lemma 4.1. -/
theorem norm_adjacent_moment_sub_le {q : ℝ → Modes} (hm : HasPhaseMarginals q) {x : ℝ}
    (hx : 0 < x) (hh : firstDeficit q x ≤ x ^ 2 / 2) (n : ℕ) :
    ‖q x ((n : ℤ) + 1) - q x (n : ℤ)‖ ≤ x := by
  obtain ⟨μ, hμ, hq⟩ := hm x hx
  let _ : IsProbabilityMeasure μ := hμ
  have hq1 : q x 1 = ∫ θ, phase θ ∂μ := by simpa using hq 1
  have hdist := expected_phase_distance_le hq1
  have hroot : Real.sqrt (2 * firstDeficit q x) ≤ x := by
    calc
      _ ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = x := Real.sqrt_sq hx.le
  rw [← Int.natCast_succ, hq, hq, ← integral_sub (integrable_phase_pow μ (n + 1)) (integrable_phase_pow μ n)]
  calc
    _ ≤ ∫ θ, ‖phase θ ^ (n + 1) - phase θ ^ n‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ θ, ‖phase θ - 1‖ ∂μ := by
      congr 1
      funext θ
      rw [pow_succ, ← mul_sub_one, norm_mul, norm_pow, norm_phase, one_pow, one_mul]
    _ ≤ x := hdist.trans hroot

/-- The entrance bound for any nonnegative mode, preceding (41). -/
theorem norm_moment_sub_one_le {q : ℝ → Modes} (hm : HasPhaseMarginals q) {x : ℝ}
    (hx : 0 < x) (hh : firstDeficit q x ≤ x ^ 2 / 2) (n : ℕ) :
    ‖q x (n : ℤ) - 1‖ ≤ n * x := by
  induction n with
  | zero =>
      obtain ⟨μ, hμ, hq⟩ := hm x hx
      let _ : IsProbabilityMeasure μ := hμ
      have hq0 : q x 0 = 1 := by simpa using hq 0
      simp [hq0]
  | succ n ih =>
      have h := norm_adjacent_moment_sub_le hm hx hh n
      rw [Int.natCast_succ, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ ‖q x ((n : ℤ) + 1) - q x (n : ℤ)‖ + ‖q x (n : ℤ) - 1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ x + n * x := add_le_add h ih
        _ = (↑n + 1) * x := by ring

end SineBetaBKT.Fourier
