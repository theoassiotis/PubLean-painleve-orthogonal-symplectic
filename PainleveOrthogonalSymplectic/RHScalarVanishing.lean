module

public import PainleveOrthogonalSymplectic.CarlsonHalfPlane
public import PainleveOrthogonalSymplectic.RHUniqueness
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar continuation and Carlson vanishing in Xu--Dai--Zhao,
arXiv:1309.4354v2, (2.30)--(2.34). Full continuous upper and lower traces
are explicit; the argument is performed away from the origin. -/

open Filter Set
open scoped Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic
noncomputable section

/-- The scalar negative-axis jump in (2.30), with the upper trace first. -/
def ScalarNegativeJump (a : ℝ) (gU gL : ℂ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → gU (-(r : ℂ)) = gL (-(r : ℂ)) *
    (rhPhase (-a) * Complex.exp (2 * (Real.sqrt r : ℂ) * Complex.I))

/-- Upper-half continuation of `g(w²)`, reflected through the imaginary axis. -/
def scalarUpperContinuation (a : ℝ) (gU gL : ℂ → ℂ) (w : ℂ) : ℂ :=
  if 0 ≤ w.re then gU (w ^ 2)
  else gL (w ^ 2) * rhPhase (-a) * Complex.exp (2 * w)

/-- Lower-half continuation; the phase is the inverse of the upper phase. -/
def scalarLowerContinuation (a : ℝ) (gU gL : ℂ → ℂ) (w : ℂ) : ℂ :=
  if 0 ≤ w.re then gL (w ^ 2)
  else gU (w ^ 2) * rhPhase a * Complex.exp (2 * w)

/-- The squared-variable continuation (2.31), defined on the slit plane. -/
def scalarContinuation (a : ℝ) (gU gL : ℂ → ℂ) (w : ℂ) : ℂ :=
  if 0 ≤ w.im then scalarUpperContinuation a gU gL w
  else scalarLowerContinuation a gU gL w

private theorem sq_im (w : ℂ) : (w ^ 2).im = 2 * w.re * w.im := by
  simp only [pow_two, Complex.mul_im]
  ring

private theorem sq_re (w : ℂ) : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
  simp only [pow_two, Complex.mul_re]

private theorem sq_eq_neg_im_sq {w : ℂ} (hw : w.re = 0) :
    w ^ 2 = -((w.im ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [sq_re, sq_im, hw]

private theorem eq_im_mul_I {w : ℂ} (hw : w.re = 0) : w = (w.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [hw]

private theorem norm_rhPhase (a : ℝ) : ‖rhPhase a‖ = 1 := by
  simp [rhPhase, Complex.norm_exp]

private theorem phase_exp_cancel (a : ℝ) (w : ℂ) :
    rhPhase (-a) * Complex.exp (-2 * w) * rhPhase a * Complex.exp (2 * w) = 1 := by
  simp only [rhPhase, ← Complex.exp_add]
  convert Complex.exp_zero using 1
  congr 1
  push_cast
  ring

theorem scalar_jump_upper_imaginary {a : ℝ} {gU gL : ℂ → ℂ}
    (hJump : ScalarNegativeJump a gU gL) {w : ℂ} (hw : w.re = 0) (hi : 0 < w.im) :
    gU (w ^ 2) = gL (w ^ 2) * rhPhase (-a) * Complex.exp (2 * w) := by
  have h := hJump (w.im ^ 2) (sq_pos_of_pos hi)
  rw [← sq_eq_neg_im_sq hw, Real.sqrt_sq_eq_abs, abs_of_pos hi] at h
  have hE : 2 * (w.im : ℂ) * Complex.I = 2 * w := by
    calc
      _ = 2 * ((w.im : ℂ) * Complex.I) := by ring
      _ = 2 * w := by rw [← eq_im_mul_I hw]
  rw [hE] at h
  simpa only [mul_assoc] using h

theorem scalar_jump_lower_imaginary {a : ℝ} {gU gL : ℂ → ℂ}
    (hJump : ScalarNegativeJump a gU gL) {w : ℂ} (hw : w.re = 0) (hi : w.im < 0) :
    gL (w ^ 2) = gU (w ^ 2) * rhPhase a * Complex.exp (2 * w) := by
  have h := hJump (w.im ^ 2) (sq_pos_of_neg hi)
  rw [← sq_eq_neg_im_sq hw, Real.sqrt_sq_eq_abs, abs_of_neg hi] at h
  have hE : 2 * ((-w.im : ℝ) : ℂ) * Complex.I = -2 * w := by
    calc
      _ = -2 * ((w.im : ℂ) * Complex.I) := by push_cast; ring
      _ = -2 * w := by rw [← eq_im_mul_I hw]
  rw [hE] at h
  rw [h]
  symm
  have hc := phase_exp_cancel a w
  calc
    _ = gL (w ^ 2) *
        (rhPhase (-a) * Complex.exp (-2 * w) * rhPhase a * Complex.exp (2 * w)) := by ring
    _ = _ := by rw [hc, mul_one]

/-- Full traces of a slit-holomorphic scalar function. The equalities
include the positive real axis, where both traces agree with `g`. -/
structure ScalarSlitTraceData (a : ℝ) (g gU gL : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g Complex.slitPlane
  upper_continuous : ContinuousOn gU {z : ℂ | 0 ≤ z.im ∧ z ≠ 0}
  lower_continuous : ContinuousOn gL {z : ℂ | z.im ≤ 0 ∧ z ≠ 0}
  upper_eq : ∀ z ∈ Complex.slitPlane, 0 ≤ z.im → gU z = g z
  lower_eq : ∀ z ∈ Complex.slitPlane, z.im ≤ 0 → gL z = g z
  jump : ScalarNegativeJump a gU gL

private theorem sq_mem_slit_of_re_ne_zero {w : ℂ} (hw : w.re ≠ 0) :
    w ^ 2 ∈ Complex.slitPlane := by
  by_cases hi : w.im = 0
  · left
    rw [sq_re, hi, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    exact sq_pos_of_ne_zero hw
  · right
    rw [sq_im]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hw) hi

private theorem upper_continuation_continuous {a : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) :
    ContinuousOn (scalarUpperContinuation a gU gL)
      (Complex.slitPlane ∩ {w : ℂ | 0 ≤ w.im}) := by
  unfold scalarUpperContinuation
  apply ContinuousOn.if
  · intro w hw
    have hRe : 0 = w.re := frontier_le_subset_eq continuous_const Complex.continuous_re hw.2
    have hi : 0 < w.im := by
      rcases hw.1.1 with hr | hi
      · linarith
      · exact lt_of_le_of_ne hw.1.2 (Ne.symm hi)
    exact scalar_jump_upper_imaginary h.jump hRe.symm hi
  · apply h.upper_continuous.comp (continuous_id.pow 2).continuousOn
    intro w hw
    have hRe : 0 ≤ w.re := by
      simpa only [(isClosed_le continuous_const Complex.continuous_re).closure_eq, mem_ofPred_eq] using hw.2
    refine ⟨?_, pow_ne_zero 2 (Complex.slitPlane_ne_zero hw.1.1)⟩
    simp only [Pi.pow_apply, id_eq]
    rw [sq_im]
    exact mul_nonneg (mul_nonneg (by norm_num) hRe) hw.1.2
  · apply ContinuousOn.mul (ContinuousOn.mul ?_ continuousOn_const) (by fun_prop)
    apply h.lower_continuous.comp (continuous_id.pow 2).continuousOn
    intro w hw
    have hRe : w.re ≤ 0 := by
      simpa only [compl_ofPred, not_le, Complex.closure_setOfPred_re_lt, mem_ofPred_eq] using hw.2
    refine ⟨?_, pow_ne_zero 2 (Complex.slitPlane_ne_zero hw.1.1)⟩
    simp only [Pi.pow_apply, id_eq]
    rw [sq_im]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hRe) hw.1.2

private theorem lower_continuation_continuous {a : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) :
    ContinuousOn (scalarLowerContinuation a gU gL)
      (Complex.slitPlane ∩ {w : ℂ | w.im ≤ 0}) := by
  unfold scalarLowerContinuation
  apply ContinuousOn.if
  · intro w hw
    have hRe : 0 = w.re := frontier_le_subset_eq continuous_const Complex.continuous_re hw.2
    have hi : w.im < 0 := by
      rcases hw.1.1 with hr | hi
      · linarith
      · exact lt_of_le_of_ne hw.1.2 hi
    exact scalar_jump_lower_imaginary h.jump hRe.symm hi
  · apply h.lower_continuous.comp (continuous_id.pow 2).continuousOn
    intro w hw
    have hRe : 0 ≤ w.re := by
      simpa only [(isClosed_le continuous_const Complex.continuous_re).closure_eq, mem_ofPred_eq] using hw.2
    refine ⟨?_, pow_ne_zero 2 (Complex.slitPlane_ne_zero hw.1.1)⟩
    simp only [Pi.pow_apply, id_eq]
    rw [sq_im]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hRe) hw.1.2
  · apply ContinuousOn.mul (ContinuousOn.mul ?_ continuousOn_const) (by fun_prop)
    apply h.upper_continuous.comp (continuous_id.pow 2).continuousOn
    intro w hw
    have hRe : w.re ≤ 0 := by
      simpa only [compl_ofPred, not_le, Complex.closure_setOfPred_re_lt, mem_ofPred_eq] using hw.2
    refine ⟨?_, pow_ne_zero 2 (Complex.slitPlane_ne_zero hw.1.1)⟩
    simp only [Pi.pow_apply, id_eq]
    rw [sq_im]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hRe) hw.1.2

/-- The jump identity gives actual continuity across the imaginary axis;
the two traces also glue along the positive real axis. -/
theorem ScalarSlitTraceData.continuation_continuous {a : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) :
    ContinuousOn (scalarContinuation a gU gL) Complex.slitPlane := by
  unfold scalarContinuation
  apply ContinuousOn.if
  · intro w hw
    have hIm : 0 = w.im := frontier_le_subset_eq continuous_const Complex.continuous_im hw.2
    have hRe : 0 < w.re := by
      rcases hw.1 with hr | hi
      · exact hr
      · exact False.elim (hi hIm.symm)
    have hSq := sq_mem_slit_of_re_ne_zero hRe.ne'
    have hiSq : (w ^ 2).im = 0 := by rw [sq_im, ← hIm, mul_zero]
    simp only [scalarUpperContinuation, scalarLowerContinuation, ite_eq_left hRe.le]
    exact (h.upper_eq _ hSq hiSq.ge).trans (h.lower_eq _ hSq hiSq.le).symm
  · simpa only [(isClosed_le continuous_const Complex.continuous_im).closure_eq] using
      upper_continuation_continuous h
  · simpa only [compl_ofPred, not_le, Complex.closure_setOfPred_im_lt] using
      lower_continuation_continuous h

theorem ScalarSlitTraceData.continuation_eq_right {a : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) {w : ℂ} (hw : 0 < w.re) :
    scalarContinuation a gU gL w = g (w ^ 2) := by
  have hs := sq_mem_slit_of_re_ne_zero hw.ne'
  simp only [scalarContinuation, scalarUpperContinuation, scalarLowerContinuation,
    ite_eq_left hw.le]
  split_ifs with hi
  · apply h.upper_eq _ hs
    rw [sq_im]
    positivity
  · apply h.lower_eq _ hs
    rw [sq_im]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp hi).le

theorem ScalarSlitTraceData.continuation_eq_upper_left {a : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) {w : ℂ} (hw : w.re < 0) (hi : 0 < w.im) :
    scalarContinuation a gU gL w = g (w ^ 2) * rhPhase (-a) * Complex.exp (2 * w) := by
  have hs := sq_mem_slit_of_re_ne_zero hw.ne
  simp only [scalarContinuation, scalarUpperContinuation,
    ite_eq_left hi.le, ite_eq_right (not_le.mpr hw)]
  rw [h.lower_eq _ hs (by rw [sq_im]; exact (mul_neg_of_neg_of_pos (by nlinarith) hi).le)]

theorem ScalarSlitTraceData.continuation_eq_lower_left {a : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) {w : ℂ} (hw : w.re < 0) (hi : w.im < 0) :
    scalarContinuation a gU gL w = g (w ^ 2) * rhPhase a * Complex.exp (2 * w) := by
  have hs := sq_mem_slit_of_re_ne_zero hw.ne
  simp only [scalarContinuation, scalarLowerContinuation,
    ite_eq_right (not_le.mpr hi), ite_eq_right (not_le.mpr hw)]
  rw [h.upper_eq _ hs (by rw [sq_im]; exact (mul_pos_of_neg_of_neg (by nlinarith) hi).le)]

/-- Morera gluing discharges holomorphic continuation across the imaginary
axis, away from its origin. -/
theorem ScalarSlitTraceData.continuation_analytic {a : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) :
    AnalyticOnNhd ℂ (scalarContinuation a gU gL) Complex.slitPlane := by
  apply (Complex.analyticOnNhd_iff_differentiableOn Complex.isOpen_slitPlane).mpr
  apply differentiableOn_of_continuousOn_off_affine_line Complex.isOpen_slitPlane
    h.continuation_continuous 0 Complex.I Complex.I_ne_zero
  intro w hw hLine
  have hRe : w.re ≠ 0 := by simpa [Complex.div_im] using hLine
  have hs := sq_mem_slit_of_re_ne_zero hRe
  have hD : DifferentiableAt ℂ (fun z : ℂ => g (z ^ 2)) w :=
    (h.analytic _ hs).differentiableAt.comp w (f := fun z : ℂ => z ^ 2) (by fun_prop)
  rcases lt_or_gt_of_ne hRe with hr | hr
  · have hIm : w.im ≠ 0 := by
      rcases hw with hp | hp
      · linarith
      · exact hp
    rcases lt_or_gt_of_ne hIm with hi | hi
    · have hD' : DifferentiableAt ℂ
          (fun z : ℂ => g (z ^ 2) * rhPhase a * Complex.exp (2 * z)) w :=
        (hD.mul_const _).mul (by fun_prop)
      apply hD'.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hr,
        (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hi] with z hz hzi
      exact h.continuation_eq_lower_left hz hzi
    · have hD' : DifferentiableAt ℂ
          (fun z : ℂ => g (z ^ 2) * rhPhase (-a) * Complex.exp (2 * z)) w :=
        (hD.mul_const _).mul (by fun_prop)
      apply hD'.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hr,
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi] with z hz hzi
      exact h.continuation_eq_upper_left hz hzi
  · apply hD.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr] with z hz
    exact h.continuation_eq_right hz

/-- A uniform bound only outside the unit circle for the full traces.
The scalar Carlson argument never uses a bound near zero. -/
structure ScalarTraceBound (gU gL : ℂ → ℂ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  upper : ∀ z : ℂ, 0 ≤ z.im → 1 ≤ ‖z‖ → ‖gU z‖ ≤ M
  lower : ∀ z : ℂ, z.im ≤ 0 → 1 ≤ ‖z‖ → ‖gL z‖ ≤ M

private theorem one_le_norm_sq {w : ℂ} (hw : 1 ≤ ‖w‖) : 1 ≤ ‖w ^ 2‖ := by
  rw [norm_pow]
  nlinarith

private theorem norm_phase_exp {u w : ℂ} (a : ℝ) :
    ‖u * rhPhase a * Complex.exp (2 * w)‖ = ‖u‖ * Real.exp (2 * w.re) := by
  simp [norm_rhPhase, Complex.norm_exp]

/-- Reflection gives the explicit exponential decay throughout the left
half-plane, away from the unit circle. -/
theorem scalarContinuation_bound_left {a M : ℝ} {gU gL : ℂ → ℂ}
    (hBound : ScalarTraceBound gU gL M) {w : ℂ} (hw : w.re < 0) (hn : 1 ≤ ‖w‖) :
    ‖scalarContinuation a gU gL w‖ ≤ M * Real.exp (2 * w.re) := by
  have hSq := one_le_norm_sq hn
  simp only [scalarContinuation, scalarUpperContinuation, scalarLowerContinuation,
    ite_eq_right (not_le.mpr hw)]
  split_ifs with hi
  · rw [norm_phase_exp]
    apply mul_le_mul_of_nonneg_right (hBound.lower _ ?_ hSq) (Real.exp_pos _).le
    rw [sq_im]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hi
  · rw [norm_phase_exp]
    apply mul_le_mul_of_nonneg_right (hBound.upper _ ?_ hSq) (Real.exp_pos _).le
    rw [sq_im]
    exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (not_le.mp hi).le

theorem scalarContinuation_bound {a M : ℝ} {gU gL : ℂ → ℂ}
    (hBound : ScalarTraceBound gU gL M) {w : ℂ} (hn : 1 ≤ ‖w‖) :
    ‖scalarContinuation a gU gL w‖ ≤ M := by
  by_cases hw : 0 ≤ w.re
  · have hSq := one_le_norm_sq hn
    simp only [scalarContinuation, scalarUpperContinuation, scalarLowerContinuation, ite_eq_left hw]
    split_ifs with hi
    · apply hBound.upper _ ?_ hSq
      rw [sq_im]
      positivity
    · apply hBound.lower _ ?_ hSq
      rw [sq_im]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp hi).le
  · apply (scalarContinuation_bound_left hBound (not_le.mp hw) hn).trans
    apply mul_le_of_le_one_right hBound.nonneg
    exact Real.exp_le_one_iff.mpr (by linarith)

/-- The shifted square in (2.33), whose image avoids zero on the entire
closed right half-plane. -/
def scalarCarlsonMap (ζ : ℂ) : ℂ := (ζ + 1) ^ 2

theorem scalarCarlsonMap_mem_slit {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    scalarCarlsonMap ζ ∈ Complex.slitPlane := by
  apply sq_mem_slit_of_re_ne_zero
  simp only [Complex.add_re, Complex.one_re]
  linarith

theorem one_le_norm_scalarCarlsonMap {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    1 ≤ ‖scalarCarlsonMap ζ‖ := by
  apply one_le_norm_sq
  have h := Complex.re_le_norm (ζ + 1)
  simp only [Complex.add_re, Complex.one_re] at h
  linarith

/-- The left-half continuation becomes Gaussian on the imaginary boundary
of the shifted half-plane. -/
theorem scalarContinuation_gaussian_boundary {a M : ℝ} {gU gL : ℂ → ℂ}
    (hBound : ScalarTraceBound gU gL M) (y : ℝ) (hy : 2 ≤ |y|) :
    ‖scalarContinuation a gU gL (scalarCarlsonMap ((y : ℂ) * Complex.I))‖ ≤
      (M * Real.exp 2) * Real.exp (-2 * y ^ 2) := by
  have hre : (scalarCarlsonMap ((y : ℂ) * Complex.I)).re = 1 - y ^ 2 := by
    simp [scalarCarlsonMap, sq_re]
  have hr : (scalarCarlsonMap ((y : ℂ) * Complex.I)).re < 0 := by
    rw [hre]
    nlinarith [sq_abs y]
  have hn := one_le_norm_scalarCarlsonMap (ζ := (y : ℂ) * Complex.I) (by simp)
  have h := scalarContinuation_bound_left (a := a) hBound hr hn
  rw [hre] at h
  convert h using 1
  rw [show 2 * (1 - y ^ 2) = 2 + (-2 * y ^ 2) by ring, Real.exp_add]
  ring

/-- Carlson's theorem applied to the actual continued scalar function.
No boundary-decay or holomorphic-continuation conclusion is assumed. -/
theorem ScalarSlitTraceData.carlson_vanishing {a M : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) (hBound : ScalarTraceBound gU gL M)
    (hM : 0 < M) :
    ∀ ζ : ℂ, 0 ≤ ζ.re → scalarContinuation a gU gL (scalarCarlsonMap ζ) = 0 := by
  have hAnalytic : AnalyticOnNhd ℂ (fun ζ => scalarContinuation a gU gL (scalarCarlsonMap ζ))
      {ζ : ℂ | 0 < ζ.re} := by
    intro ζ hζ
    exact (h.continuation_analytic _ (scalarCarlsonMap_mem_slit hζ.le)).comp
      (f := scalarCarlsonMap) (by unfold scalarCarlsonMap; fun_prop)
  have hCont : ContinuousOn (fun ζ => scalarContinuation a gU gL (scalarCarlsonMap ζ))
      {ζ : ℂ | 0 ≤ ζ.re} :=
    h.continuation_continuous.comp (by unfold scalarCarlsonMap; fun_prop)
      (fun _ hζ => scalarCarlsonMap_mem_slit hζ)
  apply carlson_halfPlane_gaussian hAnalytic hCont
    (fun ζ hζ => scalarContinuation_bound hBound (one_le_norm_scalarCarlsonMap hζ.le))
    (mul_pos hM (Real.exp_pos 2)) (by norm_num : (0 : ℝ) < 2)
    (fun y hy => scalarContinuation_gaussian_boundary hBound y hy)

private theorem ScalarSlitTraceData.positive_fourth_power_zero
    {a M : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) (hBound : ScalarTraceBound gU gL M)
    (hM : 0 < M) {t : ℝ} (ht : 0 < t) : g (((t + 1) ^ 4 : ℝ) : ℂ) = 0 := by
  have hZ := h.carlson_vanishing hBound hM (t : ℂ) (by simpa using ht.le)
  have hW : 0 < (scalarCarlsonMap (t : ℂ)).re := by
    simp only [scalarCarlsonMap, sq_re, Complex.add_re, Complex.ofReal_re,
      Complex.one_re, Complex.add_im, Complex.ofReal_im, Complex.one_im,
      add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    positivity
  rw [h.continuation_eq_right hW] at hZ
  have hEq : (scalarCarlsonMap (t : ℂ)) ^ 2 = (((t + 1) ^ 4 : ℝ) : ℂ) := by
    unfold scalarCarlsonMap
    push_cast
    ring
  rwa [hEq] at hZ

/-- The scalar vanishing conclusion of (2.30)--(2.34) on the original
slit plane. Identity continuation removes the restriction to the shifted
Carlson image. No estimate at the origin is required. -/
theorem ScalarSlitTraceData.eq_zero {a M : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) (hBound : ScalarTraceBound gU gL M)
    (hM : 0 < M) : ∀ z ∈ Complex.slitPlane, g z = 0 := by
  let z : ℕ → ℂ := fun n => (((1 / ((n : ℝ) + 1) + 1) ^ 4 : ℝ) : ℂ)
  have ht (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hZ (n : ℕ) : g (z n) = 0 := h.positive_fourth_power_zero hBound hM (ht n)
  have hNe (n : ℕ) : z n ≠ 1 := by
    have hPow : 1 < (1 / ((n : ℝ) + 1) + 1) ^ 4 :=
      one_lt_pow₀ (by linarith [ht n]) (by decide)
    intro hEq
    have hRe := congrArg Complex.re hEq
    simp only [z, Complex.ofReal_re, Complex.one_re] at hRe
    linarith
  have hLim : Tendsto z atTop (𝓝 1) := by
    have hReal : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) + 1) ^ 4) atTop (𝓝 1) := by
      simpa only [zero_add, one_pow] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const 1).pow 4
    simpa only [Complex.ofReal_one, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 1).comp hReal
  have hPunctured : Tendsto z atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hLim, Eventually.of_forall hNe⟩
  exact h.analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected
    Complex.one_mem_slitPlane (hPunctured.frequently (Frequently.of_forall hZ))

private theorem norm_eq_abs_re_of_im_zero {z : ℂ} (hz : z.im = 0) : ‖z‖ = |z.re| := by
  have hEq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
  nth_rw 1 [hEq]
  simp

/-- An exterior bound on the slit function itself passes to both full
traces, including on the negative real axis. -/
theorem ScalarSlitTraceData.traceBound_of_slit_bound
    {a M : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) (hM : 0 ≤ M)
    (hBound : ∀ z ∈ Complex.slitPlane, 1 ≤ ‖z‖ → ‖g z‖ ≤ M) :
    ScalarTraceBound gU gL M := by
  refine ⟨hM, ?_, ?_⟩
  · intro z hz hn
    by_cases hi : z.im = 0
    · let q : ℕ → ℂ := fun n => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
      have hqIm (n : ℕ) : 0 < (q n).im := by
        simp only [q, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hi, zero_add]
        positivity
      have hqNorm (n : ℕ) : 1 ≤ ‖q n‖ := by
        calc
          _ ≤ |z.re| := by rwa [norm_eq_abs_re_of_im_zero hi] at hn
          _ = |(q n).re| := by simp [q]
          _ ≤ _ := Complex.abs_re_le_norm _
      have hqLim : Tendsto q atTop (𝓝 z) := by
        have hε := ((Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
        simpa only [q, Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero] using
          (tendsto_const_nhds (x := z)).add hε
      have hz₀ : z ≠ 0 := by intro he; norm_num [he] at hn
      have hTrace := (h.upper_continuous z ⟨hz, hz₀⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hqLim, Eventually.of_forall fun n => ⟨(hqIm n).le, by
            intro he; simpa [he] using hqIm n⟩⟩)
      apply le_of_tendsto hTrace.norm
      apply Eventually.of_forall
      intro n
      have hs : q n ∈ Complex.slitPlane := Or.inr (hqIm n).ne'
      change ‖gU (q n)‖ ≤ M
      rw [h.upper_eq _ hs (hqIm n).le]
      exact hBound _ hs (hqNorm n)
    · have hs : z ∈ Complex.slitPlane := Or.inr hi
      rw [h.upper_eq _ hs hz]
      exact hBound _ hs hn
  · intro z hz hn
    by_cases hi : z.im = 0
    · let q : ℕ → ℂ := fun n => z - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
      have hqIm (n : ℕ) : (q n).im < 0 := by
        simp only [q, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hi, zero_sub]
        exact neg_neg_of_pos (by positivity)
      have hqNorm (n : ℕ) : 1 ≤ ‖q n‖ := by
        calc
          _ ≤ |z.re| := by rwa [norm_eq_abs_re_of_im_zero hi] at hn
          _ = |(q n).re| := by simp [q]
          _ ≤ _ := Complex.abs_re_le_norm _
      have hqLim : Tendsto q atTop (𝓝 z) := by
        have hε := ((Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
        simpa only [q, Function.comp_def, Complex.ofReal_zero, zero_mul, sub_zero] using
          (tendsto_const_nhds (x := z)).sub hε
      have hz₀ : z ≠ 0 := by intro he; norm_num [he] at hn
      have hTrace := (h.lower_continuous z ⟨hz, hz₀⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hqLim, Eventually.of_forall fun n => ⟨(hqIm n).le, by
            intro he; simpa [he] using hqIm n⟩⟩)
      apply le_of_tendsto hTrace.norm
      apply Eventually.of_forall
      intro n
      have hs : q n ∈ Complex.slitPlane := Or.inr (hqIm n).ne
      change ‖gL (q n)‖ ≤ M
      rw [h.lower_eq _ hs (hqIm n).le]
      exact hBound _ hs (hqNorm n)
    · have hs : z ∈ Complex.slitPlane := Or.inr hi
      rw [h.lower_eq _ hs hz]
      exact hBound _ hs hn

/-- A convenient form of the scalar vanishing lemma with boundedness
assumed only on the original slit function outside the unit circle. -/
theorem ScalarSlitTraceData.eq_zero_of_slit_bound
    {a M : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL) (hM : 0 < M)
    (hBound : ∀ z ∈ Complex.slitPlane, 1 ≤ ‖z‖ → ‖g z‖ ≤ M) :
    ∀ z ∈ Complex.slitPlane, g z = 0 :=
  h.eq_zero (h.traceBound_of_slit_bound hM.le hBound) hM

/-- Uniform boundedness at infinity is enough: continuity of the two
full traces supplies the missing compact annulus bound. -/
theorem ScalarSlitTraceData.eq_zero_of_tail_bound
    {a R M : ℝ} {g gU gL : ℂ → ℂ}
    (h : ScalarSlitTraceData a g gU gL)
    (hTail : ∀ z ∈ Complex.slitPlane, R ≤ ‖z‖ → ‖g z‖ ≤ M) :
    ∀ z ∈ Complex.slitPlane, g z = 0 := by
  let K : Set ℂ := Metric.closedBall 0 (max 1 R) ∩ {z : ℂ | 1 ≤ ‖z‖}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) (max 1 R)).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hKU : IsCompact (K ∩ {z : ℂ | 0 ≤ z.im}) :=
    hK.inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKL : IsCompact (K ∩ {z : ℂ | z.im ≤ 0}) :=
    hK.inter_right (isClosed_le Complex.continuous_im continuous_const)
  have hU : ContinuousOn gU (K ∩ {z : ℂ | 0 ≤ z.im}) :=
    h.upper_continuous.mono (by
      intro z hz
      exact ⟨hz.2, by intro he; have hn := hz.1.2; norm_num [he] at hn⟩)
  have hL : ContinuousOn gL (K ∩ {z : ℂ | z.im ≤ 0}) :=
    h.lower_continuous.mono (by
      intro z hz
      exact ⟨hz.2, by intro he; have hn := hz.1.2; norm_num [he] at hn⟩)
  obtain ⟨BU, hBU⟩ := (hKU.image_of_continuousOn hU).isBounded.exists_norm_le
  obtain ⟨BL, hBL⟩ := (hKL.image_of_continuousOn hL).isBounded.exists_norm_le
  let B : ℝ := max 1 (max M (max BU BL))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  apply h.eq_zero_of_slit_bound hB
  intro z hz hn
  by_cases hR : R ≤ ‖z‖
  · exact (hTail z hz hR).trans ((le_max_left M _).trans (le_max_right 1 _))
  · have hzK : z ∈ K := by
      refine ⟨?_, hn⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (not_le.mp hR).le.trans (le_max_right 1 R)
    by_cases hi : 0 ≤ z.im
    · rw [← h.upper_eq z hz hi]
      exact (hBU _ ⟨z, ⟨hzK, hi⟩, rfl⟩).trans
        (((le_max_left BU BL).trans (le_max_right M _)).trans (le_max_right 1 _))
    · rw [← h.lower_eq z hz (not_le.mp hi).le]
      exact (hBL _ ⟨z, ⟨hzK, (not_le.mp hi).le⟩, rfl⟩).trans
        (((le_max_right BU BL).trans (le_max_right M _)).trans (le_max_right 1 _))

end
end PainleveOrthogonalSymplectic
