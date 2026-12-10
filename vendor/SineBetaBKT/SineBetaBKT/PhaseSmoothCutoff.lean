module

public import SineBetaBKT.PhaseDifferenceQuotient
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Support

/-! The paper's smooth truncation in the constant tilt coordinate. All
spatial derivatives of the truncated coefficients are globally bounded. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators ContDiff
open SineBetaPhaseFinite

namespace SineBetaBKT.PhaseSmoothCutoff

/-- Compactly supported cutoff equal to the tilt on a neighbourhood of the
entire parameter box. -/
def tiltBump (R : ℝ≥0) : ContDiffBump (0 : ℝ) :=
  ⟨(R : ℝ) + 1, (R : ℝ) + 2, by positivity, by linarith⟩

def cutoffTilt (R : ℝ≥0) (l : ℝ) : ℝ := l * (tiltBump R) l

theorem cutoffTilt_contDiff (R : ℝ≥0) : ContDiff ℝ (↑(⊤ : ℕ∞)) (cutoffTilt R) :=
  contDiff_id.mul (tiltBump R).contDiff

theorem cutoffTilt_eq (R : ℝ≥0) {l : ℝ} (hl : |l| ≤ (R : ℝ) + 1) : cutoffTilt R l = l := by
  have h : l ∈ Metric.closedBall (0 : ℝ) (tiltBump R).rIn := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, tiltBump] using hl
  rw [cutoffTilt, (tiltBump R).one_of_mem_closedBall h, mul_one]

theorem cutoffTilt_eventuallyEq (R : ℝ≥0) {l : ℝ} (hl : |l| ≤ (R : ℝ)) :
    cutoffTilt R =ᶠ[𝓝 l] id := by
  have h : l ∈ Metric.ball (0 : ℝ) (tiltBump R).rIn := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, tiltBump] using hl.trans_lt (by linarith : (R : ℝ) < R+1)
  filter_upwards [(tiltBump R).eventuallyEq_one_of_mem_ball h] with s hs
  change (tiltBump R) s = 1 at hs
  simp [cutoffTilt, hs]

theorem cutoffTilt_hasCompactSupport (R : ℝ≥0) : HasCompactSupport (cutoffTilt R) :=
  (tiltBump R).hasCompactSupport.mul_left

private theorem cutoffTilt_deriv_support (R : ℝ≥0) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n (cutoffTilt R)) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using cutoffTilt_hasCompactSupport R
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv

theorem cutoffTilt_bounded_iteratedDeriv (R : ℝ≥0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l, ‖iteratedDeriv n (cutoffTilt R) l‖ ≤ C := by
  let d := iteratedDeriv n (cutoffTilt R)
  have hc : Continuous d := (cutoffTilt_contDiff R).continuous_iteratedDeriv n (by simp)
  obtain ⟨C, hC⟩ := (cutoffTilt_deriv_support R n).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun l => ?_⟩
  change ‖d l‖ ≤ _
  by_cases hl : l ∈ tsupport d
  · exact (hC l hl).trans (le_max_right _ _)
  · have h : d l = 0 := by
      by_contra hn
      exact hl (subset_closure (Function.mem_support.mpr hn))
    rw [h, norm_zero]
    exact le_max_left _ _

/-- Smoothness together with a separate global bound at each spatial order. -/
structure HasBoundedSpatialDerivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) f
  bounded : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ C

namespace HasBoundedSpatialDerivatives

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : E → ℝ}

theorem const (c : ℝ) : HasBoundedSpatialDerivatives (fun _ : E => c) := by
  refine ⟨contDiff_const, fun n => ⟨‖c‖, norm_nonneg _, fun z => ?_⟩⟩
  cases n with
  | zero => simp only [norm_iteratedFDeriv_zero, le_refl]
  | succ n => simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero, norm_nonneg]

theorem add (hf : HasBoundedSpatialDerivatives f) (hg : HasBoundedSpatialDerivatives g) :
    HasBoundedSpatialDerivatives (fun z => f z + g z) := by
  refine ⟨hf.smooth.add hg.smooth, fun n => ?_⟩
  obtain ⟨C, hC, hfC⟩ := hf.bounded n
  obtain ⟨D, hD, hgD⟩ := hg.bounded n
  refine ⟨C+D, add_nonneg hC hD, fun z => ?_⟩
  rw [show (fun z => f z + g z) = f+g from rfl,
    iteratedFDeriv_add_apply (hf.smooth.of_le (by simp : (n : ℕ∞ω) ≤ ↑(⊤ : ℕ∞))).contDiffAt
      (hg.smooth.of_le (by simp : (n : ℕ∞ω) ≤ ↑(⊤ : ℕ∞))).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hfC z) (hgD z))

theorem mul (hf : HasBoundedSpatialDerivatives f) (hg : HasBoundedSpatialDerivatives g) :
    HasBoundedSpatialDerivatives (fun z => f z * g z) := by
  choose C hC hCf using hf.bounded
  choose D hD hDg using hg.bounded
  refine ⟨hf.smooth.mul hg.smooth, fun n => ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C i * D (n-i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (hD (n-i))), fun z => ?_⟩⟩
  apply (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth z (by simp : (n : ℕ∞ω) ≤ ↑(⊤ : ℕ∞))).trans
  exact Finset.sum_le_sum fun i _ => mul_le_mul (mul_le_mul_of_nonneg_left (hCf i z) (Nat.cast_nonneg _))
    (hDg (n-i) z) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC i))

theorem compCLM (hf : HasBoundedSpatialDerivatives f) (L : G →L[ℝ] E) :
    HasBoundedSpatialDerivatives (f ∘ L) := by
  refine ⟨hf.smooth.comp L.contDiff, fun n => ?_⟩
  obtain ⟨C, hC, hCf⟩ := hf.bounded n
  refine ⟨C * ‖L‖^n, by positivity, fun z => ?_⟩
  rw [L.iteratedFDeriv_comp_right hf.smooth z (by simp : (n : ℕ∞ω) ≤ ↑(⊤ : ℕ∞))]
  have h := (iteratedFDeriv ℝ n f (L z)).norm_compContinuousLinearMap_le (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hCf _) (by positivity))

end HasBoundedSpatialDerivatives

private theorem sin_boundedSpatialDerivatives : HasBoundedSpatialDerivatives Real.sin :=
  ⟨Real.contDiff_sin, fun n => ⟨1, zero_le_one, fun z => by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using Real.abs_iteratedDeriv_sin_le_one n z⟩⟩

private theorem cos_boundedSpatialDerivatives : HasBoundedSpatialDerivatives Real.cos :=
  ⟨Real.contDiff_cos, fun n => ⟨1, zero_le_one, fun z => by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using Real.abs_iteratedDeriv_cos_le_one n z⟩⟩

private theorem cutoffTilt_boundedSpatialDerivatives (R : ℝ≥0) : HasBoundedSpatialDerivatives (cutoffTilt R) := by
  refine ⟨cutoffTilt_contDiff R, fun n => ?_⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using cutoffTilt_bounded_iteratedDeriv R n

/-- Phase coordinate of the truncated drift on `(phase, constant tilt)`. -/
def cutoffPhaseDrift (a force : ℝ) (R : ℝ≥0) (z : ℝ × ℝ) : ℝ :=
  force + ((-a) * Real.sin z.1 + cutoffTilt R z.2 * (Real.cos z.1 + (-1)))

/-- Phase coordinate of the unchanged diffusion on `(phase, constant tilt)`. -/
def cutoffPhaseNoise (j : Fin 2) (z : ℝ × ℝ) : ℝ :=
  if j = 0 then Real.cos z.1 + (-1) else Real.sin z.1

theorem cutoffPhaseNoise_boundedSpatialDerivatives (j : Fin 2) :
    HasBoundedSpatialDerivatives (cutoffPhaseNoise j) := by
  let pr := ContinuousLinearMap.fst ℝ ℝ ℝ
  by_cases hj : j = 0
  · have he : cutoffPhaseNoise j = fun z => Real.cos z.1 + (-1) := by
      funext z
      simp [cutoffPhaseNoise, hj]
    rw [he]
    exact (cos_boundedSpatialDerivatives.compCLM pr).add (HasBoundedSpatialDerivatives.const (-1))
  · have he : cutoffPhaseNoise j = fun z => Real.sin z.1 := by
      funext z
      simp [cutoffPhaseNoise, hj]
    rw [he]
    exact sin_boundedSpatialDerivatives.compCLM pr

theorem cutoffPhaseDrift_boundedSpatialDerivatives (a force : ℝ) (R : ℝ≥0) :
    HasBoundedSpatialDerivatives (cutoffPhaseDrift a force R) := by
  let sinF := sin_boundedSpatialDerivatives.compCLM (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let cf := (cutoffTilt_boundedSpatialDerivatives R).compCLM (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact (HasBoundedSpatialDerivatives.const force).add
    (((HasBoundedSpatialDerivatives.const (-a)).mul sinF).add (cf.mul (cutoffPhaseNoise_boundedSpatialDerivatives 0)))

/-- Spatial derivatives of positive order drop the entire forcing term. -/
theorem cutoffPhaseDrift_positive_iteratedFDeriv (a force : ℝ) (R : ℝ≥0) (n : ℕ) (z : ℝ × ℝ) :
    iteratedFDeriv ℝ (n+1) (cutoffPhaseDrift a force R) z =
      iteratedFDeriv ℝ (n+1) (cutoffPhaseDrift a 0 R) z := by
  let f := cutoffPhaseDrift a 0 R
  have hf := (cutoffPhaseDrift_boundedSpatialDerivatives a 0 R).smooth
  have he : cutoffPhaseDrift a force R = (fun _ => force) + f := by
    funext z
    simp [f, cutoffPhaseDrift]
  rw [he, iteratedFDeriv_add_apply contDiff_const.contDiffAt (hf.of_le
    (by simp : ((n+1 : ℕ) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞))).contDiffAt, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),
    Pi.zero_apply, zero_add]

theorem cutoffPhaseDrift_matches (a x : ℝ) (R : ℝ≥0) (z : State) (l : ℝ) (hl : |l| ≤ (R : ℝ)) :
    cutoffPhaseDrift a (forcing a x (z 1)) R (z 0, l) = drift a x l z 0 := by
  simp [cutoffPhaseDrift, cutoffTilt_eq R (hl.trans (by linarith : (R : ℝ) ≤ R+1)), drift, sub_eq_add_neg]
  ring

theorem cutoffPhaseNoise_matches (j : Fin 2) (z : State) (l : ℝ) :
    cutoffPhaseNoise j (z 0, l) = diffusion z 0 j := by
  simp [cutoffPhaseNoise, diffusion, sub_eq_add_neg]

end SineBetaBKT.PhaseSmoothCutoff
