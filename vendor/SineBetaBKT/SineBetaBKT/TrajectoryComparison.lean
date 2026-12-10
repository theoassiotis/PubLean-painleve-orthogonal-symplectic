module

public import SineBetaBKT.BoundaryDecay
public import SineBetaBKT.TrajectoryEntrance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convergence of the constructed finite trajectories to the physical weighted modes,
as in equation (41). -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.Fourier

open Complex FiniteEnergy Filter Set
open scoped Topology

private theorem continuousOn_finiteBoundaryError (a : ℝ) (N : ℕ)
    {q : ℝ → Modes} (hq : HasMomentHierarchy a q) (k : ℕ) :
    ContinuousOn (fun t => finiteBoundaryError a N q t k) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have h₁ := (hq t ht' ((N : ℤ) + 1)).continuousAt
  have h₂ := (hq t ht' ((N : ℤ) + 1 + 1)).continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold finiteBoundaryError
  split <;> fun_prop (disch := exact Complex.ofReal_ne_zero.mpr ht'.ne')

private theorem finiteDifference_eventually_linear {a : ℝ} (ha : 1 < a)
    {q : ℝ → Modes} (hm : HasPhaseMarginals q) (hD : ∀ t, 0 < t → firstDeficit q t ≤ t ^ 2 / 2)
    (N : ℕ) {k : ℕ} (hk : k ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖finiteTrajectory a N t k - projectModes (weightedMode a (q t)) k‖ ≤ C * t := by
  have hca : (a : ℂ) ∈ continuationDomain := by simpa [continuationDomain] using ha
  obtain ⟨C, hC, he⟩ := finiteTrajectory_eventually_linear hca N hk
  refine ⟨C + ((k : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with t ht htpos
  have ht' : 0 < t := htpos
  have hnorm := norm_moment_sub_one_le hm ht' (hD t ht') (k + 1)
  have hnorm' : ‖q t ((k : ℤ) + 1) - 1‖ ≤ ((k : ℝ) + 1) * t := by
    simpa only [Nat.cast_add, Nat.cast_one] using hnorm
  let ψ := projectModes (entranceFourierWeight (a : ℂ)) k
  have hψ : ‖ψ‖ ≤ 1 := norm_entranceFourierWeight_le_one hca _
  have heq : ψ - projectModes (weightedMode a (q t)) k =
      -(ψ * (q t ((k : ℤ) + 1) - 1)) := by
    unfold ψ projectModes weightedMode
    ring
  calc
    _ ≤ ‖finiteTrajectory a N t k - ψ‖ + ‖ψ - projectModes (weightedMode a (q t)) k‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * t + ((k : ℝ) + 1) * t := by
      apply add_le_add ht
      rw [heq, norm_neg, norm_mul]
      calc
        _ ≤ 1 * ‖q t ((k : ℤ) + 1) - 1‖ :=
          mul_le_mul_of_nonneg_right hψ (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hnorm'
    _ = _ := by ring

/-- Finite-rank comparison with the physical weighted moments, for real a>1. -/
theorem finiteNorm_trajectory_sub_physical_le {a : ℝ} (ha : 1 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x, 0 < x → q x 0 = 1)
    (hqn : ∀ x, 0 < x → ∀ n : ℤ, ‖q x n‖ ≤ 1) (hm : HasPhaseMarginals q)
    (hentry : Tendsto (fun x => q x 1) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (N : ℕ) {x : ℝ} (hx : 0 < x) :
    finiteNorm N (fun k => finiteTrajectory a N x k - projectModes (weightedMode a (q x)) k) ≤
      x * boundaryFactor a N / (1 - kappa (a : ℂ)) := by
  have hca : (a : ℂ) ∈ continuationDomain := by simpa [continuationDomain] using ha
  have hD (t : ℝ) (ht : 0 < t) :=
    firstDeficit_le_half_sq ha hq hq0 hqn hentry ht
  exact finiteNorm_le_of_linear_entrance hca (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun t ht => hasInhomogeneousDerivAt_finiteDifference ha ht hq (hq0 t ht)
      (hasInhomogeneousDerivAt_finiteTrajectory hca N ht))
    (fun k _ => continuousOn_finiteBoundaryError a N hq k)
    (fun t ht => finiteNorm_boundaryError_le hm ht (hD t ht))
    (finiteNorm_eventually_le_mul (fun _ hk => finiteDifference_eventually_linear ha hm hD N hk)) hx

/-- Fixed-time convergence of each positive finite mode to the corresponding physical mode. -/
theorem tendsto_finiteTrajectory_physical {a : ℝ} (ha : 1 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x, 0 < x → q x 0 = 1)
    (hqn : ∀ x, 0 < x → ∀ n : ℤ, ‖q x n‖ ≤ 1) (hm : HasPhaseMarginals q)
    (hentry : Tendsto (fun x => q x 1) (𝓝[>] (0 : ℝ)) (𝓝 1))
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Tendsto (fun N => finiteTrajectory a N x k) atTop
      (𝓝 (projectModes (weightedMode a (q x)) k)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hb := ((tendsto_boundaryFactor_zero ha).const_mul x).div_const (1 - kappa (a : ℂ))
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_
    (by simpa only [mul_zero, zero_div] using hb)
  filter_upwards [eventually_ge_atTop k] with N hN
  rw [dist_eq_norm]
  exact (norm_le_finiteNorm hN _).trans
    (finiteNorm_trajectory_sub_physical_le ha hq hq0 hqn hm hentry N hx)

end SineBetaBKT.Fourier
