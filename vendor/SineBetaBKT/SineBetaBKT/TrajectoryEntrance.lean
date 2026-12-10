module

public import SineBetaBKT.FiniteTrajectory
public import SineBetaBKT.EntranceEvolution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Quantitative entrance for the finite trajectories, equation (31). -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.FiniteEnergy

open Complex Fourier Filter Set
open scoped Topology

theorem finiteTrajectory_eventually_linear {a : ℂ} (ha : a ∈ continuationDomain) (N : ℕ)
    {k : ℕ} (hk : k ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖finiteTrajectory a N t k - projectModes (entranceFourierWeight a) k‖ ≤ C * t := by
  let i : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hd := hasDerivAt_trajectoryCoordinates ha N i 0
  obtain ⟨C, hC, hO⟩ := hd.isBigO_sub.exists_pos
  refine ⟨C, hC.le, ?_⟩
  have he := hO.bound.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [he, self_mem_nhdsWithin] with t ht htpos
  have htpos' : 0 < t := htpos
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos htpos'] at ht
  rw [finiteTrajectory_apply hk t, ← finiteTrajectory_zero hk, finiteTrajectory_apply hk 0]
  exact ht

/-- The finite trajectory approaches its entrance vector at the rank-independent rate (31). -/
theorem finiteNorm_trajectory_sub_entrance_le {a : ℂ} (ha : a ∈ continuationDomain)
    (N : ℕ) {x : ℝ} (hx : 0 < x) :
    finiteNorm N (fun k => finiteTrajectory a N x k -
      projectModes (entranceFourierWeight a) k) ≤ x * coefficientBound a := by
  let ψ := projectModes (entranceFourierWeight a)
  let w : ℝ → ℕ → ℂ := fun t k => finiteTrajectory a N t k - ψ k
  let f : ℝ → ℕ → ℂ := fun _ k => I * ((k : ℂ) + 1) * ψ k
  have hd (t : ℝ) (ht : 0 < t) : HasInhomogeneousDerivAt a N f w t := by
    intro k hk
    have hz := hasInhomogeneousDerivAt_finiteTrajectory ha N ht k hk
    change HasDerivAt (fun y => finiteTrajectory a N y k - ψ k)
      (homogeneousSlope a N t (fun j => finiteTrajectory a N t j - ψ j) k +
        I * ((k : ℂ) + 1) * ψ k) t
    convert hz.sub_const (ψ k) using 1
    have hb := finite_entrance_balance ha N k hk
    change hierarchy a N ψ k + entranceForcing a k = 0 at hb
    unfold homogeneousSlope finiteEntranceSource
    rw [hierarchy_sub]
    linear_combination -(t : ℂ)⁻¹ * hb
  have hf : ∀ k, k ≤ N → ContinuousOn (fun t => f t k) (Ioi 0) :=
    fun _ _ => continuousOn_const
  have hbound (t : ℝ) (_ : 0 < t) : finiteNorm N (f t) ≤ ‖a‖ := by
    have h := finiteNorm_drift_entrance_le ha N
    have he : finiteNorm N (f t) =
        finiteNorm N (extend (drift N (entranceCoordinates a N))) := by
      apply finiteNorm_congr
      intro k hk
      let i : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      rw [show k = i.val from rfl, extend_apply]
      rfl
    rw [he]
    exact h
  have hO : ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, finiteNorm N (w t) ≤ C * t :=
    finiteNorm_eventually_le_mul (fun _ hk => finiteTrajectory_eventually_linear ha N hk)
  have h := finiteNorm_le_of_linear_entrance ha (norm_nonneg a) hd hf hbound hO hx
  simpa only [coefficientBound, mul_div_assoc] using h

end SineBetaBKT.FiniteEnergy
