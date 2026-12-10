module

public import ExchangeableArrays.HankelHookInitialConditions
public import ExchangeableArrays.LaguerreJetConvergence
import Mathlib.Tactic.LinearCombination

/-! Time derivatives and hook initial conditions for the summed Hankel determinants. -/

@[expose] public section

noncomputable section

namespace ExchangeableArrays

/-- The partition-shifted Hankel determinant of the analytic entries from (45). -/
def integerLaguerreAnalyticHankel (l N d : ℕ) (lam : HankelPartition)
    (t : ℂ) (z : Fin l → ℂ) : ℂ :=
  shiftedHankelDet (fun m => integerLaguerreSeries l N d m t z) N lam

/-- First-time differentiation of the summed determinant, in the form of (55). -/
theorem hasDerivAt_integerLaguerreAnalyticHankel (l N d : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (z : Fin l → ℂ) :
    HasDerivAt (fun u => integerLaguerreAnalyticHankel l N d lam u z)
      (integerLaguerreAnalyticHankel l N d lam t z -
        (2 * (N : ℂ)⁻¹) * shiftedHankelTrace (fun m => integerLaguerreSeries l N d m t z)
          N lam 1) t := by
  let ψ (u : ℂ) (m : ℕ) := integerLaguerreSeries l N d m u z
  let χ (m : ℕ) := (N : ℂ)⁻¹ * (ψ t m - 2 * ψ t (m + 1))
  have hm : shiftedHankelMatrix χ N lam 0 =
      (N : ℂ)⁻¹ • shiftedHankelMatrix (ψ t) N lam 0 -
        (2 * (N : ℂ)⁻¹) • shiftedHankelMatrix (ψ t) N lam 1 := by
    unfold shiftedHankelMatrix
    split_ifs
    · ext i j
      simp only [χ, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_zero]
      ring
    · simp
  have h := hasDerivAt_shiftedHankelDet_of_entry_jets ψ χ N lam t
    (fun m => hasDerivAt_integerLaguerreSeries l N d m hN t z)
  rw [hm, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul] at h
  change HasDerivAt (fun u => integerLaguerreAnalyticHankel l N d lam u z)
    ((N : ℂ)⁻¹ * shiftedHankelTrace (ψ t) N lam 0 -
      (2 * (N : ℂ)⁻¹) * shiftedHankelTrace (ψ t) N lam 1) t at h
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [shiftedHankelTrace_zero, ← mul_assoc, inv_mul_cancel₀ hNc, one_mul] at h
  exact h

/-- The exact first-time trace identity in (51) for the analytic determinant. -/
theorem integerLaguerreAnalyticHankelTrace_one_eq_deriv (l N d : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (z : Fin l → ℂ) :
    shiftedHankelTrace (fun m => integerLaguerreSeries l N d m t z) N lam 1 =
      -(N : ℂ) / 2 * deriv (fun u => integerLaguerreAnalyticHankel l N d lam u z) t +
        (N : ℂ) / 2 * integerLaguerreAnalyticHankel l N d lam t z := by
  rw [(hasDerivAt_integerLaguerreAnalyticHankel l N d hN lam t z).deriv]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNc]
  ring

/-- Differentiating the summed determinant in higher time `j+2` gives its shifted trace. -/
theorem hasDerivAt_integerLaguerreAnalyticHankel_update (l N d : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (z : Fin l → ℂ) (j : Fin l) :
    HasDerivAt (fun u => integerLaguerreAnalyticHankel l N d lam t (Function.update z j u))
      ((N : ℂ)⁻¹ * shiftedHankelTrace (fun m => integerLaguerreSeries l N d m t z)
        N lam (j.val + 2)) (z j) := by
  let ψ (u : ℂ) (m : ℕ) := integerLaguerreSeries l N d m t (Function.update z j u)
  have hψ (m : ℕ) : HasDerivAt (fun u => ψ u m)
      ((N : ℂ)⁻¹ * ψ (z j) (m + (j.val + 2))) (z j) := by
    simpa only [ψ, Function.update_eq_self] using
      hasDerivAt_integerLaguerreSeries_update l N d m hN t z j
  have h := hasDerivAt_shiftedHankelDet_of_shift_jets ψ N lam (j.val + 2) (z j) hψ
  simpa only [ψ, Function.update_eq_self, integerLaguerreAnalyticHankel] using h

/-- Each higher shift is the corresponding coordinate derivative multiplied by the rank. -/
theorem integerLaguerreAnalyticHankelTrace_higher_eq_deriv (l N d : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (z : Fin l → ℂ) (j : Fin l) :
    shiftedHankelTrace (fun m => integerLaguerreSeries l N d m t z) N lam (j.val + 2) =
      (N : ℂ) * deriv
        (fun u => integerLaguerreAnalyticHankel l N d lam t (Function.update z j u)) (z j) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [(hasDerivAt_integerLaguerreAnalyticHankel_update l N d hN lam t z j).deriv,
    ← mul_assoc, mul_inv_cancel₀ hNc, one_mul]

local notation "hookOne" => hookHankelPartition 1 1 (by decide) (by decide)
local notation "hookTwo" => hookHankelPartition 2 1 (by decide) (by decide)
local notation "hookTwoColumn" => hookHankelPartition 2 2 (by decide) (by decide)

/-- The size-one hook formula for the analytic determinant at every tuple. -/
theorem integerLaguerreAnalyticHankel_size_one_initialCondition (l N d : ℕ) (hN : 0 < N)
    (t : ℂ) (z : Fin l → ℂ) :
    let H (u : ℂ) := integerLaguerreAnalyticHankel l N d emptyHankelPartition u z
    integerLaguerreAnalyticHankel l N d hookOne t z =
      -(N : ℂ) / 2 * deriv H t + (N : ℂ) / 2 * H t := by
  simpa only [shiftedHankelTrace_empty_one_eq_hook, integerLaguerreAnalyticHankel] using
    integerLaguerreAnalyticHankelTrace_one_eq_deriv l N d hN emptyHankelPartition t z

/-- Lemma 4.12 for the summed series at every complex tuple of times. -/
theorem integerLaguerreAnalyticHankel_size_two_initialConditions (l N d : ℕ) (hN : 0 < N)
    (t : ℂ) (z : Fin (l + 1) → ℂ) :
    let F (lam : HankelPartition) (u : ℂ) := integerLaguerreAnalyticHankel (l + 1) N d lam u z
    let H := F emptyHankelPartition
    let G := deriv (fun v => integerLaguerreAnalyticHankel (l + 1) N d emptyHankelPartition t
      (Function.update z 0 v)) (z 0)
    F hookTwo t =
      (N : ℂ) ^ 2 / 8 * iteratedDeriv 2 H t - (N : ℂ) ^ 2 / 4 * deriv H t +
        (N : ℂ) ^ 2 / 8 * H t + (N : ℂ) / 2 * G ∧
    F hookTwoColumn t =
      (N : ℂ) ^ 2 / 8 * iteratedDeriv 2 H t - (N : ℂ) ^ 2 / 4 * deriv H t +
        (N : ℂ) ^ 2 / 8 * H t - (N : ℂ) / 2 * G := by
  dsimp only
  let F (lam : HankelPartition) (u : ℂ) := integerLaguerreAnalyticHankel (l + 1) N d lam u z
  let H := F emptyHankelPartition
  let K := F hookOne
  let L := F hookTwo t
  let M := F hookTwoColumn t
  let G := deriv (fun v => integerLaguerreAnalyticHankel (l + 1) N d emptyHankelPartition t
    (Function.update z 0 v)) (z 0)
  let c : ℂ := 2 * (N : ℂ)⁻¹
  have h1 (u : ℂ) : HasDerivAt H (H u - c * K u) u := by
    have h := hasDerivAt_integerLaguerreAnalyticHankel (l + 1) N d hN emptyHankelPartition u z
    rw [shiftedHankelTrace_empty_one_eq_hook] at h
    exact h
  have h2 : HasDerivAt K (K t - c * (L + M)) t := by
    have h := hasDerivAt_integerLaguerreAnalyticHankel (l + 1) N d hN hookOne t z
    rw [shiftedHankelTrace_hook_one_eq_hooks] at h
    exact h
  have h1f : deriv H = fun u => H u - c * K u := funext fun u => (h1 u).deriv
  have h1d := (h1 t).deriv
  have hdd : iteratedDeriv 2 H t = (H t - c * K t) - c * (K t - c * (L + M)) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, h1f]
    exact ((h1 t).sub (h2.const_mul c)).deriv
  have hgd : G = (N : ℂ)⁻¹ * (L - M) := by
    have h := (hasDerivAt_integerLaguerreAnalyticHankel_update
      (l + 1) N d hN emptyHankelPartition t z 0).deriv
    simp only [Fin.val_zero, zero_add, shiftedHankelTrace_empty_two_eq_hooks] at h
    exact h
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  dsimp only [c] at h1d hdd
  field_simp [hNc] at h1d hdd hgd
  change L = (N : ℂ) ^ 2 / 8 * iteratedDeriv 2 H t - (N : ℂ) ^ 2 / 4 * deriv H t +
      (N : ℂ) ^ 2 / 8 * H t + (N : ℂ) / 2 * G ∧
    M = (N : ℂ) ^ 2 / 8 * iteratedDeriv 2 H t - (N : ℂ) ^ 2 / 4 * deriv H t +
      (N : ℂ) ^ 2 / 8 * H t - (N : ℂ) / 2 * G
  constructor
  · linear_combination ((2 * (N : ℂ) * h1d - hdd) / 4 - hgd) / 2
  · linear_combination ((2 * (N : ℂ) * h1d - hdd) / 4 + hgd) / 2

end ExchangeableArrays
