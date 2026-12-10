module

public import PainleveOrthogonalSymplectic.RHFiniteErrorEvaluation
public import PainleveOrthogonalSymplectic.RHFiniteErrorMultiplication
import all PainleveOrthogonalSymplectic.MomentMajorants
import all PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The differentiated resolvent applies to the assembled physical contour
as soon as its symbol has the component estimates and the actual error has
the Cauchy representation. -/

open Set ContinuousLinearMap
open scoped ContDiff

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

open private rpow_mul_rhoLogFactor_le rhoLogFactor from PainleveOrthogonalSymplectic.MomentMajorants
open private iteratedDeriv_clm_comp from PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient

variable {κ : Type*} [Fintype κ]

@[no_expose] def finiteErrorContourRealRightJumpCLM (L : κ → ℝ) :
    FiniteErrorContourLInf L →L[ℝ]
      (FiniteErrorContourL2 (Fin 2) κ L →L[ℝ] FiniteErrorContourL2 (Fin 2) κ L) :=
  (restrictScalarsL ℂ _ _ ℝ ℝ).comp ((finiteErrorContourRightJumpCLM L).restrictScalars ℝ)

theorem finiteErrorContourRealRightJumpCLM_apply {L : κ → ℝ}
    (D : FiniteErrorContourLInf L) :
    finiteErrorContourRealRightJumpCLM L D = (finiteErrorContourRightJump D).restrictScalars ℝ := by
  change (finiteErrorContourRightJumpCLM L D).restrictScalars ℝ = _
  rw [finiteErrorContourRightJumpCLM_apply]

/-- At sufficiently large ranks the actual finite-contour Cauchy-minus
perturbation is a contraction on the whole prescribed small-time interval. -/
theorem exists_large_rank_finiteErrorContour_small_norm {L : κ → ℝ}
    {a : ℝ} (ha : -1 < a) {s : Set ℝ} (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (P : FiniteErrorContourL2 (Fin 2) κ L →L[ℝ] FiniteErrorContourL2 (Fin 2) κ L)
    (D : ℕ → ℝ → FiniteErrorContourLInf L) {N₀ : ℕ} {B : ℝ} (hB : 0 < B)
    (hD : ∀ N ≥ N₀, ∀ x ∈ s, ‖D N x‖ ≤ B * rho a 0 x / (N : ℝ)) :
    ∃ N₁ > N₀, ∀ N ≥ N₁, ∀ x ∈ s,
      ‖P.comp (finiteErrorContourRealRightJumpCLM L (D N x))‖ ≤ 1/2 := by
  have hshape : 0 < a+1 := by linarith
  let K := 2 + 1/(a+1)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * ‖P‖ * B * K)
  let N₁ := max (N₀+1) n
  refine ⟨N₁, (Nat.lt_succ_self _).trans_le (le_max_left _ _), fun N hN x hx => ?_⟩
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr
    ((Nat.zero_lt_succ N₀).trans_le ((le_max_left _ _).trans hN))
  have hN₀ : N₀ ≤ N := (Nat.le_succ _).trans ((le_max_left _ _).trans hN)
  have hN' : (n : ℝ) ≤ N := by exact_mod_cast (le_max_right (N₀+1) n).trans hN
  have hρ : rho a 0 x ≤ K := by
    have h := rpow_mul_rhoLogFactor_le a hshape (hs x hx).1 (hs x hx).2
    change 1 + x ^ (a + 1 - (0 : ℕ)) * rhoLogFactor a x ≤ K
    simp only [Nat.cast_zero, sub_zero, K]
    linarith
  rw [finiteErrorContourRealRightJumpCLM_apply]
  calc
    _ ≤ ‖P‖ * ‖(finiteErrorContourRightJump (D N x)).restrictScalars ℝ‖ := opNorm_comp_le _ _
    _ = ‖P‖ * ‖finiteErrorContourRightJump (D N x)‖ := by rw [norm_restrictScalars]
    _ ≤ ‖P‖ * (2 * ‖D N x‖) := by
      gcongr
      exact norm_finiteErrorContourRightJump_le _
    _ ≤ ‖P‖ * (2 * (B * rho a 0 x / (N : ℝ))) := by
      gcongr
      exact hD N hN₀ x hx
    _ ≤ ‖P‖ * (2 * (B * K / (N : ℝ))) := by
      gcongr
    _ ≤ 1 / 2 := by
      have h := hn.trans_le hN'
      apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
      field_simp [hNpos.ne'] at *
      linarith

/-- Genuine operator-norm jets follow from the norm jets of the full
physical jump symbol, with no differentiation of the contour geometry. -/
theorem norm_iteratedDeriv_finiteErrorContourRightJump_le {L : κ → ℝ}
    {D : ℝ → FiniteErrorContourLInf L} {x : ℝ} (k : ℕ) (hD : ContDiffAt ℝ k D x) :
    ‖iteratedDeriv k (fun y => finiteErrorContourRealRightJumpCLM L (D y)) x‖ ≤
      2 * ‖iteratedDeriv k D x‖ := by
  rw [iteratedDeriv_clm_comp (finiteErrorContourRealRightJumpCLM L) hD,
    finiteErrorContourRealRightJumpCLM_apply, norm_restrictScalars]
  exact norm_finiteErrorContourRightJump_le _

end PainleveOrthogonalSymplectic
