module

public import SineBetaBKT.PhaseVariationStability
public import SineBetaBKT.VariationalFourthMoment
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! First derivatives of the actual canonical solution family. The derivative
is in `L²` of continuous paths, and evaluation at elapsed time one gives the
derivative of the terminal phase in `L²`. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift
open SineBetaBKT.VariationalFourthMoment SineBetaBKT.PhaseJacobian

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)
variable (θ ell : ℝ)

/-- A fourth-moment bound independent of the forcing, initial phase, and step. -/
def directionalQuotientFourthBound (A p q : ℝ) : ℝ :=
  8 * (p^4 + 12*(2*|q|)^4) * Real.exp (16 * quadraticEnergyCoeff (A+1) + 1)

theorem directionalQuotientFourthBound_nonneg (A p q : ℝ) : 0 ≤ directionalQuotientFourthBound A p q := by
  unfold directionalQuotientFourthBound
  positivity

/-- The bounded secant coefficients imply uniform fourth moments for the
genuine common-driver difference quotients. -/
theorem directionalQuotient_fourth_moment (δ p q : ℝ) (hδ : δ ≠ 0) (A : ℝ) (hA : |a|+|ell| ≤ A)
    (t : ℝ≥0) (ht : t ≤ 1) :
    (∫ w, directionalQuotient families θ ell δ p q t w ^ 4 ∂P) ≤ directionalQuotientFourthBound A p q := by
  let Q := directionalQuotient families θ ell δ p q
  let D := directionalQuotientDrift families θ ell δ p q
  let K := directionalQuotientNoise families θ ell δ p q
  let M := A+1
  let R := 2*|q|
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ |a|+|ell|).trans hA
  have hD : ∀ᵐ w ∂P, ∀ t, ‖D t w‖ ≤ M * ‖Q t w‖ + R := by
    apply Eventually.of_forall
    intro w t
    let u := phasePath (families θ) ell t w
    let v := phasePath (families (θ+δ*p)) (ell+δ*q) t w
    have hcos : ‖Real.cos v - 1‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [norm_one, Real.norm_eq_abs]
      linarith [Real.abs_cos_le_one v]
    change ‖phaseDriftSecant a ell u v * Q t w + q * (Real.cos v - 1)‖ ≤ _
    apply (norm_add_le _ _).trans
    simp only [norm_mul, Real.norm_eq_abs q]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right ((phaseDriftSecant_bound a ell u v).trans (by dsimp [M]; linarith)) (norm_nonneg _)
    · exact (mul_le_mul_of_nonneg_left hcos (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hK (j : Fin 2) : ∀ᵐ w ∂P, ∀ t, ‖K j t w‖ ≤ M * ‖Q t w‖ := by
    apply Eventually.of_forall
    intro w t
    change ‖phaseNoiseSecant j _ _ * Q t w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((phaseNoiseSecant_bound _ _ _).trans (by dsimp [M]; linarith)) (norm_nonneg _)
  have hpow (z : ℝ) : ‖z‖ ^ 4 = z ^ 4 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul, Real.norm_eq_abs, sq_abs]
  have h4 s : Integrable (fun w => Q s w^4) P := by
    simpa only [hpow] using (directionalQuotient_fixed_step_moments families θ ell δ p q hδ s s le_rfl 4).1
  have hcap (T : ℝ≥0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ T, (∫ w, Q s w^4 ∂P) ≤ C := by
    let L := (Nat.factorial 4 : ℝ) * Real.exp (|p| + |δ⁻¹| *
      ((driftBound a x (ell + δ*q) : ℝ) + (driftBound a x ell : ℝ)) * (T : ℝ)) *
      (4 * Real.exp (2 * (4 * |δ⁻¹|)^2 * (T : ℝ)))
    refine ⟨L, by dsimp [L]; positivity, fun s hs => ?_⟩
    simpa only [hpow] using (directionalQuotient_fixed_step_moments families θ ell δ p q hδ s T hs 4).2
  have hm := scalar_linear_fourth_moment_bound continuousDrivers (continuousDrivers_isBrownian P hB hC)
    continuousPathFiltration continuousDrivers_stronglyAdapted
    (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC)
    (drivers_cross_increment_indep hBC)
    (drivers_joint_increment_indep hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC)
    Q D (directionalQuotient_adapted families θ ell δ p q) (directionalQuotientDrift_adapted families θ ell δ p q)
    (directionalQuotient_continuous families θ ell δ p q) (directionalQuotientDrift_continuous families θ ell δ p q)
    K (directionalQuotientNoise_adapted families θ ell δ p q) (directionalQuotientNoise_continuous families θ ell δ p q)
    (directionalQuotient_residual families θ ell δ p q hδ) M R hD hK h4 hcap 1 t ht
  have h0 : (∫ w, Q 0 w ^ 4 ∂P) = p^4 := by
    rw [integral_congr_ae ((directionalQuotient_initial families θ ell δ p q hδ).mono fun _ hp =>
      congrArg (· ^ 4 : ℝ → ℝ) hp)]
    simp
  rw [h0, NNReal.coe_one, one_pow, mul_one, one_add_one_eq_two] at hm
  refine hm.trans ?_
  unfold directionalQuotientFourthBound
  change 8 * (p^4 + 12*(2*|q|)^4) * Real.exp ((8*2*quadraticEnergyCoeff M+1)*(t : ℝ)) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (8*2*quadraticEnergyCoeff M+1) * 1 := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ 1 from ht)
      (by linarith only [quadraticEnergyCoeff_nonneg M])
    _ = _ := by dsimp only [M]; ring

/-- First directional derivative of the actual common-driver finite phase
in the Banach space `L²(C([0,1]))`. -/
theorem hasDerivAt_phasePathL2 (p q : ℝ) :
    HasDerivAt (fun s : ℝ => phasePathL2 (families (θ+s*p)) (ell+s*q))
      (phaseVariationPathL2 families θ ell p q) 0 := by
  have hbound := directionalQuotientFourthBound_nonneg (|a|+|ell|) p q
  apply hasDerivAt_phasePathL2_of_fourth_moment families θ ell p q _ hbound
  intro δ hδ _ t ht
  exact directionalQuotient_fourth_moment families θ ell δ p q hδ (|a|+|ell|) le_rfl t ht

/-- Terminal phase as an actual `L²` equivalence class. -/
def terminalL2 {s : ℝ} (fam : Family P hB hC hBC a x s) (l : ℝ) : Lp ℝ 2 P :=
  (memLp_terminal fam l).toLp (terminal fam l)

/-- Evaluation at the paper's terminal time, on path-valued `L²` classes. -/
def terminalEvaluationL2 : Lp FlowContinuousPathLp.UnitPath 2 P →L[ℝ] Lp ℝ 2 P :=
  (ContinuousMap.evalCLM ℝ (⟨1, by simp⟩ : Icc (0 : ℝ≥0) 1)).compLpL 2 P

theorem terminalEvaluationL2_phasePathL2 (fam : Family P hB hC hBC a x θ) :
    terminalEvaluationL2 (phasePathL2 fam ell) = terminalL2 fam ell := by
  unfold terminalEvaluationL2
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := P)
    (ContinuousMap.evalCLM ℝ (⟨1, by simp⟩ : Icc (0 : ℝ≥0) 1)) (phasePathL2 fam ell),
    MemLp.coeFn_toLp (phaseUnitPath_memLp fam ell), MemLp.coeFn_toLp (memLp_terminal fam ell),
    phaseUnitPath_ae_eq fam ell] with w hEval h₁ h₂ hpath
  rw [hEval]
  change (phasePathL2 fam ell w) ⟨1, by simp⟩ = terminalL2 fam ell w
  rw [show phasePathL2 fam ell w = phaseUnitPath fam ell w from h₁,
    show terminalL2 fam ell w = terminal fam ell w from h₂, hpath ⟨1, by simp⟩]
  rfl

/-- First directional derivative of the terminal phase on the same actual
Brownian model. -/
theorem hasDerivAt_terminalL2 (p q : ℝ) :
    HasDerivAt (fun s : ℝ => terminalL2 (families (θ+s*p)) (ell+s*q))
      (terminalEvaluationL2 (phaseVariationPathL2 families θ ell p q)) 0 := by
  have h := terminalEvaluationL2.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_phasePathL2 families θ ell p q)
  simpa only [Function.comp_def, terminalEvaluationL2_phasePathL2] using h

end SineBetaBKT.CanonicalPhaseFamily
