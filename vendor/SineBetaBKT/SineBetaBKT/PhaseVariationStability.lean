module

public import SineBetaBKT.PhaseVariationErrorBounds
public import SineBetaBKT.PhasePathLp
public import SineBetaBKT.VariationalFourthMoment

/-! Uniform first-variation error on the last unit interval, given a
step-size-independent fourth moment for the actual phase quotient. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaBKT.CappedBrownianShift
open SineBetaBKT.VariationalMomentEstimate SineBetaBKT.ExponentialIto
open SineBetaBKT.FlowContinuousPathLp SineBetaBKT.PhaseJacobian
open SineBetaBKT.VariationalFourthMoment

namespace SineBetaBKT.CanonicalPhaseFamily

private theorem second_moment_of_envelope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f S : Ω → ℝ} (hm : AEStronglyMeasurable f P) (hS : MemLp S 2 P)
    (h : ∀ᵐ w ∂P, ‖f w‖ ≤ S w) :
    MemLp f 2 P ∧ (∫ w, f w^2 ∂P) ≤ ∫ w, S w^2 ∂P := by
  have hf := hS.mono' hm h
  refine ⟨hf, integral_mono_ae hf.integrable_sq hS.integrable_sq ?_⟩
  exact h.mono fun w hw => by
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg (f w)) hw 2

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)
variable (θ ell p q δ : ℝ)

local notation "Q" => directionalQuotient families θ ell δ p q
local notation "Z" => phaseVariationError families θ ell p q δ
local notation "D" => phaseVariationErrorDrift families θ ell p q δ
local notation "K" => phaseVariationErrorDiffusion families θ ell p q δ
local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "bind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC

/-- A fourth-moment bound for the actual quotient controls the error in
`L²` of the supremum norm to order `|δ|`. The final constant is independent
of the forcing parameter and the step size. -/
theorem phaseVariationError_maximum_L2_of_fourth_moment
    (hδ : δ ≠ 0) (A C : ℝ) (hA : |a| + |ell| ≤ A) (hC : 0 ≤ C)
    (h4 : ∀ t : ℝ≥0, t ≤ 1 → (∫ w, Q t w ^ 4 ∂P) ≤ C) :
    ∃ S : ContinuousPairPath → ℝ, MemLp S 2 P ∧
      (∫ w, S w ^ 2 ∂P) ≤
        ((16 + 160*(2*A^2 + 4)) * (4*(A^2*C + q^2*(1+C)) + 4*C) *
          Real.exp (16*(2*A^2 + 4) + 1)) * δ^2 ∧
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ 1 → ‖Z t w‖ ≤ S w := by
  let E := 2*A^2+4
  let F := 4*δ^2*(A^2*C + q^2*(1+C))
  let G := 4*δ^2*C
  have hZa := phaseVariationError_adapted families θ ell p q δ
  have hZc := phaseVariationError_continuous families θ ell p q δ
  have hDa := phaseVariationErrorDrift_adapted families θ ell p q δ
  have hDc := phaseVariationErrorDrift_continuous families θ ell p q δ
  have hKa := phaseVariationErrorDiffusion_adapted families θ ell p q δ
  have hKc := phaseVariationErrorDiffusion_continuous families θ ell p q δ
  have hex T := exists_phaseVariationError_L2_envelope families θ ell p q δ hδ T
  choose S hS hcap using hex
  have hZm T t (ht : t ≤ T) := second_moment_of_envelope (hZa.stronglyMeasurable (i := t)).aestronglyMeasurable
    (hS T) ((hcap T).mono fun _ h => (h t ht).1)
  have hDm T t (ht : t ≤ T) := second_moment_of_envelope (hDa.stronglyMeasurable (i := t)).aestronglyMeasurable
    (hS T) ((hcap T).mono fun _ h => (h t ht).2.1)
  have hKm j T t (ht : t ≤ T) := second_moment_of_envelope ((hKa j).stronglyMeasurable (i := t)).aestronglyMeasurable
    (hS T) ((hcap T).mono fun _ h => (h t ht).2.2 j)
  have hZh T := horizonIntegrand_memLp_two_of_second_moments ℱ Z hZa hZc
    (fun t => (hZm t t le_rfl).1) T _ (fun t ht => (hZm T t ht).2)
  have hDh T := horizonIntegrand_memLp_two_of_second_moments ℱ D hDa hDc
    (fun t => (hDm t t le_rfl).1) T _ (fun t ht => (hDm T t ht).2)
  have hKh j T := horizonIntegrand_memLp_two_of_second_moments ℱ (K j) (hKa j) (hKc j)
    (fun t => (hKm j t t le_rfl).1) T _ (fun t ht => (hKm j T t ht).2)
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ |a|+|ell|).trans hA
  have hA2 : (|a| + |ell|)^2 ≤ A^2 := pow_le_pow_left₀ (by positivity) hA 2
  have hQi4 (t : ℝ≥0) : Integrable (fun w => Q t w^4) P := by
    have h := (directionalQuotient_fixed_step_moments families θ ell δ p q hδ t t le_rfl 4).1
    convert h using 1
    funext w
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul, Real.norm_eq_abs, sq_abs]
  have hQi2 (t : ℝ≥0) : Integrable (fun w => Q t w^2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (directionalQuotient_fixed_step_moments families θ ell δ p q hδ t t le_rfl 2).1
  have hQ2 t (ht : t ≤ 1) : (∫ w, Q t w^2 ∂P) ≤ 1+C := by
    have hle := integral_mono (hQi2 t) ((integrable_const (1 : ℝ)).add (hQi4 t))
      (fun w => show Q t w^2 ≤ 1 + Q t w^4 by nlinarith [sq_nonneg ((Q t w)^2 - 1)])
    rw [integral_add' (integrable_const (1 : ℝ)) (hQi4 t)] at hle
    simp only [integral_const, probReal_univ, one_smul] at hle
    linarith only [hle, h4 t ht]
  have hDsec t (ht : t ≤ 1) :
      (∫ w, D t w^2 ∂P) ≤ 2*A^2*(∫ w, Z t w^2 ∂P) + F := by
    have hz := (hZm t t le_rfl).1.integrable_sq.const_mul (2*A^2)
    have hq4 := (hQi4 t).const_mul (A^2)
    have hq2 := (hQi2 t).const_mul (q^2)
    have hle := integral_mono (hDm t t le_rfl).1.integrable_sq (hz.add ((hq4.add hq2).const_mul (4*δ^2)))
      (fun w => (phaseVariationErrorDrift_sq_le families θ ell p q δ hδ t w).trans (by
        change _ ≤ 2*A^2*Z t w^2 + 4*δ^2*(A^2*Q t w^4 + q^2*Q t w^2)
        gcongr))
    rw [integral_add' hz ((hq4.add hq2).const_mul (4*δ^2)), integral_const_mul, integral_const_mul,
      integral_add' hq4 hq2, integral_const_mul, integral_const_mul] at hle
    exact hle.trans (by dsimp only [F]; gcongr; exacts [h4 t ht, hQ2 t ht])
  have hKsec j t (ht : t ≤ 1) :
      (∫ w, K j t w^2 ∂P) ≤ 2*(∫ w, Z t w^2 ∂P) + 2*δ^2*C := by
    have hz := (hZm t t le_rfl).1.integrable_sq.const_mul (2 : ℝ)
    have hq := (hQi4 t).const_mul (2*δ^2)
    have hle := integral_mono (hKm j t t le_rfl).1.integrable_sq (hz.add hq)
      (fun w => phaseVariationErrorDiffusion_sq_le families θ ell p q δ hδ j t w)
    rw [integral_add' hz hq, integral_const_mul, integral_const_mul] at hle
    exact hle.trans (by gcongr; exact h4 t ht)
  have hd T (hT : T ≤ 1) : horizonEnergy (P := P) D T ≤ E*horizonEnergy (P := P) Z T+F := by
    have hu := horizonEnergy_le_of_section_bound D Z T (hDh T) (hZh T) _ F
      (fun s hs => hDsec s (hs.trans hT))
    apply hu.trans
    have hz := horizonEnergy_nonneg (P := P) Z T
    have hf : 0 ≤ F := by dsimp [F]; positivity
    have hFT : F * (T : ℝ) ≤ F := mul_le_of_le_one_right hf (by exact_mod_cast hT)
    dsimp only [E]
    linarith only [hz, hFT]
  have hk T (hT : T ≤ 1) : (∑ j, horizonEnergy (P := P) (K j) T) ≤ E*horizonEnergy (P := P) Z T+G := by
    have hu (j : Fin 2) := horizonEnergy_le_of_section_bound (K j) Z T (hKh j T) (hZh T) _ (2*δ^2*C)
      (fun s hs => hKsec j s (hs.trans hT))
    rw [Fin.sum_univ_two]
    have hgT : 2*δ^2*C*(T : ℝ) ≤ 2*δ^2*C :=
      mul_le_of_le_one_right (by positivity) (by exact_mod_cast hT)
    have hz := mul_nonneg (sq_nonneg A) (horizonEnergy_nonneg (P := P) Z T)
    dsimp only [E, G]
    nlinarith only [hu 0, hu 1, hgT, hz]
  obtain ⟨W, hWm, _, hWi, hW, hWcap⟩ := scalar_linear_energy_maximum_L2 continuousDrivers b ℱ ba bind
    Z D hZa hDa hDc K hKa hKc hDh hKh (hZm 0 0 le_rfl).1
    (phaseVariationError_equation families θ ell p q δ hδ) hZc 1 E F G _
    (by dsimp [E]; positivity) (by dsimp [F]; positivity) (by dsimp [G]; positivity)
    (integral_nonneg fun _ => sq_nonneg _) (fun t ht => (hZm 1 t ht).2) hd hk
  have hz0 : (∫ w, Z 0 w^2 ∂P) = 0 := by
    rw [integral_congr_ae ((phaseVariationError_eq_zero_at_zero families θ ell p q δ hδ).mono
      fun _ hw => show _ = (0 : ℝ) by simp [hw]), integral_zero]
  rw [hz0] at hW
  refine ⟨W, (memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).2 hWi, hW.trans_eq ?_, hWcap⟩
  simp only [NNReal.coe_one, zero_add, one_mul, mul_one]
  dsimp only [E, F, G]
  ring_nf

section PathDerivatives

local notation "α" => phasePath (families θ) ell
local notation "αa" => phasePath_adapted (families θ) ell
local notation "αc" => phasePath_continuous (families θ) ell
local notation "V" => phaseDirectionalVariation families θ ell p q

theorem phaseDirectionalVariation_measurable (t : ℝ≥0) : Measurable (V t) :=
  (directionalCandidate_adapted continuousDrivers b ℱ ba bind α αa αc a ell p q).stronglyMeasurable.measurable

theorem phaseDirectionalVariation_continuous : ∀ᵐ w ∂P, Continuous (fun t => V t w) :=
  directionalCandidate_continuous continuousDrivers b ℱ ba bind α αa αc a ell p q

/-- Continuous-path version of the actual directional variation candidate. -/
def phaseVariationUnitPath : ContinuousPairPath → FlowContinuousPathLp.UnitPath :=
  unitPathVersion V (phaseDirectionalVariation_measurable families θ ell p q)
    (phaseDirectionalVariation_continuous families θ ell p q)

theorem phaseVariationUnitPath_ae_eq : ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) 1,
    phaseVariationUnitPath families θ ell p q w t = V t w :=
  unitPathVersion_ae_eq V (phaseDirectionalVariation_measurable families θ ell p q)
    (phaseDirectionalVariation_continuous families θ ell p q)

theorem phaseVariationUnitPath_memLp : MemLp (phaseVariationUnitPath families θ ell p q) 2 P := by
  obtain ⟨S, hS, hs⟩ := exists_directionalCandidate_L2_envelope continuousDrivers b ℱ ba bind
    (drivers_cross_increment_indep hBC)
    (drivers_joint_increment_indep hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC)
    α αa αc a ell p q 1
  exact unitPathVersion_memLp_of_envelope V (phaseDirectionalVariation_measurable families θ ell p q)
    (phaseDirectionalVariation_continuous families θ ell p q) hS hs

/-- `L²` class of the directional variation on the last unit interval. -/
def phaseVariationPathL2 : Lp FlowContinuousPathLp.UnitPath 2 P :=
  (phaseVariationUnitPath_memLp families θ ell p q).toLp (phaseVariationUnitPath families θ ell p q)

/-- Identify the candidate as the derivative in `L²` of continuous paths
once the actual quotients have a locally uniform fourth moment. -/
theorem hasDerivAt_phasePathL2_of_fourth_moment (C : ℝ) (hC : 0 ≤ C)
    (h4 : ∀ δ : ℝ, δ ≠ 0 → |δ| ≤ 1 → ∀ t : ℝ≥0, t ≤ 1 →
      (∫ w, directionalQuotient families θ ell δ p q t w ^ 4 ∂P) ≤ C) :
    HasDerivAt (fun s : ℝ => phasePathL2 (families (θ+s*p)) (ell+s*q))
      (phaseVariationPathL2 families θ ell p q) 0 := by
  let A := |a|+|ell|
  let bound := (16 + 160*(2*A^2 + 4)) * (4*(A^2*C + q^2*(1+C)) + 4*C) *
    Real.exp (16*(2*A^2 + 4) + 1)
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  apply hasDerivAt_of_quadratic_path_error
    (fun s => phaseUnitPath (families (θ+s*p)) (ell+s*q))
    (phaseVariationUnitPath families θ ell p q)
    (fun s => phaseUnitPath_memLp (families (θ+s*p)) (ell+s*q))
    (phaseVariationUnitPath_memLp families θ ell p q) bound hbound
  have hnear : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ), δ ∈ Icc (-1 : ℝ) 1 :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
  have hn : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ), δ ∈ ({0} : Set ℝ)ᶜ := self_mem_nhdsWithin
  filter_upwards [hnear, hn] with δ hδ hne
  have hδ0 : δ ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hne
  obtain ⟨S, hS, hSi, hest⟩ := phaseVariationError_maximum_L2_of_fourth_moment families θ ell p q δ
    hδ0 A C le_rfl hC (h4 δ hδ0 (abs_le.mpr hδ))
  refine ⟨S, hS, hSi, ?_⟩
  filter_upwards [hest, phaseUnitPath_ae_eq (families (θ+δ*p)) (ell+δ*q),
    phaseUnitPath_ae_eq (families θ) ell, phaseVariationUnitPath_ae_eq families θ ell p q] with w hw hv hu hj
  intro t
  have he : phaseUnitPath (families (θ + 0*p)) (ell + 0*q) = phaseUnitPath (families θ) ell := by
    rw [show ell + 0*q = ell by ring]
    exact congrArg (fun s => phaseUnitPath (families s) ell) (show θ + 0*p = θ by ring)
  rw [hv t, he, hu t, hj t]
  exact hw t t.property.2

end PathDerivatives

end SineBetaBKT.CanonicalPhaseFamily
