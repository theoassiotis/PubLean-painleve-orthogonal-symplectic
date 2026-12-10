module

public import SineBetaBKT.PhaseTiltVariationEquation

/-! Positive moments of the actual tilt-variation candidate, uniformly on the
full unit time interval. The explicit integrable envelope also controls
compact-path suprema and is suitable for Lp(C) arguments. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SineBetaBKT.PhaseJacobian
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell : ℝ)

/-- The paper's pathwise integrating-factor estimate, with its exact constant
2, holds simultaneously throughout the full unit time interval. -/
theorem tiltCandidate_abs_le_jacobian_bound_sq : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 →
    |tiltCandidate B hB ℱ hBa hind α ha hc a ell T ω| ≤
      2 * unitIntervalJacobianBound (candidate B hB ℱ hBa hind α ha hc a ell) ω ^ 2 := by
  filter_upwards [candidate_continuous B hB ℱ hBa hind α ha hc a ell,
    tiltCandidate_eq_integral B hB ℱ hBa hind α ha hc a ell] with ω hJ hL
  let J : ℝ → ℝ := fun t => candidate B hB ℱ hBa hind α ha hc a ell t ω
  let K := unitIntervalJacobianBound (candidate B hB ℱ hBa hind α ha hc a ell) ω
  have hK0 : 0 ≤ K := le_max_left 0 _
  have hp t : 0 < J t := candidate_pos B hB ℱ hBa hind α ha hc a ell t ω
  have hbound t (ht : t ∈ Icc (0 : ℝ) 1) : max (J t) (J t)⁻¹ ≤ K := by
    have h := jacobian_value_le_bound hJ.continuousOn (fun t _ => hp t) ht
    simpa only [unitIntervalJacobianBound, unitIntervalSup, J, K] using h
  intro T hT
  have htT : (T : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨T.coe_nonneg, by exact_mod_cast hT⟩
  have hJT : J (T : ℝ) ≤ K := (le_max_left _ _).trans (hbound (T : ℝ) htT)
  have hI : ‖∫ r in Ioc (0 : ℝ) (T : ℝ), (Real.cos (α r.toNNReal ω) - 1) / J r‖ ≤ 2 * K := by
    have hnorm : ‖∫ r in Ioc (0 : ℝ) (T : ℝ), (Real.cos (α r.toNNReal ω) - 1) / J r‖ ≤
        (2 * K) * volume.real (Ioc (0 : ℝ) (T : ℝ)) := by
      apply norm_setIntegral_le_of_norm_le_const (μ := volume) (by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top)
      intro r hr
      have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans htT.2⟩
      have hnum : ‖Real.cos (α r.toNNReal ω) - 1‖ ≤ 2 := by
        rw [Real.norm_eq_abs]
        apply abs_le.mpr
        constructor <;> linarith [Real.neg_one_le_cos (α r.toNNReal ω), Real.cos_le_one (α r.toNNReal ω)]
      calc
        _ = ‖Real.cos (α r.toNNReal ω) - 1‖ * (J r)⁻¹ := by
          rw [norm_div, Real.norm_of_nonneg (hp r).le, div_eq_mul_inv]
        _ ≤ 2 * K := mul_le_mul hnum ((le_max_right _ _).trans (hbound r hr1))
          (inv_nonneg.mpr (hp r).le) (by norm_num)
    have hvol : volume.real (Ioc (0 : ℝ) (T : ℝ)) = (T : ℝ) := by
      rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal T.coe_nonneg]
    rw [hvol] at hnorm
    exact hnorm.trans (by nlinarith [htT.2])
  rw [hL T]
  change |J (T : ℝ) * _| ≤ 2 * K ^ 2
  rw [abs_mul, abs_of_pos (hp _)]
  have hmul := mul_le_mul hJT (show |∫ r in Ioc (0 : ℝ) (T : ℝ),
      (Real.cos (α r.toNNReal ω) - 1) / J r| ≤ 2 * K from hI)
    (abs_nonneg _) hK0
  nlinarith only [hmul]

/-- Explicit moment envelope for the entire tilt-candidate path. -/
def tiltMomentEnvelope (m : ℕ) (ω : Ω) : ℝ :=
  (2 : ℝ) ^ m * unitIntervalJacobianBound (candidate B hB ℱ hBa hind α ha hc a ell) ω ^ (2 * m)

lemma tiltMomentEnvelope_nonneg (m : ℕ) (ω : Ω) :
    0 ≤ tiltMomentEnvelope B hB ℱ hBa hind α ha hc a ell m ω := by
  exact mul_nonneg (pow_nonneg (by norm_num) m) (pow_nonneg (le_max_left 0 _) _)

lemma tiltCandidate_pow_le_envelope (m : ℕ) : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 →
    |tiltCandidate B hB ℱ hBa hind α ha hc a ell T ω| ^ m ≤
      tiltMomentEnvelope B hB ℱ hBa hind α ha hc a ell m ω := by
  filter_upwards [tiltCandidate_abs_le_jacobian_bound_sq B hB ℱ hBa hind α ha hc a ell] with ω hω
  intro T hT
  have h := pow_le_pow_left₀ (abs_nonneg _) (hω T hT) m
  simpa only [mul_pow, ← pow_mul, tiltMomentEnvelope] using h

/-- Compact absolute path supremum of the actual tilt candidate. -/
def unitIntervalTiltBound (ω : Ω) : ℝ :=
  max 0 (unitIntervalSup (fun t ω => |tiltCandidate B hB ℱ hBa hind α ha hc a ell t.toNNReal ω|) ω)

lemma unitIntervalTiltBound_nonneg (ω : Ω) :
    0 ≤ unitIntervalTiltBound B hB ℱ hBa hind α ha hc a ell ω := le_max_left 0 _

lemma unitIntervalTiltBound_aemeasurable :
    AEMeasurable (unitIntervalTiltBound B hB ℱ hBa hind α ha hc a ell) P := by
  apply aemeasurable_const.max
  apply unitIntervalSup_aemeasurable
  · intro t
    simpa only [Real.norm_eq_abs] using
      ((tiltCandidate_adapted B hB ℱ hBa hind α ha hc a ell t.toNNReal).mono
        (ℱ.le t.toNNReal)).measurable.norm
  · filter_upwards [tiltCandidate_continuous B hB ℱ hBa hind α ha hc a ell] with ω hω
    simpa only [Real.norm_eq_abs, Function.comp_def] using (hω.comp continuous_real_toNNReal).norm.continuousOn

lemma unitIntervalTiltBound_le : ∀ᵐ ω ∂P,
    unitIntervalTiltBound B hB ℱ hBa hind α ha hc a ell ω ≤
      2 * unitIntervalJacobianBound (candidate B hB ℱ hBa hind α ha hc a ell) ω ^ 2 := by
  filter_upwards [tiltCandidate_abs_le_jacobian_bound_sq B hB ℱ hBa hind α ha hc a ell] with ω hω
  apply max_le (mul_nonneg (by norm_num) (sq_nonneg _))
  apply csSup_le (show ((fun t => |tiltCandidate B hB ℱ hBa hind α ha hc a ell t.toNNReal ω|) ''
    Icc (0 : ℝ) 1).Nonempty from ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  exact hω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)

lemma unitIntervalTiltBound_pow_le_envelope (m : ℕ) : ∀ᵐ ω ∂P,
    unitIntervalTiltBound B hB ℱ hBa hind α ha hc a ell ω ^ m ≤
      tiltMomentEnvelope B hB ℱ hBa hind α ha hc a ell m ω := by
  filter_upwards [unitIntervalTiltBound_le B hB ℱ hBa hind α ha hc a ell] with ω hω
  have h := pow_le_pow_left₀ (unitIntervalTiltBound_nonneg B hB ℱ hBa hind α ha hc a ell ω) hω m
  simpa only [mul_pow, ← pow_mul, tiltMomentEnvelope] using h

variable (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)

include hcross hjoint in
/-- The explicit pathwise moment envelope is integrable with a uniform
expectation bound over indexed continuous adapted phases. -/
theorem uniform_tiltCandidate_moment_envelope
    {ι : Type*} (a : ℝ) (ha : 0 ≤ a) (ell : ι → ℝ) (hell : ∀ i, |ell i| ≤ 1)
    (α : ι → ℝ≥0 → Ω → ℝ) (hαa : ∀ i, StronglyAdapted ℱ (α i))
    (hαc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => α i t ω)) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (tiltMomentEnvelope B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) m) P ∧
      (∫ ω, tiltMomentEnvelope B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) m ω ∂P) ≤ C ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 →
        |tiltCandidate B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) T ω| ^ m ≤
          tiltMomentEnvelope B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) m ω := by
  intro m
  obtain ⟨C, hC, hMom⟩ := uniform_candidate_jacobian_moments B hB ℱ hBa hind hcross hjoint
    a ha ell hell α hαa hαc (2 * m)
  refine ⟨(2 : ℝ) ^ m * C, by positivity, ?_⟩
  intro i
  refine ⟨(hMom i).1.const_mul _, ?_,
    tiltCandidate_pow_le_envelope B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) m⟩
  rw [show (fun ω => tiltMomentEnvelope B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) m ω) =
      fun ω => (2 : ℝ) ^ m * unitIntervalJacobianBound
        (candidate B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i)) ω ^ (2 * m) from rfl,
    integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hMom i).2 (by positivity)

include hcross hjoint in
/-- Every natural fixed-time absolute moment is uniform jointly over the
phase index and all elapsed times T≤1. -/
theorem uniform_tiltCandidate_moments
    {ι : Type*} (a : ℝ) (ha : 0 ≤ a) (ell : ι → ℝ) (hell : ∀ i, |ell i| ≤ 1)
    (α : ι → ℝ≥0 → Ω → ℝ) (hαa : ∀ i, StronglyAdapted ℱ (α i))
    (hαc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => α i t ω)) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i T, T ≤ (1 : ℝ≥0) →
      Integrable (fun ω => |tiltCandidate B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) T ω| ^ m) P ∧
      (∫ ω, |tiltCandidate B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) T ω| ^ m ∂P) ≤ C := by
  intro m
  obtain ⟨C, hC, hEnv⟩ := uniform_tiltCandidate_moment_envelope B hB ℱ hBa hind hcross hjoint
    a ha ell hell α hαa hαc m
  refine ⟨C, hC, ?_⟩
  intro i T hT
  have hm : AEStronglyMeasurable (fun ω => |tiltCandidate B hB ℱ hBa hind
      (α i) (hαa i) (hαc i) a (ell i) T ω| ^ m) P := by
    convert (((tiltCandidate_adapted B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) T).mono
      (ℱ.le T)).aestronglyMeasurable.norm.pow m) using 1
  have hdom := (hEnv i).2.2.mono fun _ h => h T hT
  have hi := (hEnv i).1.mono' hm (hdom.mono fun ω h => by
    simpa only [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)] using h)
  exact ⟨hi, (integral_mono_ae hi (hEnv i).1 hdom).trans (hEnv i).2.1⟩

include hcross hjoint in
/-- The compact path supremum itself has uniform moments of every natural
order, giving the needed unit-interval Lp(C) moment control. -/
theorem uniform_unitIntervalTiltBound_moments
    {ι : Type*} (a : ℝ) (ha : 0 ≤ a) (ell : ι → ℝ) (hell : ∀ i, |ell i| ≤ 1)
    (α : ι → ℝ≥0 → Ω → ℝ) (hαa : ∀ i, StronglyAdapted ℱ (α i))
    (hαc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => α i t ω)) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => unitIntervalTiltBound B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) ω ^ m) P ∧
      (∫ ω, unitIntervalTiltBound B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) ω ^ m ∂P) ≤ C := by
  intro m
  obtain ⟨C, hC, hEnv⟩ := uniform_tiltCandidate_moment_envelope B hB ℱ hBa hind hcross hjoint
    a ha ell hell α hαa hαc m
  refine ⟨C, hC, ?_⟩
  intro i
  have hm : AEStronglyMeasurable (fun ω =>
      unitIntervalTiltBound B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) ω ^ m) P := by
    convert (unitIntervalTiltBound_aemeasurable B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i)).aestronglyMeasurable.pow m using 1
  have hdom := unitIntervalTiltBound_pow_le_envelope B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) m
  have hi := (hEnv i).1.mono' hm (hdom.mono fun ω h => by
    change ‖unitIntervalTiltBound B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) ω ^ m‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg
      (unitIntervalTiltBound_nonneg B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i) ω) m)]
    exact h)
  exact ⟨hi, (integral_mono_ae hi (hEnv i).1 hdom).trans (hEnv i).2.1⟩

end SineBetaBKT.PhaseJacobian
