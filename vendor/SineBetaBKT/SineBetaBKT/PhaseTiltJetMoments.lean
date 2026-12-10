module

public import SineBetaBKT.PhaseSmoothTerminal
public import SineBetaBKT.PhaseTiltJetEquation
public import SineBetaBKT.VariationalUniformFamily

/-! The source induction for the uniform moments of the positive-order
variations. The rate bound uses the bounded trigonometric derivatives and
is independent of the forcing frequency and initial angle. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift
open SineBetaBKT.GaussianIBP SineBetaBKT.ItoParameterDifferentiation SineBetaBKT.PhaseSampleJets
open SineBetaBKT.PhaseHigherVariation SineBetaBKT.VariationalUniformFamily

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable (families : ∀ a x θ : ℝ, Family P hB hC hBC a x θ)
variable (a : ℝ)

local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "bind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC

/-- The smooth sample theorem required by Step 2, on the actual finite
canonical family used for the restart. Its higher variations are not
assumed to obey any estimates or stochastic equations. -/
def HasSmoothCanonicalTilt : Prop :=
  ∀ x, 1 ≤ x → ∀ θ, HasSmoothSampleParameters P (phasePath (families a x θ))

abbrev PhaseParameterBox (R : ℝ) := Ici (1 : ℝ) × ℝ × Icc (-R) R

set_option maxHeartbeats 1200000 in
/-- The positive-order phase jets have uniform moments at each time and
uniform moments of the continuous maximum on any finite prefix. -/
theorem tiltJet_uniform_moments_on_box (hS : HasSmoothCanonicalTilt families a)
    (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    UniformTimeSectionMoments P (fun (p : PhaseParameterBox R) =>
      parameterJets (phasePath (families a p.1.val p.2.1)) (n+1) p.2.2.val) ∧
    ∀ (T : ℝ≥0) (r : ℝ), 0 ≤ r →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p : PhaseParameterBox R, ∃ R : ContinuousPairPath → ℝ,
        Measurable R ∧ (∀ w, 0 ≤ R w) ∧ Integrable (fun w => R w ^ r) P ∧
        (∫ w, R w ^ r ∂P) ≤ C ∧
        (∀ᵐ w ∂P, ∀ t, t ≤ T →
          ‖parameterJets (phasePath (families a p.1.val p.2.1)) (n+1) p.2.2.val t w‖ ≤ R w) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let x := fun p : PhaseParameterBox R => p.1.val
    let θ := fun p : PhaseParameterBox R => p.2.1
    let l := fun p : PhaseParameterBox R => p.2.2.val
    let fam := fun p => families a (x p) (θ p)
    let U := fun p k => parameterJets (phasePath (fam p)) k (l p)
    let S := fun p => tiltJetData (fam p) (hS (x p) p.1.property (θ p)) (n+1) (l p)
    let G := fun p t w => driftRemainder a (l p) (fun k => U p k t w) n
    let H := fun p j t w => noiseRemainder j (fun k => U p k t w) n
    have hl (p : PhaseParameterBox R) : |l p| ≤ R := abs_le.mpr p.2.2.property
    have hHa (p : PhaseParameterBox R) (j : Fin 2) : StronglyAdapted ℱ (H p j) :=
      fun t => ((continuous_noiseRemainder j n).measurable.comp
        (measurable_jetCoordinates (fam p) (l p) t)).stronglyMeasurable
    have hMom (T : ℝ≥0) :=
      uniformAbsMoments_remainders_of_tilt_bound (P := P)
        (u := fun k (pt : PhaseParameterBox R × Iic T) => U pt.1 k pt.2.val)
        (ell := fun pt => l pt.1) a n R hR
        (fun pt => (((parameterJets_adapted _ ℱ (phasePath_adapted (fam pt.1)) 0
          (l pt.1) pt.2.val).mono (continuousPathFiltration.le _)).measurable.aemeasurable))
        (fun pt => hl pt.1) (fun k hk => (ih k hk).1 T)
    have hG : UniformTimeSectionMoments P G := fun T => (hMom T).1
    have hH : UniformTimeSectionMoments P (fun pj : PhaseParameterBox R × Fin 2 => H pj.1 pj.2) :=
      UniformTimeSectionMoments.pair_fin_two H (fun j T => (hMom T).2 j)
    have hD (p : PhaseParameterBox R) : ∀ᵐ w ∂P, ∀ t,
        ‖(S p).drift t w‖ ≤ (|a|+R+1)*‖(S p).state t w‖ + ‖G p t w‖ := by
      refine Eventually.of_forall fun w t => ?_
      change ‖driftJet a (forcing a (x p) (t : ℝ)) (l p) (fun k => U p k t w) (n+1)‖ ≤
        (|a|+R+1)*‖U p (n+1) t w‖ + ‖G p t w‖
      rw [driftJet_eq_linear_add_remainder]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        ((variationRate_norm_le (families a (x p)) (θ p) (l p) t w).trans
          ((add_le_add_right (hl p) _).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)) _
    have hK (p : PhaseParameterBox R) (j : Fin 2) : ∀ᵐ w ∂P, ∀ t,
        ‖(S p).noise j t w‖ ≤ (|a|+R+1)*‖(S p).state t w‖ + ‖H p j t w‖ := by
      refine Eventually.of_forall fun w t => ?_
      change ‖noiseJet j (fun k => U p k t w) (n+1)‖ ≤
        (|a|+R+1)*‖U p (n+1) t w‖ + ‖H p j t w‖
      rw [noiseJet_eq_linear_add_remainder]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        ((PhaseJacobian.noise_bound (U p 0) j t w).trans (le_add_of_nonneg_left (add_nonneg (abs_nonneg a) hR)))
        (norm_nonneg _)) _
    have hE p := tiltJetData_equation (fam p) (hS (x p) p.1.property (θ p)) (n+1) (l p)
    have h0 (p : PhaseParameterBox R) : (S p).state 0 =ᵐ[P] 0 :=
      (tiltJetData_initial_succ (fam p) (hS (x p) p.1.property (θ p))).mono fun w hw =>
        hw n (l p)
    have hm : 0 ≤ |a|+R+1 := by positivity
    have hcross := drivers_cross_increment_indep hBC
    have hjoint := drivers_joint_increment_indep hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC
    exact ⟨scalar_uniform_time_section_moments continuousDrivers b ℱ ba bind hcross hjoint
      S hE h0 G H hHa hG hH _ hm hD hK,
      scalar_uniform_real_path_envelopes continuousDrivers b ℱ ba bind hcross hjoint
        S hE h0 G H hHa hG hH _ hm hD hK⟩


/-- The unit tilt box used for the estimates of Lemma 3.1. -/
theorem tiltJet_uniform_moments (hS : HasSmoothCanonicalTilt families a) (n : ℕ) :
    UniformTimeSectionMoments P (fun (p : FinitePhaseParameters) =>
      parameterJets (phasePath (families a p.1.val p.2.1)) (n+1) p.2.2.val) ∧
    ∀ (T : ℝ≥0) (r : ℝ), 0 ≤ r →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p : FinitePhaseParameters, ∃ R : ContinuousPairPath → ℝ,
        Measurable R ∧ (∀ w, 0 ≤ R w) ∧ Integrable (fun w => R w ^ r) P ∧
        (∫ w, R w ^ r ∂P) ≤ C ∧
        (∀ᵐ w ∂P, ∀ t, t ≤ T →
          ‖parameterJets (phasePath (families a p.1.val p.2.1)) (n+1) p.2.2.val t w‖ ≤ R w) :=
  tiltJet_uniform_moments_on_box families a hS 1 zero_le_one n

/-- Step 2 of the Fourier proof now takes only the smooth sample version.
The estimates, including inverse moments, follow on the canonical basis. -/
theorem hasFinitePhaseFlowRegularity_of_smooth_sample_parameters (ha : 0 < a)
    (hS : HasSmoothCanonicalTilt families a) :
    HasFinitePhaseFlowRegularity P endpoint (canonicalTerminalPhase families a) := by
  apply hasFinitePhaseFlowRegularity_of_smooth_and_positive_moments families ha
  · exact fun x hx θ => (hS x hx θ).mono fun _ hw => hw.1 1
  · intro k
    apply (((tiltJet_uniform_moments families a hS k).1 1).reindex
      (fun p : FinitePhaseParameters => (p, (⟨1, le_rfl⟩ : Iic (1 : ℝ≥0))))).congr
    intro p
    exact (parameterJets_ae_eq_iterated (hS p.1.val p.1.property p.2.1)).mono fun _ hw =>
      hw (k+1) p.2.2.val 1

end SineBetaBKT.CanonicalPhaseFamily

namespace SineBetaBKT

open CanonicalPhaseFamily SineBetaBKT.Fourier

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable (families : ∀ a x θ : ℝ, Family P hB hC hBC a x θ)

/-- Theorem 1.1 with the smooth sample version and the published phase and
even-coupling inputs. The differentiated Itô equations, uniform moments,
inverse moments, and Fourier integration by parts are consequences. -/
theorem theorem11_of_canonical_smooth_samples {ν : ℝ → ℝ → Measure ℝ}
    (hprob : ∀ a : ℝ, 0 < a → ∀ x : ℝ, 0 < x → IsProbabilityMeasure (ν a x))
    (hIto : ∀ a : ℝ, 0 < a → HasPhaseItoExpectationEquation a (ν a))
    (hseries : HasQuValkoRawSeries ν)
    (hentrance : ∀ a : ℝ, 1 < a → Tendsto (fun x => phaseMoments (ν a) x 1)
      (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hSmooth : ∀ a : ℝ, 0 < a → HasSmoothCanonicalTilt families a)
    {η : ℝ → ℝ → Measure ℝ} (hη : ∀ a x : ℝ, 0 < a → 1 ≤ x → IsProbabilityMeasure (η a x))
    (hRestart : ∀ a x : ℝ, 0 < a → 1 ≤ x → ∀ n : ℤ, phaseMoments (ν a) x n =
      ∫ θ, (∫ ω, phaseCharacter n (canonicalTerminalPhase families a x θ 0 ω) ∂P) ∂η a x)
    {D : ℕ → ℕ → ℝ × ℝ → ℝ}
    (hF : HasForresterEvenScaling D) (hAN : HasAssiotisNajnudelEvenPairConvergence D)
    (hLead : HasForresterEvenLeadingTerm Selberg.evenProfile) : theorem11Statement :=
  theorem11_of_canonical_flow_inputs families hprob hIto hseries hentrance
    (fun a ha => hasFinitePhaseFlowRegularity_of_smooth_sample_parameters families a ha (hSmooth a ha))
    hη hRestart hF hAN hLead

end SineBetaBKT
