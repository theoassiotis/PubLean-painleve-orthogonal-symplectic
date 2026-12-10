module

public import SineBetaBKT.CanonicalPhaseFamily
public import SineBetaBKT.PhaseFlowEnvelope
public import SineBetaBKT.SelbergEvenInputs

/-! Lemma 3.1 from a regular version of the actual canonical finite phase and
the Qu–Valkó restart law. The smooth-flow estimates are explicit inputs. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

open MeasureTheory Filter Set ProbabilityTheory
open SineBetaBKT.Fourier GaussianIBP CappedBrownianShift CanonicalPhaseFamily
open scoped Topology

/-- Parameter triples in the uniform stochastic estimate. -/
abbrev FinitePhaseParameters := Ici (1 : ℝ) × ℝ × Icc (-1 : ℝ) 1

/-- The regularity needed for the source weighted differentiation, for a terminal
phase family indexed by x, the initial phase, and the drift tilt. -/
structure HasFinitePhaseFlowRegularity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (F : ℝ → ℝ → ℝ → Ω → ℝ) : Prop where
  smooth : ∀ x, 1 ≤ x → ∀ θ, ∀ᵐ ω ∂P, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => F x θ t ω) ∧
    ∀ t ∈ Ioo (-1 : ℝ) 1, deriv (fun s => F x θ s ω) t ≠ 0
  reciprocalJets : ∀ k, UniformAbsMoments P
    (fun (p : FinitePhaseParameters) ω => phaseFlowJet (F p.1.val p.2.1) k p.2.2.val ω)

/-- The flow regularity premise can be supplied by ordinary terminal
derivative moments and the moments of the inverse first derivative. -/
theorem hasFinitePhaseFlowRegularity_of_derivative_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {F : ℝ → ℝ → ℝ → Ω → ℝ}
    (hSmooth : ∀ x, 1 ≤ x → ∀ θ, ∀ᵐ w ∂P, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => F x θ t w) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, deriv (fun s => F x θ s w) t ≠ 0)
    (hDerivative : ∀ k, UniformAbsMoments P (fun (p : FinitePhaseParameters) w =>
      iteratedDeriv (k + 1) (fun t => F p.1.val p.2.1 t w) p.2.2.val))
    (hInverse : UniformAbsMoments P (fun (p : FinitePhaseParameters) w =>
      (iteratedDeriv 1 (fun t => F p.1.val p.2.1 t w) p.2.2.val)⁻¹)) :
    HasFinitePhaseFlowRegularity P Z F := by
  refine ⟨hSmooth, fun k => ?_⟩
  exact uniformAbsMoments_reciprocalJet hInverse hDerivative k

section Canonical

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable (families : ∀ a x θ : ℝ, Family P hB hC hBC a x θ)

/-- Terminal phase at source time zero of the chosen family of canonical
solutions. A suitable smooth version can be supplied as this family. -/
noncomputable def canonicalTerminalPhase (a x θ : ℝ) : ℝ → ContinuousPairPath → ℝ :=
  terminal (families a x θ)

private theorem canonical_phaseFlow_recursive_ibp
    {a x θ : ℝ} (hx : 1 ≤ x)
    (hreg : HasFinitePhaseFlowRegularity P endpoint (canonicalTerminalPhase families a))
    (n : ℤ) (j : ℕ) :
    let F := canonicalTerminalPhase families a x θ
    (∫ ω, (Complex.I * (n : ℂ) * phaseCharacter n (F 0 ω)) *
        (phaseFlowWeight endpoint F j 0 ω : ℂ) ∂P) =
      ∫ ω, phaseCharacter n (F 0 ω) * (phaseFlowWeight endpoint F (j + 1) 0 ω : ℂ) ∂P := by
  let fam := families a x θ
  let F := terminal fam
  have hF t : AEStronglyMeasurable (F t) P := (measurable_terminal fam t).aestronglyMeasurable
  have hZm : Measurable endpoint := measurable_continuousFirstDriver 1
  have hZ := endpoint_hasLaw hB
  have hJet k : UniformAbsMoments P (fun (t : Icc (-1 : ℝ) 1) ω => phaseFlowJet F k t.val ω) :=
    (hreg.reciprocalJets k).reindex (fun t => (⟨x, hx⟩, θ, t))
  have hsmooth := hreg.smooth x hx θ
  apply phaseFlow_recursive_ibp hZm hZ hF hsmooth hJet n j
    (phaseFlow_derivative_envelope hZ hsmooth hJet n j)
  apply Eventually.of_forall
  intro t
  apply phaseFlowWeightedCharacter_tilt (measurable_continuousTau t) t hZm
    (map_tau_eq_tilt hB hBC t)
  · apply Eventually.of_forall
    intro ω
    simpa only [endpoint, NNReal.coe_one, mul_one] using continuousFirstDriver_tau t ω 1 le_rfl
  · exact hsmooth.mono (fun _ h => h.1.continuous)
  · exact fun r => terminal_covariance fam r t
  · exact phaseFlowWeightedCharacter_aestronglyMeasurable hZ (hF 0) hJet n j

/-- The actual finite-phase kernel yields all Fourier power bounds, once the
stated flow estimates and the source Markov restart are supplied. -/
theorem hasAllPowerBounds_of_canonical_flow
    {a : ℝ} {q : ℝ → Modes} {η : ℝ → Measure ℝ}
    (hreg : HasFinitePhaseFlowRegularity P endpoint (canonicalTerminalPhase families a))
    (hη : ∀ x, 1 ≤ x → IsProbabilityMeasure (η x))
    (hRestart : ∀ x, 1 ≤ x → ∀ n : ℤ, q x n =
      ∫ θ, (∫ ω, phaseCharacter n (canonicalTerminalPhase families a x θ 0 ω) ∂P) ∂η x) :
    HasAllPowerBounds q 0 := by
  let F := canonicalTerminalPhase families a
  let A := fun x θ n ω => phaseCharacter n (F x θ 0 ω)
  let H := fun x θ s ω => phaseFlowWeight endpoint (F x θ) s 0 ω
  have hZ : UniformAbsMoments P (fun (_ : FinitePhaseParameters) ω => endpoint ω) :=
    UniformAbsMoments.of_standardGaussian (fun _ => endpoint_hasLaw hB)
  have hT : UniformAbsMoments P (fun (p : FinitePhaseParameters) (_ : ContinuousPairPath) => p.2.2.val) :=
    UniformAbsMoments.of_bounded (fun _ => aemeasurable_const) (by norm_num : (0 : ℝ) ≤ 1)
      (fun i _ => abs_le.mpr i.2.2.property)
  have hH s := WeightExpression.uniformAbsMoments_eval (hZ.add hT)
    hreg.reciprocalJets (WeightExpression.sourceWeight s)
  refine hasAllPowerBounds_of_markov_ibp (μ := fun _ _ => P) (ν := η) (A := A) (H := H)
    (fun _ _ _ => inferInstance) hη ?_ ?_ ?_ ?_ ?_ hRestart
  · intro x hx θ n
    apply (continuous_phaseCharacter n).comp_aestronglyMeasurable
    exact (measurable_terminal (families a x θ) 0).aestronglyMeasurable
  · exact fun _ _ _ _ _ => norm_phaseCharacter _ _
  · exact fun _ _ _ _ => rfl
  · intro s
    obtain ⟨C, hC, hM⟩ := (hH s).bound 1
    refine ⟨C, hC, fun x hx θ => ?_⟩
    let i : FinitePhaseParameters := (⟨x, hx⟩, θ, ⟨0, by norm_num⟩)
    have hmeas : AEStronglyMeasurable (H x θ s) P := ((hH s).aemeasurable i).aestronglyMeasurable
    have h := hM i
    have hI : Integrable (fun ω => |H x θ s ω|) P := by
      simpa only [pow_one, H, F, i, phaseFlowWeight] using h.1
    refine ⟨(integrable_norm_iff hmeas).mp (by simpa only [Real.norm_eq_abs] using hI), ?_⟩
    simpa only [pow_one, H, F, i, phaseFlowWeight] using h.2
  · exact fun _ hx _ n j => canonical_phaseFlow_recursive_ibp families hx hreg n j

/-- The exact Theorem 1.1 with the stochastic decay derived from the canonical
phase regularity and the published restart law. -/
theorem theorem11_of_canonical_flow_inputs {ν : ℝ → ℝ → Measure ℝ}
    (hprob : ∀ a : ℝ, 0 < a → ∀ x : ℝ, 0 < x → IsProbabilityMeasure (ν a x))
    (hIto : ∀ a : ℝ, 0 < a → HasPhaseItoExpectationEquation a (ν a))
    (hseries : HasQuValkoRawSeries ν)
    (hentrance : ∀ a : ℝ, 1 < a → Tendsto (fun x => phaseMoments (ν a) x 1)
      (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hreg : ∀ a : ℝ, 0 < a →
      HasFinitePhaseFlowRegularity P endpoint (canonicalTerminalPhase families a))
    {η : ℝ → ℝ → Measure ℝ} (hη : ∀ a x : ℝ, 0 < a → 1 ≤ x → IsProbabilityMeasure (η a x))
    (hRestart : ∀ a x : ℝ, 0 < a → 1 ≤ x → ∀ n : ℤ, phaseMoments (ν a) x n =
      ∫ θ, (∫ ω, phaseCharacter n (canonicalTerminalPhase families a x θ 0 ω) ∂P) ∂η a x)
    {D : ℕ → ℕ → ℝ × ℝ → ℝ}
    (hF : HasForresterEvenScaling D) (hAN : HasAssiotisNajnudelEvenPairConvergence D)
    (hLead : HasForresterEvenLeadingTerm Selberg.evenProfile) : theorem11Statement :=
  theorem11_of_raw_phase_and_selberg_inputs hprob hIto hseries hentrance
    (fun a ha => hasAllPowerBounds_of_canonical_flow families (hreg a ha) (hη a · ha)
      (fun x hx => hRestart a x ha hx))
    hF hAN hLead

end Canonical

end SineBetaBKT
