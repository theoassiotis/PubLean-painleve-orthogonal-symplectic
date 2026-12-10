module

public import SineBetaBKT.PhaseFinite
public import SineBetaBKT.PhaseSmallBall
public import SineBetaBKT.ExponentialIto
public import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! The drift, canonical Itô driver, and integrated variance for the actual
finite phase supply the pathwise inputs for the occupation estimate. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaPhaseFinite

open Filter Set MeasureTheory ProbabilityTheory SineBetaBKT LaguerreGeneral.Internal
open scoped NNReal ProbabilityTheory Topology BigOperators

noncomputable section

/-- The finite phase on the time coordinates of the paper. -/
def sourcePhasePath {Ω : Type*} (X : ℝ≥0 → Ω → State) (ω : Ω) (u : ℝ) : ℝ :=
  X (u + 1).toNNReal ω 0

/-- The sum of squares of the actual source phase noise coefficients. -/
def phaseVariance {Ω : Type*} (X : ℝ≥0 → Ω → State) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j : Fin 2, diffusion (X t ω) 0 j * diffusion (X t ω) 0 j

theorem phaseVariance_eq {Ω : Type*} (X : ℝ≥0 → Ω → State) (t : ℝ≥0) (ω : Ω) :
    phaseVariance X t ω = 2 * (1 - Real.cos (X t ω 0)) := by
  rw [phaseVariance, Fin.sum_univ_two]
  have h := Real.sin_sq_add_cos_sq (X t ω 0)
  simp only [diffusion, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  nlinarith only [h]

private theorem continuous_phaseVariance {Ω : Type*} {X : ℝ≥0 → Ω → State} {ω : Ω}
    (hc : Continuous (fun t => X t ω)) : Continuous (fun t => phaseVariance X t ω) := by
  simp_rw [phaseVariance_eq]
  have h := (continuous_apply (0 : Fin 2)).comp hc
  exact (continuous_const.sub (Real.continuous_cos.comp h)).const_mul 2

private theorem integral_phaseForcing {a x θ u : ℝ} (hu : -1 ≤ u) :
    (∫ v in (-1 : ℝ)..u, a * x / 2 * Real.exp (a * v / 2)) =
      deterministicPhase a x θ u - θ := by
  have hI : IntervalIntegrable (fun v : ℝ => a * x / 2 * Real.exp (a * v / 2)) volume (-1) u :=
    (show Continuous (fun v : ℝ => a * x / 2 * Real.exp (a * v / 2)) by fun_prop).intervalIntegrable ..
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    (continuous_deterministicPhase a x θ).continuousOn
    (fun v _ => hasDerivAt_deterministicPhase a x θ v) hI]
  simp [deterministicPhase]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

variable (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
variable (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
variable (hind : ∀ j s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)

/-- Actual stochastic part of the two-driver phase equation, in canonical elapsed time. -/
def phaseNoise (X : ℝ≥0 → Ω → State)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω => ∑ j, phaseIto B hB ℱ hBa hind X hXa hXc 0 j t ω

/-- Continuous adapted version of the integrated variance of the phase noise. -/
def phaseCompensator (X : ℝ≥0 → Ω → State) : ℝ≥0 → Ω → ℝ :=
  adaptedTimePrimitive (phaseVariance X)

/-- The finite canonical phase gives the input for (207) after shifting the time
origin from elapsed time to the paper's source time. -/
theorem sourcePhasePath_integralEquation {a x ell θ : ℝ} (X : ℝ≥0 → Ω → State)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (heq : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 →
      X T ω 0 - θ -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          (a * x / 2 * Real.exp (a * (r - 1) / 2) -
            a * Real.sin (X r.toNNReal ω 0) +
            ell * (Real.cos (X r.toNNReal ω 0) - 1))) =
        phaseIto B hB ℱ hBa hind X hXa hXc 0 0 T ω +
        phaseIto B hB ℱ hBa hind X hXa hXc 0 1 T ω) :
    ∀ᵐ ω ∂P, ∀ u ∈ Icc (-1 : ℝ) 0,
      sourcePhasePath X ω u = deterministicPhase a x θ u -
        a * (∫ v in (-1 : ℝ)..u, Real.sin (sourcePhasePath X ω v)) +
        ell * (∫ v in (-1 : ℝ)..u, Real.cos (sourcePhasePath X ω v) - 1) +
        phaseNoise B hB ℱ hBa hind X hXa hXc (u + 1).toNNReal ω := by
  filter_upwards [heq, hXc] with ω he hc
  intro u hu
  have hu0 : 0 ≤ u + 1 := by linarith [hu.1]
  have hu1 : (u + 1).toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by
    simp only [NNReal.coe_one]; linarith [hu.2])
  have h := he (u + 1).toNNReal hu1
  rw [Real.coe_toNNReal _ hu0, ← intervalIntegral.integral_of_le hu0] at h
  have hn : phaseNoise B hB ℱ hBa hind X hXa hXc (u + 1).toNNReal ω =
      phaseIto B hB ℱ hBa hind X hXa hXc 0 0 (u + 1).toNNReal ω +
        phaseIto B hB ℱ hBa hind X hXa hXc 0 1 (u + 1).toNNReal ω := by
    rw [phaseNoise, Fin.sum_univ_two]
  rw [← hn] at h
  let f := fun r : ℝ => a * x / 2 * Real.exp (a * (r - 1) / 2) -
    a * Real.sin (X r.toNNReal ω 0) + ell * (Real.cos (X r.toNNReal ω 0) - 1)
  have hchange := intervalIntegral.integral_comp_add_right (f := f) (a := (-1 : ℝ)) (b := u) 1
  rw [neg_add_cancel] at hchange
  change X (u + 1).toNNReal ω 0 - θ - (∫ r in (0 : ℝ)..u + 1, f r) =
    phaseNoise B hB ℱ hBa hind X hXa hXc (u + 1).toNNReal ω at h
  rw [← hchange] at h
  have hfc : (fun v : ℝ => f (v + 1)) = fun v =>
      a * x / 2 * Real.exp (a * v / 2) - a * Real.sin (sourcePhasePath X ω v) +
        ell * (Real.cos (sourcePhasePath X ω v) - 1) := by
    funext v
    simp [f, sourcePhasePath]
  rw [hfc] at h
  have hcont : Continuous (sourcePhasePath X ω) := by
    have hp : Continuous (fun v : ℝ => (v + 1).toNNReal) :=
      continuous_real_toNNReal.comp (continuous_id.add continuous_const)
    exact (continuous_apply 0).comp (hc.comp hp)
  have hf : Continuous (fun v : ℝ => a * x / 2 * Real.exp (a * v / 2)) := by fun_prop
  have hs : Continuous (fun v : ℝ => a * Real.sin (sourcePhasePath X ω v)) :=
    (Real.continuous_sin.comp hcont).const_mul _
  have hco : Continuous (fun v : ℝ => ell * (Real.cos (sourcePhasePath X ω v) - 1)) :=
    ((Real.continuous_cos.comp hcont).sub continuous_const).const_mul _
  rw [intervalIntegral.integral_add
    (f := fun v => a * x / 2 * Real.exp (a * v / 2) - a * Real.sin (sourcePhasePath X ω v))
    (g := fun v => ell * (Real.cos (sourcePhasePath X ω v) - 1))
    ((hf.sub hs).intervalIntegrable ..) (hco.intervalIntegrable ..),
    intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hs.intervalIntegrable ..),
    integral_phaseForcing (θ := θ) hu.1] at h
  simp only [intervalIntegral.integral_const_mul] at h
  change X (u + 1).toNNReal ω 0 = _
  linarith only [h]

omit [IsProbabilityMeasure P] in
/-- The actual source variance integrates to twice the occupation at elapsed
time one, and the corresponding compensator path is nondecreasing. -/
theorem phaseCompensator_occupation (X : ℝ≥0 → Ω → State)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P,
      phaseCompensator X 1 ω = 2 * pathOccupation (sourcePhasePath X ω) ∧
      Monotone (fun t => phaseCompensator X t ω) := by
  filter_upwards [hXc] with ω hc
  have heq := adaptedTimePrimitive_eq_integral (phaseVariance X) ω (continuous_phaseVariance hc)
  constructor
  · have h := heq (1 : ℝ≥0)
    simp only [NNReal.coe_one] at h
    change adaptedTimePrimitive (phaseVariance X) 1 ω = _
    rw [h, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hchange := intervalIntegral.integral_comp_add_right
      (f := fun r => phaseVariance X r.toNNReal ω) (a := (-1 : ℝ)) (b := (0 : ℝ)) 1
    rw [neg_add_cancel, zero_add] at hchange
    rw [← hchange]
    simp_rw [phaseVariance_eq, pathOccupation, sourcePhasePath, intervalIntegral.integral_const_mul]
  · intro s t hst
    change adaptedTimePrimitive (phaseVariance X) s ω ≤ adaptedTimePrimitive (phaseVariance X) t ω
    rw [heq, heq]
    apply setIntegral_mono_set
    · exact ((continuous_phaseVariance hc).comp continuous_real_toNNReal).integrableOn_Ioc
    · exact ae_of_all _ (fun r => by
        change 0 ≤ phaseVariance X r.toNNReal ω
        rw [phaseVariance_eq]
        nlinarith [Real.cos_le_one (X r.toNNReal ω 0)])
    · exact Eventually.of_forall (Ioc_subset_Ioc_right (by exact_mod_cast hst))

/-- The canonical stochastic term of the finite source phase is continuous
almost surely. -/
theorem phaseNoise_continuous (X : ℝ≥0 → Ω → State)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => phaseNoise B hB ℱ hBa hind X hXa hXc t ω) := by
  have hc j : ∀ᵐ ω ∂P, Continuous (fun t => phaseIto B hB ℱ hBa hind X hXa hXc 0 j t ω) :=
    (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (fun t ω => diffusion (X t ω) 0 j)
      (fun t => (lipschitz_diffusion 0 j).continuous.comp_stronglyMeasurable (hXa t))
      (hXc.mono fun _ h => (lipschitz_diffusion 0 j).continuous.comp h)).2.1
  filter_upwards [ae_all_iff.mpr hc] with ω hω
  exact continuous_finsetSum _ (fun j _ => hω j)

/-- The integrated occupation has a nonnegative measurable representative
obtained from the adapted variance compensator. -/
def phaseOccupationVariable (X : ℝ≥0 → Ω → State) (ω : Ω) : ℝ :=
  max 0 (phaseCompensator X 1 ω / 2)

private theorem stronglyAdapted_phaseVariance {X : ℝ≥0 → Ω → State}
    (hXa : StronglyAdapted ℱ X) : StronglyAdapted ℱ (phaseVariance X) := by
  intro t
  rw [show phaseVariance X t = fun ω => 2 * (1 - Real.cos (X t ω 0)) from
    funext (phaseVariance_eq X t)]
  have h := (continuous_apply (0 : Fin 2)).comp_stronglyMeasurable (hXa t)
  exact (stronglyMeasurable_const.sub (Real.continuous_cos.comp_stronglyMeasurable h)).const_mul 2

omit [IsProbabilityMeasure P] in
theorem measurable_phaseOccupationVariable {X : ℝ≥0 → Ω → State}
    (hXa : StronglyAdapted ℱ X) : Measurable (phaseOccupationVariable X) := by
  have h := adaptedTimePrimitive_stronglyAdapted ℱ (phaseVariance X)
    (stronglyAdapted_phaseVariance ℱ hXa)
  exact measurable_const.max (((h 1).mono (ℱ.le 1)).measurable.div_const _)

section JointDrivers

variable (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
  IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
variable (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap
    (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)

include hcross hjoint in
/-- The exact exponential-process input for the phase is supplied by the two
actual canonical stochastic integrals and the integrated sum of their squares. -/
theorem phaseNoise_hasDyadicExponentialInput (X : ℝ≥0 → Ω → State)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    HasDyadicExponentialInput P
      (fun t : ℝ => phaseNoise B hB ℱ hBa hind X hXa hXc t.toNNReal)
      (fun t : ℝ => phaseCompensator X t.toNNReal) := by
  let K : Fin 2 → ℝ≥0 → Ω → ℝ := fun j t ω => diffusion (X t ω) 0 j
  have hKa j : StronglyAdapted ℱ (K j) :=
    fun t => (lipschitz_diffusion 0 j).continuous.comp_stronglyMeasurable (hXa t)
  have hKc j : ∀ᵐ ω ∂P, Continuous (fun t => K j t ω) :=
    hXc.mono fun _ h => (lipschitz_diffusion 0 j).continuous.comp h
  have hKb j : ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ ((2 : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => norm_diffusion_le (X t ω) 0 j
  let M := phaseNoise B hB ℱ hBa hind X hXa hXc
  let Q := phaseCompensator X
  have hJa j := (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)).1
  have hMa : StronglyAdapted ℱ M :=
    fun t => Finset.stronglyMeasurable_fun_sum _ (fun j _ => hJa j t)
  have hQa : StronglyAdapted ℱ Q :=
    adaptedTimePrimitive_stronglyAdapted ℱ (phaseVariance X) (stronglyAdapted_phaseVariance ℱ hXa)
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) :=
    phaseNoise_continuous B hB ℱ hBa hind X hXa hXc
  obtain ⟨hQI, hQc⟩ := adaptedTimePrimitive_spec P (phaseVariance X)
    (hXc.mono fun _ h => continuous_phaseVariance h)
  have hJ0 j := continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hM0 : M 0 =ᵐ[P] fun _ => 0 := by
    filter_upwards [ae_all_iff.mpr hJ0] with ω hω
    change (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) 0 ω) = 0
    simp [hω]
  have hQ0 : Q 0 = 0 := adaptedTimePrimitive_zero _
  have hQNonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω := by
    filter_upwards [phaseCompensator_occupation X hXc] with ω hω
    have hz : phaseCompensator X 0 ω = 0 := congrFun hQ0 ω
    intro t
    simpa only [Q, hz] using hω.2 (show (0 : ℝ≥0) ≤ t by exact bot_le)
  refine ExponentialIto.hasDyadicExponentialInput_of_two_canonical_ito B hB ℱ hBa hind
    hcross hjoint (fun t : ℝ => M t.toNNReal) (fun t : ℝ => Q t.toNNReal)
    (by simpa only [Real.toNNReal_coe] using hMa)
    (by simpa only [Real.toNNReal_coe] using hQa)
    (by simpa only [Real.toNNReal_coe] using hMc)
    (by simpa only [Real.toNNReal_coe, Q, phaseCompensator] using hQc)
    ?_ ?_ (by simpa only [Real.toNNReal_coe] using hQNonneg) K hKa hKc 2 hKb ?_ ?_
  · simpa only [Real.toNNReal_zero] using hM0
  · rw [Real.toNNReal_zero, hQ0]
    rfl
  · intro T
    filter_upwards [hM0] with ω hω
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, hω, sub_zero]
    rfl
  · intro T
    filter_upwards [hQI] with ω hω
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, hQ0, Pi.zero_apply, sub_zero]
    simpa only [phaseVariance, K, pow_two, Q, phaseCompensator] using hω T

include hcross hjoint in
/-- The source small-ball estimate (11) for actual finite phase solutions.
The constants are uniform over the source parameters x≥1, all initial phases,
and drift tilts with absolute value at most one. -/
theorem exists_canonical_phaseOccupation_smallBall
    {ι : Type*} {a : ℝ} (ha : 0 < a) (x θ ell : ι → ℝ)
    (hx : ∀ i, 1 ≤ x i) (hell : ∀ i, |ell i| ≤ 1)
    (X : ι → ℝ≥0 → Ω → State)
    (hXa : ∀ i, StronglyAdapted ℱ (X i))
    (hXc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => X i t ω))
    (heq : ∀ i, ∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 →
      X i T ω 0 - θ i -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          (a * x i / 2 * Real.exp (a * (r - 1) / 2) -
            a * Real.sin (X i r.toNNReal ω 0) +
            ell i * (Real.cos (X i r.toNNReal ω 0) - 1))) =
        phaseIto B hB ℱ hBa hind (X i) (hXa i) (hXc i) 0 0 T ω +
        phaseIto B hB ℱ hBa hind (X i) (hXa i) (hXc i) 0 1 T ω) :
    ∃ d ε0 : ℝ, 0 < d ∧ 0 < ε0 ∧
      HasUniformOccupationSmallBall P (fun i => phaseOccupationVariable (X i)) (d ^ 2 / 16) ε0 := by
  let M := fun i (t : ℝ) => phaseNoise B hB ℱ hBa hind (X i) (hXa i) (hXc i) t.toNNReal
  let Q := fun i (t : ℝ) => phaseCompensator (X i) t.toNNReal
  let α := fun i => sourcePhasePath (X i)
  have hα i : ∀ᵐ ω ∂P, ContinuousOn (α i ω) (Icc (-1 : ℝ) 0) := by
    filter_upwards [hXc i] with ω hω
    apply Continuous.continuousOn
    apply (continuous_apply (0 : Fin 2)).comp
    exact hω.comp (continuous_real_toNNReal.comp (continuous_id.add continuous_const))
  have hhe i := sourcePhasePath_integralEquation B hB ℱ hBa hind (X i) (hXa i) (hXc i) (heq i)
  have hQ1 i : ∀ᵐ ω ∂P, Q i 1 ω = 2 * pathOccupation (α i ω) := by
    simpa only [Q, α, Real.toNNReal_one] using (phaseCompensator_occupation (X i) (hXc i)).mono
      (fun _ h => h.1)
  have hM i : ∀ᵐ ω ∂P, ContinuousOn (fun t => M i t ω) (Icc 0 1) :=
    (phaseNoise_continuous B hB ℱ hBa hind (X i) (hXa i) (hXc i)).mono fun _ h =>
      (h.comp continuous_real_toNNReal).continuousOn
  have hQ i : ∀ᵐ ω ∂P, MonotoneOn (fun t => Q i t ω) (Icc 0 1) :=
    (phaseCompensator_occupation (X i) (hXc i)).mono fun _ h =>
      (h.2.comp (fun _ _ ht => Real.toNNReal_mono ht)).monotoneOn _
  obtain ⟨d, ε0, hd, hε0, h⟩ := exists_phaseSmallBall_of_integralEquation ha x θ ell hx hell
    hα (I := fun i ω => pathOccupation (α i ω)) (M := M) (Q := Q) (fun _ _ => rfl)
    hhe hQ1 hM hQ
    (fun i => phaseNoise_hasDyadicExponentialInput B hB ℱ hBa hind hcross hjoint
      (X i) (hXa i) (hXc i))
  refine ⟨d, ε0, hd, hε0, ?_⟩
  intro i ε hε hεle
  have hsame : {ω | phaseOccupationVariable (X i) ω ≤ ε} =ᵐ[P]
      {ω | pathOccupation (α i ω) ≤ ε} := by
    filter_upwards [hQ1 i] with ω hω
    simp only [Q, Real.toNNReal_one] at hω
    change (max 0 (phaseCompensator (X i) 1 ω / 2) ≤ ε) = (pathOccupation (α i ω) ≤ ε)
    rw [hω, mul_comm (2 : ℝ), mul_div_cancel_right₀ _ (by norm_num),
      max_eq_right (pathOccupation_nonneg _)]
  rw [measureReal_congr hsame]
  exact h i ε hε hεle

end JointDrivers

end

end SineBetaPhaseFinite
