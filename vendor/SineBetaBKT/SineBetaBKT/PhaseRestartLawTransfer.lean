module

public import SineBetaBKT.PhaseRestartProductEquation

/-! Exact law transfer of the finite-window restart to another Brownian
basis. The map to initial angle and future canonical path has the actual
product law. Independence of future increments from the entire target past
is an explicit Brownian-basis input. No moment of the initial angle is used. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators BoundedContinuousFunction
open SineBetaBKT.CappedBrownianShift
open LaguerreGeneral.Internal MatrixBougerol.InitiallyKnownItoReversal
open MatrixBougerol.CanonicalItoLeftSum

namespace SineBetaBKT.PhaseRestartLawTransfer
variable {Ω Ω' E : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
variable {P : Measure Ω} {Q : Measure Ω'}

/-- A measure-preserving sample map preserves convergence in probability. -/
theorem tendstoInMeasure_comp_measurePreserving
    [PseudoEMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (F : ℕ → Ω → E) (g : Ω → E) (hF : ∀ n, Measurable (F n)) (hg : Measurable g)
    {φ : Ω' → Ω} (hφ : MeasurePreserving φ Q P) (hlim : TendstoInMeasure P F atTop g) :
    TendstoInMeasure Q (fun n w => F n (φ w)) atTop (fun w => g (φ w)) := by
  intro ε hε
  have he (n : ℕ) : Q {w | ε ≤ edist (F n (φ w)) (g (φ w))} =
      P {z | ε ≤ edist (F n z) (g z)} := by
    have hs : MeasurableSet {z | ε ≤ edist (F n z) (g z)} :=
      measurableSet_le measurable_const ((hF n).edist hg)
    exact hφ.measure_preimage hs.nullMeasurableSet
  simpa only [he] using hlim ε hε

/-- Actual Brownian laws and path continuity pull back along the sample map. -/
theorem brownian_comp_measurePreserving (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    {φ : Ω' → Ω} (hφ : MeasurePreserving φ Q P) :
    IsBrownianReal (fun t w => B t (φ w)) Q where
  hasLaw I := (hB.hasLaw I).comp hφ.hasLaw
  cont := hφ.quasiMeasurePreserving.ae hB.cont

def PrefixMeasurable (ℱ : Filtration ℝ≥0 mΩ) (𝒢 : Filtration ℝ≥0 mΩ') (φ : Ω' → Ω) : Prop :=
  ∀ t, @Measurable Ω' Ω (𝒢 t) (ℱ t) φ

theorem stronglyAdapted_comp_prefixMeasurable
    (ℱ : Filtration ℝ≥0 mΩ) (𝒢 : Filtration ℝ≥0 mΩ')
    {φ : Ω' → Ω} (hprefix : PrefixMeasurable ℱ 𝒢 φ)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted ℱ X) :
    StronglyAdapted 𝒢 (fun t w => X t (φ w)) :=
  fun t => (hX t).comp_measurable (hprefix t)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
variable (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t → Indep
  (MeasurableSpace.comap (fun w => B t w - B s w) (borel ℝ)) (ℱ s) P)
variable (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
variable (hKc : ∀ᵐ w ∂P, Continuous (fun t => K t w))
variable {φ : Ω' → Ω} (hφ : MeasurePreserving φ Q P)
variable (𝒢 : Filtration ℝ≥0 mΩ') (hprefix : PrefixMeasurable ℱ 𝒢 φ)
variable (hind' : ∀ s t, s ≤ t → Indep
  (MeasurableSpace.comap (fun w => B t (φ w) - B s (φ w)) (borel ℝ)) (𝒢 s) Q)

/-- Genuine target-basis canonical integral of the pulled-back integrand. -/
def pullbackIto : ℝ≥0 → Ω' → ℝ :=
  continuousLocalIto (brownian_comp_measurePreserving _ hB hφ) 𝒢
    (stronglyAdapted_comp_prefixMeasurable ℱ 𝒢 hprefix B hBa) hind'
    (fun t w => K t (φ w))
    (stronglyAdapted_comp_prefixMeasurable ℱ 𝒢 hprefix K hKa)
    (hφ.quasiMeasurePreserving.ae hKc)

/-- Predictable left sums identify the actual canonical integral after pullback. -/
theorem pullbackIto_ae_eq (T : ℝ≥0) :
    pullbackIto hB ℱ hBa K hKa hKc hφ 𝒢 hprefix hind' T =ᵐ[Q]
      (fun w => continuousLocalIto hB ℱ hBa hind K hKa hKc T (φ w)) := by
  have hsrc := tendstoInMeasure_comp_measurePreserving
    (randomLeftSum B K T) (continuousLocalIto hB ℱ hBa hind K hKa hKc T)
    (randomLeftSum_measurable ℱ hBa K hKa T)
    (((continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).1 T).mono (ℱ.le T)).measurable hφ
    (continuousLocalIto_leftSum_tendstoInMeasure hB ℱ hBa hind K hKa hKc T)
  have htarget := continuousLocalIto_leftSum_tendstoInMeasure
    (brownian_comp_measurePreserving _ hB hφ) 𝒢
    (stronglyAdapted_comp_prefixMeasurable ℱ 𝒢 hprefix B hBa) hind'
    (fun t w => K t (φ w))
    (stronglyAdapted_comp_prefixMeasurable ℱ 𝒢 hprefix K hKa)
    (hφ.quasiMeasurePreserving.ae hKc) T
  exact tendstoInMeasure_ae_unique htarget hsrc

/-- The pullback identity holds on a single event at every time. -/
theorem pullbackIto_ae_eq_all_times :
    ∀ᵐ w ∂Q, ∀ T, pullbackIto hB ℱ hBa K hKa hKc hφ 𝒢 hprefix hind' T w =
      continuousLocalIto hB ℱ hBa hind K hKa hKc T (φ w) := by
  let d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq _
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hseq : ∀ᵐ w ∂Q, ∀ n,
      pullbackIto hB ℱ hBa K hKa hKc hφ 𝒢 hprefix hind' (d n) w =
        continuousLocalIto hB ℱ hBa hind K hKa hKc (d n) (φ w) :=
    ae_all_iff.2 fun n => pullbackIto_ae_eq hB ℱ hBa hind K hKa hKc hφ 𝒢 hprefix hind' (d n)
  have htc := (continuousLocalIto_spec (brownian_comp_measurePreserving _ hB hφ) 𝒢
    (stronglyAdapted_comp_prefixMeasurable ℱ 𝒢 hprefix B hBa) hind'
    (fun t w => K t (φ w))
    (stronglyAdapted_comp_prefixMeasurable ℱ 𝒢 hprefix K hKa)
    (hφ.quasiMeasurePreserving.ae hKc)).2.1
  filter_upwards [hseq, htc,
    hφ.quasiMeasurePreserving.ae (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1] with w hw hc hs
  have heq := Continuous.ext_on hd hc hs (by rintro _ ⟨n, rfl⟩; exact hw n)
  exact congrFun heq

end SineBetaBKT.PhaseRestartLawTransfer

namespace SineBetaBKT.CanonicalPhaseFamily
open PhaseRestartProductEquation PhaseRestartLawTransfer
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)
variable (η : Measure ℝ) [IsProbabilityMeasure η]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
variable (φ : Ω → ℝ × ContinuousPairPath) (hφ : MeasurePreserving φ Q (η.prod P))
variable (𝒢 : Filtration ℝ≥0 mΩ)
variable (hprefix : PrefixMeasurable (productPrefixFiltration (A := ℝ) continuousPathFiltration) 𝒢 φ)
variable (hind : ∀ (j : Fin 2) s t, s ≤ t → Indep
  (MeasurableSpace.comap (fun w => continuousDrivers j t (φ w).2 - continuousDrivers j s (φ w).2) (borel ℝ)) (𝒢 s) Q)

def futureRestartPhase (ell : ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  restartAdaptedPhase families ell t (φ w)

/-- Genuine target-basis stochastic integrals after restart law transfer. -/
def futureRestartIto (ell : ℝ) (j : Fin 2) : ℝ≥0 → Ω → ℝ :=
  pullbackIto (secondDriver_isBrownian (η := η) _ (continuousDrivers_isBrownian P hB hC j))
    (productPrefixFiltration (A := ℝ) continuousPathFiltration)
    (secondDriver_stronglyAdapted _ _ (continuousDrivers_stronglyAdapted j))
    (restartProductNoise families ell j) (restartProductNoise_stronglyAdapted families ell j)
    (restartProductNoise_continuous families η ell j) hφ 𝒢 hprefix (hind j)

theorem futureRestartIto_ae_eq_all_times (ell : ℝ) (j : Fin 2) :
    ∀ᵐ w ∂Q, ∀ T, futureRestartIto families η φ hφ 𝒢 hprefix hind ell j T w =
      restartProductIto families η ell j T (φ w) :=
  pullbackIto_ae_eq_all_times
    (secondDriver_isBrownian (η := η) _ (continuousDrivers_isBrownian P hB hC j))
    (productPrefixFiltration (A := ℝ) continuousPathFiltration)
    (secondDriver_stronglyAdapted _ _ (continuousDrivers_stronglyAdapted j))
    (secondDriver_increment_indep (η := η) _ _ (continuousDrivers_stronglyAdapted j)
      (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC j))
    _ (restartProductNoise_stronglyAdapted families ell j)
    (restartProductNoise_continuous families η ell j) hφ 𝒢 hprefix (hind j)

include hprefix in
theorem futureRestartPhase_stronglyAdapted (ell : ℝ) :
    StronglyAdapted 𝒢 (futureRestartPhase families φ ell) :=
  stronglyAdapted_comp_prefixMeasurable _ 𝒢 hprefix _
    (fun t => (prefixMeasurable_restartAdaptedPhase families ell t).stronglyMeasurable)

/-- Actual restart on the supplied future basis, on one event for every time
of the finite source interval. Only product law and genuine filtered Brownian
data are used, without initial-angle moment assumptions. -/
theorem futureRestartPhase_source_equation_all_times (ell : ℝ) :
    ∀ᵐ w ∂Q, ∀ T : ℝ≥0, T ≤ 1 →
      futureRestartPhase families φ ell T w - (φ w).1 -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          (a*x/2 * Real.exp (a*(r-1)/2) - a * Real.sin (futureRestartPhase families φ ell r.toNNReal w) +
            ell * (Real.cos (futureRestartPhase families φ ell r.toNNReal w) - 1))) =
        ∑ j : Fin 2, futureRestartIto families η φ hφ 𝒢 hprefix hind ell j T w := by
  filter_upwards [hφ.quasiMeasurePreserving.ae
    (restartAdaptedPhase_product_equation_all_times families η ell),
    ae_all_iff.2 (futureRestartIto_ae_eq_all_times families η φ hφ 𝒢 hprefix hind ell)] with w hw hi
  intro T hT
  unfold futureRestartPhase
  rw [hw T hT]
  apply Finset.sum_congr rfl
  intro j _
  exact (hi j T).symm

include hφ in
omit [IsProbabilityMeasure η] [IsProbabilityMeasure Q] in
theorem futureRestartPhase_initial (ell : ℝ) :
    futureRestartPhase families φ ell 0 =ᵐ[Q] (fun w => (φ w).1) :=
  hφ.quasiMeasurePreserving.ae (restartAdaptedPhase_product_initial families η ell)

theorem measurable_restartAdaptedPhase (ell : ℝ) (t : ℝ≥0) :
    Measurable (restartAdaptedPhase families ell t) :=
  (prefixMeasurable_restartAdaptedPhase families ell t).mono
    ((productPrefixFiltration (A := ℝ) continuousPathFiltration).le t) le_rfl

theorem restartAdaptedPhase_terminal_fourier (ell : ℝ) (n : ℤ) (θ : ℝ) :
    (∫ w, phaseFourierCharacter n (restartAdaptedPhase families ell 1 (θ,w)) ∂P) =
      terminalFourierKernel families ell n θ := by
  apply integral_congr_ae
  filter_upwards [restartAdaptedPhase_ae_eq_phasePath families ell θ] with w hw
  exact congrArg (phaseFourierCharacter n) (hw ⟨1, by simp⟩)

omit [IsProbabilityMeasure Q]

include hφ in
/-- The conditional restart Fourier identity, tested against any bounded
measurable function of the initial angle. -/
theorem futureRestartPhase_fourier_test (ell : ℝ) (n : ℤ) (h : ℝ → ℂ)
    (hh : Measurable h) (C : ℝ) (hcap : ∀ θ, ‖h θ‖ ≤ C) :
    (∫ w, h (φ w).1 * phaseFourierCharacter n (futureRestartPhase families φ ell 1 w) ∂Q) =
      ∫ θ, h θ * terminalFourierKernel families ell n θ ∂η := by
  let F : ℝ × ContinuousPairPath → ℂ := fun z =>
    h z.1 * phaseFourierCharacter n (restartAdaptedPhase families ell 1 z)
  have hm : Measurable F := (hh.comp measurable_fst).mul
    ((phaseFourierCharacter n).continuous.measurable.comp (measurable_restartAdaptedPhase families ell 1))
  have hn (y : ℝ) : ‖phaseFourierCharacter n y‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hi : Integrable F (η.prod P) := Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun z => by dsimp [F]; rw [norm_mul, hn, mul_one]; exact hcap z.1)
  calc
    _ = ∫ z, F z ∂η.prod P := by
      convert hφ.hasLaw.integral_comp hm.aestronglyMeasurable using 1
      rfl
    _ = ∫ θ, ∫ w, F (θ,w) ∂P ∂η :=
      (integral_integral (f := fun θ w => F (θ,w)) hi).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro θ
      change (∫ w, h θ * phaseFourierCharacter n (restartAdaptedPhase families ell 1 (θ,w)) ∂P) = _
      rw [integral_const_mul, restartAdaptedPhase_terminal_fourier families ell n θ]

include hφ in
/-- Tested conditional expectation, written entirely on the supplied basis. -/
theorem futureRestartPhase_fourier_conditional_test (ell : ℝ) (n : ℤ) (h : ℝ → ℂ)
    (hh : Measurable h) (C : ℝ) (hcap : ∀ θ, ‖h θ‖ ≤ C) :
    (∫ w, h (φ w).1 * phaseFourierCharacter n (futureRestartPhase families φ ell 1 w) ∂Q) =
      ∫ w, h (φ w).1 * terminalFourierKernel families ell n (φ w).1 ∂Q := by
  have hθ : HasLaw (fun w => (φ w).1) η Q := measurePreserving_fst.hasLaw.comp hφ.hasLaw
  have hm : AEStronglyMeasurable (fun θ => h θ * terminalFourierKernel families ell n θ) η :=
    (hh.mul (measurable_terminalFourierKernel families ell n)).aestronglyMeasurable
  exact (futureRestartPhase_fourier_test families η φ hφ ell n h hh C hcap).trans
    (hθ.integral_comp hm).symm

end SineBetaBKT.CanonicalPhaseFamily
