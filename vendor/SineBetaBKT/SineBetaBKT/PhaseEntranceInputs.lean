module

public import SineBetaBKT.PhaseRestartScalarUniqueness
public import SineBetaBKT.PhaseFiniteWindowExpectation
public import SineBetaBKT.QuValkoAdapters

/-! A source-facing premise for a supplied two-sided Qu–Valkó phase.
The premise contains actual filtered source equations, entrance, and one-time
scale laws. Correlation series and derived Fourier laws are not fields. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal SineBetaBKT.CappedBrownianShift
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.PhaseRestartLawTransfer
open SineBetaBKT.PhaseRestartProductEquation SineBetaBKT.PhaseRestartScalarUniqueness
open SineBetaBKT.Fourier

namespace SineBetaBKT.PhaseEntranceInputs

/-- Independence and the supported future-path law produce the actual product
law, rather than an extra restart-law premise. -/
theorem productLaw_of_indep {Ω A C : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace C] {μ : Measure Ω} [IsFiniteMeasure μ] {P : Measure C}
    (Θ : Ω → A) (W : Ω → C) (hΘ : Measurable Θ) (hW : Measurable W)
    (hInd : IndepFun Θ W μ) (hLaw : μ.map W = P) :
    MeasurePreserving (fun w => (Θ w, W w)) μ ((μ.map Θ).prod P) := by
  refine ⟨hΘ.prodMk hW, ?_⟩
  simpa only [hLaw] using hInd.map_prod_eq_prod_map_map hΘ.aemeasurable hW.aemeasurable

theorem indepFun_comp_measurePreserving {Ω Ω' A C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A] [MeasurableSpace C]
    {P : Measure Ω} {Q : Measure Ω'} {φ : Ω' → Ω} (hφ : MeasurePreserving φ Q P)
    (f : Ω → A) (g : Ω → C) (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun f g P) : IndepFun (fun w => f (φ w)) (fun w => g (φ w)) Q := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.2
  intro s t hs ht
  have hfs := hf hs
  have hgt := hg ht
  change Q (φ ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t)) = Q (φ ⁻¹' (f ⁻¹' s))*Q (φ ⁻¹' (g ⁻¹' t))
  rw [hφ.measure_preimage (hfs.inter hgt).nullMeasurableSet,
    hφ.measure_preimage hfs.nullMeasurableSet, hφ.measure_preimage hgt.nullMeasurableSet]
  exact hi.measure_inter_preimage_eq_mul s t hs ht

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A genuine recentered future complex Brownian basis. Joint increment/past
independence refers to the full supplied filtration. The future law is the
specified supported canonical path law. -/
structure CanonicalFutureBasis where
  path : Ω → ContinuousPairPath
  measurable_path : Measurable path
  path_law : μ.map path = P
  filtration : Filtration ℝ≥0 mΩ
  prefixMeasurable : ∀ t, @Measurable Ω ContinuousPairPath (filtration t) (continuousPathFiltration t) path
  increment : ∀ (j : Fin 2) s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun w => continuousDrivers j t (path w)-continuousDrivers j s (path w)) (borel ℝ)) (filtration s) μ
  joint_increment : ∀ (i j : Fin 2), i ≠ j → ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun w => (continuousDrivers i t (path w)-continuousDrivers i s (path w),
      continuousDrivers j t (path w)-continuousDrivers j s (path w))) inferInstance) (filtration s) μ

namespace CanonicalFutureBasis
variable (F : CanonicalFutureBasis (P := P) (μ := μ))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem measurePreserving : MeasurePreserving F.path μ P := ⟨F.measurable_path, F.path_law⟩
def drivers (j : Fin 2) (t : ℝ≥0) (w : Ω) : ℝ := continuousDrivers j t (F.path w)

include hB hC in
omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem isBrownian (j : Fin 2) : IsBrownianReal (F.drivers j) μ :=
  brownian_comp_measurePreserving _ (continuousDrivers_isBrownian P hB hC j) F.measurePreserving

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem adapted (j : Fin 2) : StronglyAdapted F.filtration (F.drivers j) :=
  fun t => (continuousDrivers_stronglyAdapted j t).comp_measurable (F.prefixMeasurable t)

include hBC in
omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem cross : ∀ (i j : Fin 2), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun w => F.drivers i t w-F.drivers i s w)
      (fun w => F.drivers j t w-F.drivers j s w) μ := by
  intro i j hij s t hst
  exact indepFun_comp_measurePreserving F.measurePreserving _ _
    (((continuousDrivers_stronglyAdapted i t).mono (continuousPathFiltration.le t)).measurable.sub
      ((continuousDrivers_stronglyAdapted i s).mono (continuousPathFiltration.le s)).measurable)
    (((continuousDrivers_stronglyAdapted j t).mono (continuousPathFiltration.le t)).measurable.sub
      ((continuousDrivers_stronglyAdapted j s).mono (continuousPathFiltration.le s)).measurable)
    (drivers_cross_increment_indep hBC i j hij s t hst)
end CanonicalFutureBasis

def sourceWindow (α : ℝ → ℝ → Ω → ℝ) (x : ℝ) (t : ℝ≥0) (w : Ω) : ℝ := α x ((t : ℝ)-1) w

omit [IsProbabilityMeasure μ] in
theorem sourceWindow_continuous (α : ℝ → ℝ → Ω → ℝ) (x : ℝ)
    (hc : ∀ᵐ w ∂μ, Continuous (fun u => α x u w)) :
    ∀ᵐ w ∂μ, Continuous (fun t => sourceWindow α x t w) :=
  hc.mono fun _ hw => hw.comp (NNReal.continuous_coe.sub continuous_const)

/-- Actual supplied source phase data. These are the SDE, entrance, and
one-time scaling assertions supplied by the external entrance construction. -/
structure ActualPhaseEntrance (a : ℝ) (ν : ℝ → Measure ℝ) where
  phase : ℝ → ℝ → Ω → ℝ
  measurable_phase : ∀ x, 0 < x → ∀ u, Measurable (phase x u)
  continuous_phase : ∀ x, 0 < x → ∀ᵐ w ∂μ, Continuous (fun u => phase x u w)
  entrance : ∀ᵐ w ∂μ, Tendsto (fun u => phase 1 u w) atBot (𝓝 0)
  scale_law : ∀ x, 0 < x → ∀ u, μ.map (phase x u) = ν (x*Real.exp (a*u/2))
  future : CanonicalFutureBasis (P := P) (μ := μ)
  adapted_window : ∀ x, 0 < x → StronglyAdapted future.filtration (sourceWindow phase x)
  initial_independent_future : ∀ x, 0 < x → IndepFun (phase x (-1)) future.path μ
  equation : ∀ x (hx : 0 < x), ∀ᵐ w ∂μ, ∀ t : ℝ≥0, t ≤ 1 →
    sourceWindow phase x t w-sourceWindow phase x 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ),
        (a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (sourceWindow phase x r.toNNReal w))) =
      ∑ j, scalarSourceIto future.drivers (future.isBrownian (hB := hB) (hC := hC))
        future.filtration future.adapted future.increment (sourceWindow phase x)
        (adapted_window x hx) (sourceWindow_continuous phase x (continuous_phase x hx)) j t w

namespace ActualPhaseEntrance
variable {a : ℝ} {ν : ℝ → Measure ℝ}
variable (S : ActualPhaseEntrance (hB := hB) (hC := hC) (P := P) (μ := μ) a ν)

include S in
omit [IsProbabilityMeasure P] in
theorem probability (x : ℝ) (hx : 0 < x) : IsProbabilityMeasure (ν x) := by
  have he : μ.map (S.phase x 0) = ν x := by simpa using S.scale_law x hx 0
  rw [← he]
  infer_instance

include S in
omit [IsProbabilityMeasure P] in
theorem entrance_moments (ha : 0 < a) (n : ℤ) :
    Tendsto (fun x => phaseMoments ν x n) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  SineBetaBKT.tendsto_phaseMoments_of_source_entrance ha
    (S.measurable_phase 1 zero_lt_one) (by simpa using S.scale_law 1 zero_lt_one) S.entrance n

def initialLaw (x : ℝ) : Measure ℝ := μ.map (S.phase x (-1))
instance initialLaw_probability (x : ℝ) : IsProbabilityMeasure (S.initialLaw x) := by
  unfold initialLaw
  infer_instance

omit [IsProbabilityMeasure P] in
/-- The restart initial law is fixed by the source scaling assertion. -/
theorem initialLaw_eq (x : ℝ) (hx : 0 < x) :
    S.initialLaw x = ν (x*Real.exp (-a/2)) := by
  simpa only [initialLaw, mul_neg_one] using S.scale_law x hx (-1)

def restartMap (x : ℝ) (w : Ω) : ℝ × ContinuousPairPath := (S.phase x (-1) w, S.future.path w)

omit [IsProbabilityMeasure P] in
theorem restartMap_measurePreserving (x : ℝ) (hx : 0 < x) :
    MeasurePreserving (S.restartMap x) μ ((S.initialLaw x).prod P) :=
  productLaw_of_indep _ _ (S.measurable_phase x hx (-1)) S.future.measurable_path
    (S.initial_independent_future x hx) S.future.path_law

omit [IsProbabilityMeasure P] in
theorem restartMap_prefix (x : ℝ) (hx : 0 < x) :
    PrefixMeasurable (productPrefixFiltration (A := ℝ) continuousPathFiltration) S.future.filtration (S.restartMap x) := by
  intro t
  have hΘ : StronglyMeasurable[S.future.filtration 0] (S.phase x (-1)) := by
    convert S.adapted_window x hx 0 using 1
    funext w
    simp [sourceWindow]
  exact ((hΘ.mono (S.future.filtration.mono bot_le)).measurable).prodMk (S.future.prefixMeasurable t)

theorem phaseFourierCharacter_eq_phaseCharacter (n : ℤ) (θ : ℝ) :
    phaseFourierCharacter n θ = phaseCharacter n θ := by
  change Complex.exp (Complex.I * (((n : ℝ)*θ : ℝ) : ℂ)) = Complex.exp (Complex.I*(n : ℂ)*(θ : ℂ))
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

include hBC in
theorem restart (base : ∀ x θ : ℝ, Family P hB hC hBC a x θ) (x : ℝ) (hx : 0 < x) (n : ℤ) :
    phaseMoments ν x n = ∫ θ, (∫ w, phaseCharacter n (terminal (base x θ) 0 w) ∂P) ∂S.initialLaw x := by
  let Y := sourceWindow S.phase x
  have hY0 : Y 0 =ᵐ[μ] (fun w => (S.restartMap x w).1) := by
    apply ae_of_all
    intro w
    simp [Y, sourceWindow, restartMap]
  have hYeq : ∀ᵐ w ∂μ, ∀ t : ℝ≥0, t ≤ 1 → Y t w-Y 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ),
        (a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w)+(0 : ℝ)*(Real.cos (Y r.toNNReal w)-1))) =
      ∑ j, scalarSourceIto (futureRestartDrivers (S.restartMap x))
        (futureRestartDrivers_isBrownian (hB := hB) (hC := hC) (S.initialLaw x) _ (S.restartMap_measurePreserving x hx))
        S.future.filtration (futureRestartDrivers_stronglyAdapted _ _ (S.restartMap_prefix x hx))
        S.future.increment Y (S.adapted_window x hx) (sourceWindow_continuous S.phase x (S.continuous_phase x hx)) j t w := by
    have hBfun : futureRestartDrivers (S.restartMap x) = S.future.drivers := by
      funext j t w
      rfl
    simpa only [Y, hBfun, zero_mul, add_zero] using S.equation x hx
  have hu := futureRestartPhase_eq_supplied_solution (base x) (S.initialLaw x) _
    (S.restartMap_measurePreserving x hx) S.future.filtration (S.restartMap_prefix x hx) S.future.increment 0 Y
    (S.adapted_window x hx) (sourceWindow_continuous S.phase x (S.continuous_phase x hx)) hY0 hYeq
  have hZ : S.phase x 0 =ᵐ[μ] futureRestartPhase (base x) (S.restartMap x) 0 1 := by
    filter_upwards [hu] with w hw
    simpa only [Y, sourceWindow, NNReal.coe_one, sub_self] using (hw 1 le_rfl).symm
  have hfourier := supplied_terminal_fourier_test_of_ae_eq (base x) (S.initialLaw x) _
    (S.restartMap_measurePreserving x hx) 0 n (S.phase x 0) hZ (fun _ => 1) measurable_const 1 (fun _ => by simp)
  simp only [one_mul] at hfourier
  have hm : μ.map (S.phase x 0) = ν x := by simpa using S.scale_law x hx 0
  rw [phaseMoments, ← hm, integral_map (S.measurable_phase x hx 0).aemeasurable
    (continuous_phaseCharacter n).aestronglyMeasurable]
  simpa only [phaseFourierCharacter_eq_phaseCharacter, terminalFourierKernel] using hfourier

include S hBC in
omit [IsProbabilityMeasure P] in
/-- The source-time Itô expectation identity is derived from the actual finite
source windows and their one-time scale law. It is not an entrance-record field. -/
theorem ito_expectation : HasPhaseItoExpectationEquation a ν := by
  intro x hx n
  let z : ℝ := x*Real.exp (a/4)
  have hz : 0 < z := mul_pos hx (Real.exp_pos _)
  let T : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hT0 : 0 < T := by change (0 : ℝ) < 1/2; norm_num
  have hT1 : T < 1 := by change (1/2 : ℝ) < 1; norm_num
  let Y := sourceWindow S.phase z
  have hD := PhaseIto.hasDerivAt_character_of_finite_source S.future.drivers
    (S.future.isBrownian (hB := hB) (hC := hC)) S.future.filtration S.future.adapted S.future.increment
    (S.future.cross (hBC := hBC)) S.future.joint_increment a z Y (S.adapted_window z hz)
    (sourceWindow_continuous S.phase z (S.continuous_phase z hz)) (S.equation z hz) T hT0 hT1 n
  have hTv : (T : ℝ) = 1/2 := rfl
  have heff : z*Real.exp (a*((T : ℝ)-1)/2) = x := by
    rw [hTv]
    dsimp only [z]
    rw [mul_assoc, ← Real.exp_add]
    rw [show a/4+a*((1/2 : ℝ)-1)/2 = 0 by ring]
    simp
  rw [heff] at hD
  have hU (t : ℝ) : Measurable (fun w => Y t.toNNReal w) :=
    S.measurable_phase z hz _
  have hmap : ∀ᶠ t in 𝓝 (T : ℝ), μ.map (fun w => Y t.toNNReal w) =
      ν (x*Real.exp (a*(t-(T : ℝ))/2)) := by
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < T from hT0)] with t ht
    have he : (fun w => Y t.toNNReal w) = S.phase z (t-1) := by
      funext w
      change S.phase z ((t.toNNReal : ℝ)-1) w = S.phase z (t-1) w
      rw [Real.coe_toNNReal _ ht.le]
    rw [he, S.scale_law z hz (t-1)]
    congr 1
    rw [hTv]
    dsimp only [z]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  apply PhaseIto.hasDerivAt_phaseMoments_of_source_window hU hmap n
  simpa only [Real.toNNReal_coe] using hD

include S hBC in
/-- All derived phase-law inputs needed beside the separate raw-correlation
formula, assembled from one actual supplied source entrance. -/
theorem derived_inputs (ha : 0 < a)
    (base : ∀ x θ : ℝ, Family P hB hC hBC a x θ) :
    (∀ x, 0 < x → IsProbabilityMeasure (ν x)) ∧
    HasPhaseItoExpectationEquation a ν ∧
    (∀ n : ℤ, Tendsto (fun x => phaseMoments ν x n) (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
    (∀ x, 0 < x → ∀ n : ℤ, phaseMoments ν x n =
      ∫ θ, (∫ w, phaseCharacter n (terminal (base x θ) 0 w) ∂P) ∂S.initialLaw x) :=
  ⟨S.probability, S.ito_expectation (hBC := hBC), S.entrance_moments ha, S.restart base⟩

end ActualPhaseEntrance
end SineBetaBKT.PhaseEntranceInputs
