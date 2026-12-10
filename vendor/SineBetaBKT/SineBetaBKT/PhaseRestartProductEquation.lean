module

public import SineBetaBKT.PhaseRestartAdaptedVersion
public import MatrixBougerol.CanonicalItoLeftSum
public import MatrixBougerol.JointInMeasureConvergence

/-! Product-space tools for restarting an actual finite-source phase at an
independent random angle. Sectional convergence in probability is integrated
by dominated convergence of bounded error-event probabilities. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open SineBetaBKT.CappedBrownianShift
open LaguerreGeneral.Internal MatrixBougerol.InitiallyKnownItoReversal
open MatrixBougerol.CanonicalItoLeftSum

namespace SineBetaBKT.PhaseRestartProductEquation

variable {A Ω E : Type*} [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
variable {η : Measure A} {P : Measure Ω} [IsProbabilityMeasure η] [IsProbabilityMeasure P]

/-- Sectionwise convergence in probability implies product convergence.
Joint measurability is the only cross-parameter hypothesis. -/
theorem tendstoInMeasure_prod_of_sections
    [PseudoEMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (F : ℕ → A × Ω → E) (g : A × Ω → E)
    (hF : ∀ n, Measurable (F n)) (hg : Measurable g)
    (hsections : ∀ a, TendstoInMeasure P (fun n w => F n (a,w)) atTop (fun w => g (a,w))) :
    TendstoInMeasure (η.prod P) F atTop g := by
  intro ε hε
  let S : ℕ → Set (A × Ω) := fun n => {z | ε ≤ edist (F n z) (g z)}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const ((hF n).edist hg)
  have he (n : ℕ) : (η.prod P) (S n) =
      ∫⁻ a, P {w | ε ≤ edist (F n (a,w)) (g (a,w))} ∂η :=
    Measure.prod_apply (hS n)
  have hm (n : ℕ) : Measurable (fun a => P {w | ε ≤ edist (F n (a,w)) (g (a,w))}) :=
    measurable_measure_prodMk_left (hS n)
  have ht := tendsto_lintegral_filter_of_dominated_convergence' (μ := η)
    (bound := fun _ => (1 : ℝ≥0∞)) (Eventually.of_forall fun n => (hm n).aemeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => prob_le_one)
    (by simp) (ae_of_all _ fun a => hsections a ε hε)
  change Tendsto (fun n => (η.prod P) (S n)) atTop (𝓝 0)
  simpa only [he, lintegral_zero] using ht

/-- Product filtration with the initial-angle coordinate known at time zero. -/
def productPrefixFiltration (ℱ : Filtration ℝ≥0 mΩ) :
    Filtration ℝ≥0 (mA.prod mΩ) where
  seq t := mA.prod (ℱ t)
  mono' _s _t hst := sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.mono hst))
  le' t := sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le t))

/-- Brownian motion carried by the second product coordinate. -/
def secondDriver (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (z : A × Ω) : ℝ := B t z.2

theorem secondDriver_isBrownian (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    IsBrownianReal (secondDriver (A := A) B) (η.prod P) where
  hasLaw I := (hB.hasLaw I).comp measurePreserving_snd.hasLaw
  cont := Measure.quasiMeasurePreserving_snd.ae hB.cont

theorem secondDriver_stronglyAdapted
    (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (hBa : StronglyAdapted ℱ B) :
    StronglyAdapted (productPrefixFiltration (A := A) ℱ) (secondDriver B) := by
  intro t
  exact (hBa t).comp_measurable measurable_snd

/-- Independence of an increment from a past sigma algebra survives adjoining
an independent angle coordinate at time zero. -/
theorem indep_snd_productPast {mI mPast : MeasurableSpace Ω}
    (hI : mI ≤ mΩ)
    (hPast : mPast ≤ mΩ) (hind : Indep (_mΩ := mΩ) mI mPast P) :
    Indep (_mΩ := mA.prod mΩ) (mI.comap (Prod.snd : A × Ω → Ω))
      (mA.prod mPast) (@Measure.prod A Ω mA mΩ η P) := by
  apply (Indep_iff _ _ _).2
  intro S T hS hT
  obtain ⟨s, hs, rfl⟩ := hS
  have hm : mA.prod mPast ≤
      (mA.prod mΩ) :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono hPast)
  have hTg : @MeasurableSet (A × Ω) (mA.prod mΩ) T := hm T hT
  have hSg : @MeasurableSet (A × Ω) (mA.prod mΩ) (Prod.snd ⁻¹' s) :=
    (@measurable_snd A Ω mA mΩ) (hI s hs)
  have hTa (a : A) : MeasurableSet[mPast] (Prod.mk a ⁻¹' T) :=
    (@measurable_prodMk_left A Ω inferInstance mPast a) hT
  rw [@Measure.prod_apply A Ω mA mΩ η P inferInstance _ (hSg.inter hTg),
    @Measure.prod_apply A Ω mA mΩ η P inferInstance _ hSg,
    @Measure.prod_apply A Ω mA mΩ η P inferInstance _ hTg]
  change (∫⁻ a, P (s ∩ (Prod.mk a ⁻¹' T)) ∂η) =
    (∫⁻ _a, P s ∂η) * (∫⁻ a, P (Prod.mk a ⁻¹' T) ∂η)
  calc
    _ = ∫⁻ a, P s * P (Prod.mk a ⁻¹' T) ∂η :=
      lintegral_congr fun a => (@Indep_iff Ω mI mPast mΩ P).1 hind s (Prod.mk a ⁻¹' T) hs (hTa a)
    _ = P s * (∫⁻ a, P (Prod.mk a ⁻¹' T) ∂η) := lintegral_const_mul _ (@measurable_measure_prodMk_left A Ω mA mΩ P inferInstance T hTg)
    _ = _ := by simp

/-- Actual Brownian increments are independent of the enlarged product past. -/
theorem secondDriver_increment_indep
    (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => B t w - B s w) (borel ℝ)) (ℱ s) P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun z : A × Ω => secondDriver B t z - secondDriver B s z) (borel ℝ))
      (productPrefixFiltration (A := A) ℱ s) (η.prod P) := by
  have h := indep_snd_productPast (A := A) (η := η) (P := P)
    (((hBa t).mono (ℱ.le t)).measurable.sub ((hBa s).mono (ℱ.le s)).measurable).comap_le
    (ℱ.le s) (hind s t hst)
  change Indep (MeasurableSpace.comap (fun z : A × Ω => B t z.2 - B s z.2) (borel ℝ))
    (mA.prod (ℱ s)) (η.prod P)
  convert h using 1
  rw [MeasurableSpace.comap_comp]
  rfl

end SineBetaBKT.PhaseRestartProductEquation

namespace SineBetaBKT.CanonicalPhaseFamily
open PhaseRestartProductEquation SineBetaPhaseFinite
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)

/-- Capped at elapsed time one solely to obtain global continuous integrands. -/
def restartUnitTime (t : ℝ≥0) : Icc (0 : ℝ≥0) 1 := ⟨min t 1, bot_le, min_le_right _ _⟩

theorem continuous_restartUnitTime : Continuous restartUnitTime :=
  (continuous_id.min continuous_const).subtype_mk _

def restartProductPhase (ell : ℝ) (t : ℝ≥0) (z : ℝ × ContinuousPairPath) : ℝ :=
  restartAdaptedPhase families ell (min t 1) z

theorem restartProductPhase_stronglyAdapted (ell : ℝ) :
    StronglyAdapted (productPrefixFiltration (A := ℝ) continuousPathFiltration)
      (restartProductPhase families ell) := by
  intro t
  have h : StronglyMeasurable[(productPrefixFiltration (A := ℝ) continuousPathFiltration) (min t 1)]
      (restartAdaptedPhase families ell (min t 1)) :=
    (prefixMeasurable_restartAdaptedPhase families ell (min t 1)).stronglyMeasurable
  exact h.mono ((productPrefixFiltration (A := ℝ) continuousPathFiltration).mono (min_le_left _ _))

theorem restartProductPhase_continuous (η : Measure ℝ) [IsProbabilityMeasure η] (ell : ℝ) :
    ∀ᵐ z ∂η.prod P, Continuous (fun t => restartProductPhase families ell t z) := by
  filter_upwards [ae_restartProductGood_prod families ell η] with z hz
  have he : (fun t => restartProductPhase families ell t z) =
      (fun t => initialAngleUnitPath families ell z (restartUnitTime t)) :=
    funext fun t => restartAdaptedPhase_eq_unitPath_on_good families ell hz (restartUnitTime t)
  rw [he]
  exact (initialAngleUnitPath families ell z).continuous.comp continuous_restartUnitTime

def restartPhaseNoise (j : Fin 2) (y : ℝ) : ℝ := if j = 0 then Real.cos y - 1 else Real.sin y

theorem continuous_restartPhaseNoise (j : Fin 2) : Continuous (restartPhaseNoise j) := by
  unfold restartPhaseNoise
  by_cases hj : j = 0
  · convert (Real.continuous_cos.sub (continuous_const (y := (1 : ℝ)))) using 1
    funext y
    simp [hj]
  · convert Real.continuous_sin using 1
    funext y
    simp [hj]

def restartProductNoise (ell : ℝ) (j : Fin 2) (t : ℝ≥0) (z : ℝ × ContinuousPairPath) : ℝ :=
  restartPhaseNoise j (restartProductPhase families ell t z)

theorem restartProductNoise_stronglyAdapted (ell : ℝ) (j : Fin 2) :
    StronglyAdapted (productPrefixFiltration (A := ℝ) continuousPathFiltration)
      (restartProductNoise families ell j) :=
  fun t => (continuous_restartPhaseNoise j).comp_stronglyMeasurable
    (restartProductPhase_stronglyAdapted families ell t)

theorem restartProductNoise_continuous (η : Measure ℝ) [IsProbabilityMeasure η] (ell : ℝ) (j : Fin 2) :
    ∀ᵐ z ∂η.prod P, Continuous (fun t => restartProductNoise families ell j t z) :=
  (restartProductPhase_continuous families η ell).mono fun _ hc => (continuous_restartPhaseNoise j).comp hc

variable (η : Measure ℝ) [IsProbabilityMeasure η]

/-- The genuine canonical product-space stochastic integral, with the initial
angle coordinate already present in the time-zero sigma algebra. -/
def restartProductIto (ell : ℝ) (j : Fin 2) : ℝ≥0 → (ℝ × ContinuousPairPath) → ℝ :=
  continuousLocalIto
    (secondDriver_isBrownian (η := η) _ (continuousDrivers_isBrownian P hB hC j))
    (productPrefixFiltration (A := ℝ) continuousPathFiltration)
    (secondDriver_stronglyAdapted _ _ (continuousDrivers_stronglyAdapted j))
    (secondDriver_increment_indep (η := η) _ _ (continuousDrivers_stronglyAdapted j)
      (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC j))
    (restartProductNoise families ell j) (restartProductNoise_stronglyAdapted families ell j)
    (restartProductNoise_continuous families η ell j)

/-- The global continuous path counterpart of the adapted capped process. -/
def restartContinuousPhase (ell : ℝ) (t : ℝ≥0) (z : ℝ × ContinuousPairPath) : ℝ :=
  initialAngleUnitPath families ell z (restartUnitTime t)

def restartSourceDrift (ell : ℝ) (r : ℝ) (z : ℝ × ContinuousPairPath) : ℝ :=
  a*x/2 * Real.exp (a*(r-1)/2) - a * Real.sin (restartContinuousPhase families ell r.toNNReal z) +
    ell * (Real.cos (restartContinuousPhase families ell r.toNNReal z) - 1)

/-- A jointly measurable residual, evaluated through the continuous-path version. -/
def restartProductResidual (ell : ℝ) (T : ℝ≥0) (z : ℝ × ContinuousPairPath) : ℝ :=
  restartContinuousPhase families ell T z - z.1 -
    ∫ r in Ioc (0 : ℝ) (T : ℝ), restartSourceDrift families ell r z

theorem measurable_restartProductResidual (ell : ℝ) (T : ℝ≥0) :
    Measurable (restartProductResidual families ell T) := by
  have heval : Measurable (fun p : FlowContinuousPathLp.UnitPath × Icc (0 : ℝ≥0) 1 => p.1 p.2) :=
    continuous_eval.measurable
  have hy : Measurable (fun p : (ℝ × ContinuousPairPath) × ℝ =>
      restartContinuousPhase families ell p.2.toNNReal p.1) :=
    heval.comp (((measurable_initialAngleUnitPath families ell).comp measurable_fst).prodMk
      ((continuous_restartUnitTime.measurable.comp measurable_real_toNNReal).comp measurable_snd))
  have hd : Measurable (fun p : (ℝ × ContinuousPairPath) × ℝ => restartSourceDrift families ell p.2 p.1) := by
    unfold restartSourceDrift
    fun_prop
  have hi : Measurable (fun z : ℝ × ContinuousPairPath =>
      ∫ r in Ioc (0 : ℝ) (T : ℝ), restartSourceDrift families ell r z) :=
    (hd.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))).measurable
  exact ((measurable_initialAngleUnitPath_eval families ell (restartUnitTime T)).sub measurable_fst).sub hi

/-- For each deterministic angle the continuous version agrees with the raw
phase throughout the source interval. -/
theorem restartContinuousPhase_ae_eq_phasePath (ell θ : ℝ) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ 1 →
      restartContinuousPhase families ell t (θ,w) = phasePath (families θ) ell t w := by
  filter_upwards [initialAngleUnitPath_ae_eq_phasePath families ell θ] with w hw
  intro t ht
  have he : restartUnitTime t = ⟨t, bot_le, ht⟩ := Subtype.ext (min_eq_left ht)
  change initialAngleUnitPath families ell (θ,w) (restartUnitTime t) = _
  rw [he]
  exact hw ⟨t, bot_le, ht⟩

theorem restartProductResidual_ae_eq_source (ell θ : ℝ) (T : ℝ≥0) (hT : T ≤ 1) :
    (fun w => restartProductResidual families ell T (θ,w)) =ᵐ[P]
      (fun w => phasePath (families θ) ell T w - θ -
        ∫ r in Ioc (0 : ℝ) (T : ℝ),
          (a*x/2 * Real.exp (a*(r-1)/2) - a * Real.sin (phasePath (families θ) ell r.toNNReal w) +
            ell * (Real.cos (phasePath (families θ) ell r.toNNReal w) - 1))) := by
  filter_upwards [restartContinuousPhase_ae_eq_phasePath families ell θ] with w hw
  unfold restartProductResidual
  rw [hw T hT]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hrT : r.toNNReal ≤ T := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (le_of_lt hr.1)]
    exact hr.2
  unfold restartSourceDrift
  dsimp only
  rw [hw r.toNNReal (hrT.trans hT)]

def restartProductLeftSum (ell : ℝ) (T : ℝ≥0) (n : ℕ) (z : ℝ × ContinuousPairPath) : ℝ :=
  ∑ j : Fin 2, randomLeftSum (secondDriver (A := ℝ) (continuousDrivers j))
    (restartProductNoise families ell j) T n z

theorem measurable_restartProductLeftSum (ell : ℝ) (T : ℝ≥0) (n : ℕ) :
    Measurable (restartProductLeftSum families ell T n) := by
  apply Finset.measurable_sum
  intro j _
  exact randomLeftSum_measurable (productPrefixFiltration (A := ℝ) continuousPathFiltration)
    (secondDriver_stronglyAdapted _ _ (continuousDrivers_stronglyAdapted j))
    _ (restartProductNoise_stronglyAdapted families ell j) T n

theorem restartProductLeftSum_section_ae_eq (ell θ : ℝ) (T : ℝ≥0) (hT : T ≤ 1) (n : ℕ) :
    (fun w => restartProductLeftSum families ell T n (θ,w)) =ᵐ[P]
      (fun w => ∑ j : Fin 2, randomLeftSum (continuousDrivers j)
        (fun t w => diffusion ((families θ).trajectory ell t w) 0 j) T n w) := by
  filter_upwards [restartAdaptedPhase_ae_eq_phasePath families ell θ] with w hw
  unfold restartProductLeftSum
  apply Finset.sum_congr rfl
  intro j _
  simp only [randomLeftSum, simpleItoSum]
  apply Finset.sum_congr rfl
  intro l hl
  have ht : uniformItoTime T n l ≤ 1 :=
    (uniformItoTime_le T n l (Nat.le_of_lt (Finset.mem_range.mp hl))).trans hT
  have hc : restartProductNoise families ell j (uniformItoTime T n l) (θ,w) =
      diffusion ((families θ).trajectory ell (uniformItoTime T n l) w) 0 j := by
    unfold restartProductNoise restartProductPhase
    rw [min_eq_left ht, hw ⟨uniformItoTime T n l, bot_le, ht⟩]
    simp only [restartPhaseNoise, diffusion, phasePath, ite_eq_left]
  rw [hc]
  rfl

/-- The fixed-angle source equation supplies the section limit of literal
product-space predictable left sums. -/
theorem restartProductLeftSum_section_tendsto (ell θ : ℝ) (T : ℝ≥0) (hT : T ≤ 1) :
    TendstoInMeasure P (fun n w => restartProductLeftSum families ell T n (θ,w)) atTop
      (fun w => restartProductResidual families ell T (θ,w)) := by
  let H := fun (j : Fin 2) t w => diffusion ((families θ).trajectory ell t w) 0 j
  have hHa j : StronglyAdapted continuousPathFiltration (H j) :=
    fun t => (lipschitz_diffusion 0 j).continuous.comp_stronglyMeasurable ((families θ).adapted ell t)
  have hHc j : ∀ᵐ w ∂P, Continuous (fun t => H j t w) :=
    ((families θ).continuous ell).mono fun _ hc => (lipschitz_diffusion 0 j).continuous.comp hc
  let J := fun j => phaseIto continuousDrivers (continuousDrivers_isBrownian P hB hC)
    continuousPathFiltration continuousDrivers_stronglyAdapted
    (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC)
    ((families θ).trajectory ell) ((families θ).adapted ell) ((families θ).continuous ell) 0 j T
  have hconv j : TendstoInMeasure P (randomLeftSum (continuousDrivers j) (H j) T) atTop (J j) :=
    continuousLocalIto_leftSum_tendstoInMeasure (continuousDrivers_isBrownian P hB hC j)
      continuousPathFiltration (continuousDrivers_stronglyAdapted j)
      (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC j)
      (H j) (hHa j) (hHc j) T
  have hsum := MatrixBougerol.JointInMeasureConvergence.finite_sum_tendstoInMeasure Finset.univ
    (fun j => randomLeftSum (continuousDrivers j) (H j) T) J
    (fun j _ n => (randomLeftSum_measurable continuousPathFiltration (continuousDrivers_stronglyAdapted j)
      (H j) (hHa j) T n).aestronglyMeasurable) (fun j _ => hconv j)
  have hR : (fun w => ∑ j : Fin 2, J j w) =ᵐ[P]
      (fun w => restartProductResidual families ell T (θ,w)) := by
    filter_upwards [(source_equation (families θ) ell).2,
      restartProductResidual_ae_eq_source families ell θ T hT] with w hw hR
    rw [hR]
    simpa only [Fin.sum_univ_two, J, phasePath] using (hw T hT).symm
  exact TendstoInMeasure.congr
    (fun n => (restartProductLeftSum_section_ae_eq families ell θ T hT n).symm) hR hsum

/-- Fubini/DCT gives the source residual as the product in-measure limit. -/
theorem restartProductLeftSum_tendsto_residual (ell : ℝ) (T : ℝ≥0) (hT : T ≤ 1) :
    TendstoInMeasure (η.prod P) (restartProductLeftSum families ell T) atTop
      (restartProductResidual families ell T) :=
  tendstoInMeasure_prod_of_sections _ _ (measurable_restartProductLeftSum families ell T)
    (measurable_restartProductResidual families ell T)
    (fun θ => restartProductLeftSum_section_tendsto families ell θ T hT)

/-- The same literal sums converge to the genuine product canonical Itô sum. -/
theorem restartProductLeftSum_tendsto_Ito (ell : ℝ) (T : ℝ≥0) :
    TendstoInMeasure (η.prod P) (restartProductLeftSum families ell T) atTop
      (fun z => ∑ j : Fin 2, restartProductIto families η ell j T z) := by
  apply MatrixBougerol.JointInMeasureConvergence.finite_sum_tendstoInMeasure Finset.univ
    (fun j => randomLeftSum (secondDriver (A := ℝ) (continuousDrivers j))
      (restartProductNoise families ell j) T)
    (fun j => restartProductIto families η ell j T)
  · intro j _ n
    exact (randomLeftSum_measurable (productPrefixFiltration (A := ℝ) continuousPathFiltration)
      (secondDriver_stronglyAdapted _ _ (continuousDrivers_stronglyAdapted j))
      _ (restartProductNoise_stronglyAdapted families ell j) T n).aestronglyMeasurable
  · intro j _
    exact continuousLocalIto_leftSum_tendstoInMeasure
      (secondDriver_isBrownian (η := η) _ (continuousDrivers_isBrownian P hB hC j))
      (productPrefixFiltration (A := ℝ) continuousPathFiltration)
      (secondDriver_stronglyAdapted _ _ (continuousDrivers_stronglyAdapted j))
      (secondDriver_increment_indep (η := η) _ _ (continuousDrivers_stronglyAdapted j)
        (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC j))
      _ (restartProductNoise_stronglyAdapted families ell j)
      (restartProductNoise_continuous families η ell j) T

/-- The actual source residual for independent random initial angle, identified
with the genuine canonical product stochastic integrals. -/
theorem restartProductResidual_eq_Ito (ell : ℝ) (T : ℝ≥0) (hT : T ≤ 1) :
    restartProductResidual families ell T =ᵐ[η.prod P]
      (fun z => ∑ j : Fin 2, restartProductIto families η ell j T z) :=
  tendstoInMeasure_ae_unique
    (restartProductLeftSum_tendsto_residual families η ell T hT)
    (restartProductLeftSum_tendsto_Ito families η ell T)

theorem restartAdaptedResidual_eq_on_good (ell : ℝ) (T : ℝ≥0) (hT : T ≤ 1)
    {z : ℝ × ContinuousPairPath} (hz : z ∈ restartProductGood families ell) :
    restartAdaptedPhase families ell T z - z.1 -
      (∫ r in Ioc (0 : ℝ) (T : ℝ),
        (a*x/2 * Real.exp (a*(r-1)/2) - a * Real.sin (restartAdaptedPhase families ell r.toNNReal z) +
          ell * (Real.cos (restartAdaptedPhase families ell r.toNNReal z) - 1))) =
      restartProductResidual families ell T z := by
  unfold restartProductResidual
  have he (t : ℝ≥0) (ht : t ≤ 1) :
      restartAdaptedPhase families ell t z = restartContinuousPhase families ell t z := by
    have htime : restartUnitTime t = ⟨t, bot_le, ht⟩ := Subtype.ext (min_eq_left ht)
    change _ = initialAngleUnitPath families ell z (restartUnitTime t)
    rw [htime]
    exact restartAdaptedPhase_eq_unitPath_on_good families ell hz ⟨t, bot_le, ht⟩
  rw [he T hT]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hrT : r.toNNReal ≤ T := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (le_of_lt hr.1)]
    exact hr.2
  dsimp only
  unfold restartSourceDrift
  rw [he r.toNNReal (hrT.trans hT)]

/-- The raw prefix-adapted representative satisfies the actual source equation
for an independent random initial angle, with genuine product canonical integrals. -/
theorem restartAdaptedPhase_product_equation (ell : ℝ) (T : ℝ≥0) (hT : T ≤ 1) :
    ∀ᵐ z ∂η.prod P,
      restartAdaptedPhase families ell T z - z.1 -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          (a*x/2 * Real.exp (a*(r-1)/2) - a * Real.sin (restartAdaptedPhase families ell r.toNNReal z) +
            ell * (Real.cos (restartAdaptedPhase families ell r.toNNReal z) - 1))) =
        ∑ j : Fin 2, restartProductIto families η ell j T z := by
  filter_upwards [ae_restartProductGood_prod families ell η,
    restartProductResidual_eq_Ito families η ell T hT] with z hz he
  exact (restartAdaptedResidual_eq_on_good families ell T hT hz).trans he

theorem continuous_restartProductResidual (ell : ℝ) (z : ℝ × ContinuousPairPath) :
    Continuous (fun T => restartProductResidual families ell T z) := by
  have hc : Continuous (fun t => restartContinuousPhase families ell t z) :=
    (initialAngleUnitPath families ell z).continuous.comp continuous_restartUnitTime
  have hcr : Continuous (fun r : ℝ => restartContinuousPhase families ell r.toNNReal z) :=
    hc.comp continuous_real_toNNReal
  have hd : Continuous (fun r => restartSourceDrift families ell r z) := by
    unfold restartSourceDrift
    fun_prop
  have hp : Continuous (fun u : ℝ => ∫ r in (0 : ℝ)..u, restartSourceDrift families ell r z) :=
    continuous_iff_continuousAt.2 fun u => (hd.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  have he : (fun T => restartProductResidual families ell T z) =
      (fun T : ℝ≥0 => restartContinuousPhase families ell T z - z.1 -
        ∫ r in (0 : ℝ)..(T : ℝ), restartSourceDrift families ell r z) := by
    funext T
    unfold restartProductResidual
    rw [intervalIntegral.integral_of_le T.coe_nonneg]
  rw [he]
  convert (hc.sub (continuous_const (y := z.1))).sub (hp.comp NNReal.continuous_coe) using 1
  funext T
  rfl

theorem restartProductIto_continuous (ell : ℝ) (j : Fin 2) :
    ∀ᵐ z ∂η.prod P, Continuous (fun T => restartProductIto families η ell j T z) :=
  (continuousLocalIto_spec
    (secondDriver_isBrownian (η := η) _ (continuousDrivers_isBrownian P hB hC j))
    (productPrefixFiltration (A := ℝ) continuousPathFiltration)
    (secondDriver_stronglyAdapted _ _ (continuousDrivers_stronglyAdapted j))
    (secondDriver_increment_indep (η := η) _ _ (continuousDrivers_stronglyAdapted j)
      (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC j))
    _ (restartProductNoise_stronglyAdapted families ell j)
    (restartProductNoise_continuous families η ell j)).2.1

/-- A single product-probability event carries the genuine residual identity
at every time of the finite source interval. -/
theorem restartProductResidual_eq_Ito_all_times (ell : ℝ) :
    ∀ᵐ z ∂η.prod P, ∀ T : ℝ≥0, T ≤ 1 →
      restartProductResidual families ell T z = ∑ j : Fin 2, restartProductIto families η ell j T z := by
  let d : ℕ → Icc (0 : ℝ≥0) 1 := TopologicalSpace.denseSeq _
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hseq : ∀ᵐ z ∂η.prod P, ∀ n, restartProductResidual families ell (d n) z =
      ∑ j : Fin 2, restartProductIto families η ell j (d n) z :=
    ae_all_iff.2 fun n => restartProductResidual_eq_Ito families η ell (d n) (d n).property.2
  filter_upwards [hseq, ae_all_iff.2 (restartProductIto_continuous families η ell)] with z hz hc
  have hs : Continuous (fun t : Icc (0 : ℝ≥0) 1 =>
      ∑ j : Fin 2, restartProductIto families η ell j t z) := by
    apply continuous_finsetSum
    intro j _
    exact (hc j).comp continuous_subtype_val
  have he : Continuous (fun t : Icc (0 : ℝ≥0) 1 => restartProductResidual families ell t z) :=
    (continuous_restartProductResidual families ell z).comp continuous_subtype_val
  have heq := Continuous.ext_on hd he hs (by rintro _ ⟨n, rfl⟩; exact hz n)
  intro T hT
  exact congrFun heq ⟨T, bot_le, hT⟩

/-- The random-initial-angle source equation on one event for every unit time. -/
theorem restartAdaptedPhase_product_equation_all_times (ell : ℝ) :
    ∀ᵐ z ∂η.prod P, ∀ T : ℝ≥0, T ≤ 1 →
      restartAdaptedPhase families ell T z - z.1 -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          (a*x/2 * Real.exp (a*(r-1)/2) - a * Real.sin (restartAdaptedPhase families ell r.toNNReal z) +
            ell * (Real.cos (restartAdaptedPhase families ell r.toNNReal z) - 1))) =
        ∑ j : Fin 2, restartProductIto families η ell j T z := by
  filter_upwards [ae_restartProductGood_prod families ell η,
    restartProductResidual_eq_Ito_all_times families η ell] with z hz he
  intro T hT
  exact (restartAdaptedResidual_eq_on_good families ell T hT hz).trans (he T hT)

omit [IsProbabilityMeasure η] in
theorem restartAdaptedPhase_product_initial (ell : ℝ) :
    (fun z => restartAdaptedPhase families ell 0 z) =ᵐ[η.prod P] (fun z => z.1) := by
  have hm : Measurable (restartAdaptedPhase families ell 0) := by
    have he : restartProductPhase families ell 0 = restartAdaptedPhase families ell 0 := by
      funext z
      unfold restartProductPhase
      rw [min_eq_left zero_le_one]
    rw [← he]
    exact ((restartProductPhase_stronglyAdapted families ell 0).mono
      ((productPrefixFiltration (A := ℝ) continuousPathFiltration).le 0)).measurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm measurable_fst)).2
  apply ae_of_all
  intro θ
  filter_upwards [restartAdaptedPhase_ae_eq_phasePath families ell θ, (families θ).initial ell] with w hw h₀
  have hinit : phasePath (families θ) ell 0 w = θ := by
    change (families θ).trajectory ell 0 w 0 = θ
    simpa only [SineBetaPhaseFinite.initial, ite_eq_left] using congrFun h₀ 0
  exact (hw ⟨0, by simp⟩).trans hinit

end SineBetaBKT.CanonicalPhaseFamily
