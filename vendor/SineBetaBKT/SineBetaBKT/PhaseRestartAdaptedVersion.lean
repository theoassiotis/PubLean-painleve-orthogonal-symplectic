module

public import SineBetaBKT.PhaseRestartJointVersion

/-! Prefix-measurable initial-angle versions obtained by taking time-section
limits of raw adapted phases at countably many deterministic angles. On a
jointly measurable event of full measure in every angle section, these limits
are the jointly measurable actual continuous unit paths. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open SineBetaBKT.CappedBrownianShift

namespace SineBetaBKT.PhaseRestartJointVersion

/-- The canonical pointwise limit is measurable even when some sequences do
not converge: its default value there is a fixed constant. -/
theorem measurable_limUnder_of_measurable_seq
    {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (A : ℕ → Z → E) (hA : ∀ n, Measurable (A n)) :
    Measurable (fun z => limUnder atTop (fun n => A n z)) := by
  classical
  let S : Set Z := {z | ∃ v, Tendsto (fun n => A n z) atTop (𝓝 v)}
  have hS : MeasurableSet S := measurableSet_exists_tendsto hA
  let c : E := Classical.choice (inferInstance : Nonempty E)
  apply measurable_of_tendsto_metrizable
    (f := fun n => S.piecewise (A n) (fun _ => c))
    (fun n => (hA n).piecewise hS measurable_const)
  apply tendsto_pi_nhds.2
  intro z
  by_cases hz : z ∈ S
  · simpa only [piecewise, hz, ite_eq_left] using tendsto_nhds_limUnder hz
  · simp only [piecewise, hz]
    rw [limUnder_of_not_tendsto hz]
    exact tendsto_const_nhds

end SineBetaBKT.PhaseRestartJointVersion

namespace SineBetaBKT.CanonicalPhaseFamily
open PhaseRestartJointVersion
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)

def restartDenseAngle : ℕ → ℝ := TopologicalSpace.denseSeq ℝ

theorem exists_restartApprox_index (ell : ℝ) (n : ℕ) (θ : ℝ) :
    ∃ k, dist (phasePathL2 (families (restartDenseAngle k)) ell)
      (phasePathL2 (families θ) ell) < (1/2 : ℝ)^n := by
  apply (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open
    (s := {t | dist (phasePathL2 (families t) ell) (phasePathL2 (families θ) ell) < (1/2 : ℝ)^n})
    (isOpen_lt ((continuous_phasePathL2_angle families ell).dist continuous_const) continuous_const)
  refine ⟨θ, ?_⟩
  change dist _ _ < _
  rw [dist_self]
  exact pow_pos (by norm_num : (0 : ℝ) < 1/2) n

/-- A Borel first-index choice with summable path-L2 error. -/
def restartApproxIndex (ell : ℝ) (n : ℕ) (θ : ℝ) : ℕ :=
  Nat.find (exists_restartApprox_index families ell n θ)

theorem measurable_restartApproxIndex (ell : ℝ) (n : ℕ) :
    Measurable (restartApproxIndex families ell n) :=
  measurable_find (exists_restartApprox_index families ell n) fun _k =>
    (isOpen_lt (continuous_const.dist (continuous_phasePathL2_angle families ell)) continuous_const).measurableSet

def restartApproxUnitPath (ell : ℝ) (n : ℕ) (z : ℝ × ContinuousPairPath) :
    FlowContinuousPathLp.UnitPath :=
  phaseUnitPath (families (restartDenseAngle (restartApproxIndex families ell n z.1))) ell z.2

private theorem restartUnitPath_measurable (ell : ℝ) (k : ℕ) :
    Measurable (phaseUnitPath (families (restartDenseAngle k)) ell) :=
  FlowContinuousPathLp.unitPathVersion_measurable _ _ _

theorem measurable_restartApproxUnitPath (ell : ℝ) (n : ℕ) :
    Measurable (restartApproxUnitPath families ell n) := by
  have he : Measurable (fun z : ℕ × ContinuousPairPath =>
      phaseUnitPath (families (restartDenseAngle z.1)) ell z.2) :=
    measurable_from_prod_countable_right (restartUnitPath_measurable families ell)
  exact he.comp (f := fun z : ℝ × ContinuousPairPath =>
    (restartApproxIndex families ell n z.1, z.2))
    (((measurable_restartApproxIndex families ell n).comp measurable_fst).prodMk measurable_snd)

/-- The raw canonical adapted phase at the selected deterministic angle. -/
def restartRawApprox (ell : ℝ) (n : ℕ) (t : ℝ≥0) (z : ℝ × ContinuousPairPath) : ℝ :=
  phasePath (families (restartDenseAngle (restartApproxIndex families ell n z.1))) ell t z.2

/-- Borel initial-angle and raw time-prefix joint measurability. -/
theorem prefixMeasurable_restartRawApprox (ell : ℝ) (n : ℕ) (t : ℝ≥0) :
    @Measurable (ℝ × ContinuousPairPath) ℝ
      ((borel ℝ).prod (continuousPathFiltration t)) (borel ℝ)
      (restartRawApprox families ell n t) := by
  let : MeasurableSpace ContinuousPairPath := continuousPathFiltration t
  change Measurable (restartRawApprox families ell n t)
  have he : Measurable (fun z : ℕ × ContinuousPairPath =>
      phasePath (families (restartDenseAngle z.1)) ell t z.2) :=
    measurable_from_prod_countable_right fun k => (phasePath_adapted (families (restartDenseAngle k)) ell t).measurable
  exact he.comp (((measurable_restartApproxIndex families ell n).comp measurable_fst).prodMk measurable_snd)

/-- Time-section limits, with no future-dependent good-event modification. -/
def restartAdaptedPhase (ell : ℝ) (t : ℝ≥0) (z : ℝ × ContinuousPairPath) : ℝ :=
  limUnder atTop (fun n => restartRawApprox families ell n t z)

theorem prefixMeasurable_restartAdaptedPhase (ell : ℝ) (t : ℝ≥0) :
    @Measurable (ℝ × ContinuousPairPath) ℝ
      ((borel ℝ).prod (continuousPathFiltration t)) (borel ℝ)
      (restartAdaptedPhase families ell t) := by
  let : MeasurableSpace ContinuousPairPath := continuousPathFiltration t
  exact measurable_limUnder_of_measurable_seq _ (fun n => prefixMeasurable_restartRawApprox families ell n t)

/-- The actual continuous-path approximants have geometric L2 error. -/
theorem restartApproxUnitPath_L2_error_le (ell : ℝ) (n : ℕ) (θ : ℝ) :
    eLpNorm (fun w => restartApproxUnitPath families ell n (θ,w) -
      phaseUnitPath (families θ) ell w) 2 P ≤ (1/2 : ℝ≥0∞)^n := by
  change eLpNorm (phaseUnitPath (families (restartDenseAngle (restartApproxIndex families ell n θ))) ell -
    phaseUnitPath (families θ) ell) 2 P ≤ _
  rw [← Lp.edist_toLp_toLp _ _ (phaseUnitPath_memLp _ _) (phaseUnitPath_memLp _ _)]
  change edist (phasePathL2 (families (restartDenseAngle (restartApproxIndex families ell n θ))) ell)
    (phasePathL2 (families θ) ell) ≤ _
  rw [edist_dist]
  calc
    _ ≤ ENNReal.ofReal ((1/2 : ℝ)^n) :=
      ENNReal.ofReal_le_ofReal (Nat.find_spec (exists_restartApprox_index families ell n θ)).le
    _ = _ := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2)]
      norm_num [ENNReal.ofReal_div_of_pos]

/-- Geometric path-L2 error gives almost-sure convergence for each angle. -/
theorem restartApproxUnitPath_ae_tendsto (ell θ : ℝ) :
    ∀ᵐ w ∂P, Tendsto (fun n => restartApproxUnitPath families ell n (θ,w)) atTop
      (𝓝 (initialAngleUnitPath families ell (θ,w))) := by
  have hs : (∑' n, eLpNorm (fun w => restartApproxUnitPath families ell n (θ,w) -
      phaseUnitPath (families θ) ell w) 2 P) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∑' n, (1/2 : ℝ≥0∞)^n :=
        ENNReal.tsum_le_tsum (fun n => restartApproxUnitPath_L2_error_le families ell n θ)
      _ < ∞ := by rw [ENNReal.tsum_geometric]; norm_num
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) hs,
    initialAngleUnitPath_ae_eq families ell θ] with w hw he
  rw [he]
  exact tendsto_iff_norm_sub_tendsto_zero.2 hw.tendsto_atTop_zero

theorem exists_restartRawGood (ell : ℝ) :
    ∃ s : Set ContinuousPairPath, MeasurableSet s ∧ (∀ᵐ w ∂P, w ∈ s) ∧
      ∀ w ∈ s, ∀ k (t : Icc (0 : ℝ≥0) 1),
        phaseUnitPath (families (restartDenseAngle k)) ell w t =
          phasePath (families (restartDenseAngle k)) ell t w := by
  have h : ∀ᵐ w ∂P, ∀ k (t : Icc (0 : ℝ≥0) 1),
      phaseUnitPath (families (restartDenseAngle k)) ell w t =
        phasePath (families (restartDenseAngle k)) ell t w :=
    ae_all_iff.2 fun k => phaseUnitPath_ae_eq (families (restartDenseAngle k)) ell
  obtain ⟨s, hs, hsm, hprop⟩ := h.exists_measurable_mem
  exact ⟨s, hsm, hs, hprop⟩

/-- A single measurable event identifies all raw countable-angle unit paths. -/
def restartRawGood (ell : ℝ) : Set ContinuousPairPath :=
  (exists_restartRawGood families ell).choose

theorem measurableSet_restartRawGood (ell : ℝ) : MeasurableSet (restartRawGood families ell) :=
  (exists_restartRawGood families ell).choose_spec.1

theorem ae_restartRawGood (ell : ℝ) : ∀ᵐ w ∂P, w ∈ restartRawGood families ell :=
  (exists_restartRawGood families ell).choose_spec.2.1

/-- The product-good event is measurable in the angle and full canonical
sample sigma algebra; every deterministic angle section has full measure. -/
def restartProductGood (ell : ℝ) : Set (ℝ × ContinuousPairPath) :=
  {z | z.2 ∈ restartRawGood families ell} ∩
    {z | Tendsto (fun n => restartApproxUnitPath families ell n z) atTop
      (𝓝 (initialAngleUnitPath families ell z))}

theorem measurableSet_restartProductGood (ell : ℝ) : MeasurableSet (restartProductGood families ell) :=
  ((measurableSet_restartRawGood families ell).preimage measurable_snd).inter
    (measurableSet_tendsto_fun (measurable_restartApproxUnitPath families ell)
      (measurable_initialAngleUnitPath families ell))

theorem ae_restartProductGood_section (ell θ : ℝ) :
    ∀ᵐ w ∂P, (θ,w) ∈ restartProductGood families ell := by
  filter_upwards [ae_restartRawGood families ell, restartApproxUnitPath_ae_tendsto families ell θ] with w hw hc
  exact ⟨hw, hc⟩

/-- Full product measure for every initial-angle law, without any exceptional
set depending on that law. -/
theorem ae_restartProductGood_prod (ell : ℝ) (η : Measure ℝ) :
    ∀ᵐ z ∂η.prod P, z ∈ restartProductGood families ell :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_restartProductGood families ell)).2
    (ae_of_all _ fun θ => ae_restartProductGood_section families ell θ)

/-- On the measurable product-good event the prefix-adapted time sections
are precisely the chosen continuous path, simultaneously at every unit time. -/
theorem restartAdaptedPhase_eq_unitPath_on_good (ell : ℝ)
    {z : ℝ × ContinuousPairPath} (hz : z ∈ restartProductGood families ell)
    (t : Icc (0 : ℝ≥0) 1) :
    restartAdaptedPhase families ell t z = initialAngleUnitPath families ell z t := by
  have he (n : ℕ) : restartRawApprox families ell n t z = restartApproxUnitPath families ell n z t :=
    ((exists_restartRawGood families ell).choose_spec.2.2 z.2 hz.1
      (restartApproxIndex families ell n z.1) t).symm
  have ht := ((ContinuousMap.evalCLM ℝ t).continuous.tendsto
    (initialAngleUnitPath families ell z)).comp hz.2
  change limUnder atTop (fun n => restartRawApprox families ell n t z) = _
  apply Filter.Tendsto.limUnder_eq
  have he' : (fun n => restartRawApprox families ell n t z) =
      (fun n => restartApproxUnitPath families ell n z t) := funext he
  rw [he']
  exact ht

theorem restartAdaptedPhase_continuous_on_good (ell : ℝ)
    {z : ℝ × ContinuousPairPath} (hz : z ∈ restartProductGood families ell) :
    Continuous (fun t : Icc (0 : ℝ≥0) 1 => restartAdaptedPhase families ell t z) := by
  have he : (fun t : Icc (0 : ℝ≥0) 1 => restartAdaptedPhase families ell t z) =
      (fun t => initialAngleUnitPath families ell z t) :=
    funext (restartAdaptedPhase_eq_unitPath_on_good families ell hz)
  rw [he]
  exact (initialAngleUnitPath families ell z).continuous

theorem restartAdaptedPhase_ae_continuous_unit (ell θ : ℝ) :
    ∀ᵐ w ∂P, Continuous (fun t : Icc (0 : ℝ≥0) 1 => restartAdaptedPhase families ell t (θ,w)) :=
  (ae_restartProductGood_section families ell θ).mono fun _ hw =>
    restartAdaptedPhase_continuous_on_good families ell hw

/-- The adapted representative is an actual version of the canonical phase,
on one event for all unit times, separately at each initial angle. -/
theorem restartAdaptedPhase_ae_eq_phasePath (ell θ : ℝ) :
    ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) 1,
      restartAdaptedPhase families ell t (θ,w) = phasePath (families θ) ell t w := by
  filter_upwards [ae_restartProductGood_section families ell θ,
    initialAngleUnitPath_ae_eq_phasePath families ell θ] with w hw hc
  intro t
  exact (restartAdaptedPhase_eq_unitPath_on_good families ell hw t).trans (hc t)

/-- Every fixed-angle representative is adapted to the raw canonical filtration. -/
theorem restartAdaptedPhase_stronglyAdapted (ell θ : ℝ) :
    StronglyAdapted continuousPathFiltration (fun t w => restartAdaptedPhase families ell t (θ,w)) := by
  intro t
  let : MeasurableSpace ContinuousPairPath := continuousPathFiltration t
  exact ((prefixMeasurable_restartAdaptedPhase families ell t).comp
    (measurable_const.prodMk measurable_id)).stronglyMeasurable

end SineBetaBKT.CanonicalPhaseFamily
