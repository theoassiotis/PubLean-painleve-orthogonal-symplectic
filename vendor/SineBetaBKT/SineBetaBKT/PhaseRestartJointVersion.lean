module

public import SineBetaBKT.PhaseRestartKernel
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Jointly measurable actual continuous-unit-path representatives indexed by
initial angle. The exceptional set may depend on the angle; no simultaneous
sample continuity in the angle or conditional restart law is asserted. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open SineBetaBKT.CappedBrownianShift

namespace SineBetaBKT.PhaseRestartJointVersion

/-- A jointly measurable pointwise limit on the measurable convergence set,
with value zero elsewhere. -/
theorem exists_measurable_limit_on_convergence_set
    {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (A : ℕ → Z → E) (hA : ∀ n, Measurable (A n)) :
    ∃ G : Z → E, Measurable G ∧ ∀ z,
      (∃ v, Tendsto (fun n => A n z) atTop (𝓝 v)) →
        Tendsto (fun n => A n z) atTop (𝓝 (G z)) := by
  classical
  let S : Set Z := {z | ∃ v, Tendsto (fun n => A n z) atTop (𝓝 v)}
  have hS : MeasurableSet S := measurableSet_exists_tendsto hA
  let G : Z → E := fun z => if hz : z ∈ S then hz.choose else 0
  have hlim : ∀ z, Tendsto (fun n => S.piecewise (A n) (fun _ => 0) z) atTop (𝓝 (G z)) := by
    intro z
    by_cases hz : z ∈ S
    · simpa only [piecewise, hz, ite_eq_left, G, dite_true] using hz.choose_spec
    · simp only [piecewise, hz, G, dite_false]
      exact tendsto_const_nhds
  refine ⟨G, measurable_of_tendsto_metrizable
    (fun n => (hA n).piecewise hS measurable_const) (tendsto_pi_nhds.2 hlim), ?_⟩
  intro z hz
  have hzS : z ∈ S := hz
  rw [show G z = hzS.choose from dite_eq_left hzS]
  exact hzS.choose_spec

/-- A continuous L2-valued map admits a Borel joint representative, with
pointwise-in-parameter a.e. equality. No continuity of its sample representatives
is needed. -/
theorem exists_jointlyMeasurable_L2_representative
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (F : ℝ → Lp E 2 μ) (hF : Continuous F) :
    ∃ G : ℝ × Ω → E, Measurable G ∧ ∀ θ,
      (fun w => G (θ, w)) =ᵐ[μ] (F θ : Ω → E) := by
  classical
  let d : ℕ → ℝ := TopologicalSpace.denseSeq ℝ
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq ℝ
  have hex (n : ℕ) (θ : ℝ) : ∃ k, dist (F (d k)) (F θ) < (1/2 : ℝ)^n := by
    apply hd.exists_mem_open (s := {t | dist (F t) (F θ) < (1/2 : ℝ)^n})
      (isOpen_lt (hF.dist continuous_const) continuous_const)
    refine ⟨θ, ?_⟩
    change dist (F θ) (F θ) < _
    rw [dist_self]
    exact pow_pos (by norm_num : (0 : ℝ) < 1/2) n
  let index (n : ℕ) (θ : ℝ) : ℕ := Nat.find (hex n θ)
  have hi (n : ℕ) : Measurable (index n) :=
    measurable_find (hex n) fun k =>
      (isOpen_lt (continuous_const.dist hF) continuous_const).measurableSet
  let A : ℕ → ℝ × Ω → E := fun n z => F (d (index n z.1)) z.2
  have hA (n : ℕ) : Measurable (A n) := by
    have he : Measurable (fun z : ℕ × Ω => F (d z.1) z.2) :=
      measurable_from_prod_countable_right fun k => (Lp.stronglyMeasurable (F (d k))).measurable
    exact he.comp (((hi n).comp measurable_fst).prodMk measurable_snd)
  have hb (n : ℕ) (θ : ℝ) :
      eLpNorm (fun w => A n (θ,w) - F θ w) 2 μ ≤ (1/2 : ℝ≥0∞)^n := by
    change eLpNorm ((F (d (index n θ)) : Ω → E) - (F θ : Ω → E)) 2 μ ≤ _
    rw [← Lp.edist_def, edist_dist]
    calc
      _ ≤ ENNReal.ofReal ((1/2 : ℝ)^n) := ENNReal.ofReal_le_ofReal (Nat.find_spec (hex n θ)).le
      _ = _ := by rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2)]; norm_num [ENNReal.ofReal_div_of_pos]
  have hae (θ : ℝ) : ∀ᵐ w ∂μ, Tendsto (fun n => A n (θ,w)) atTop (𝓝 (F θ w)) := by
    have hs : (∑' n, eLpNorm (fun w => A n (θ,w) - F θ w) 2 μ) ≠ ∞ := by
      apply ne_of_lt
      calc
        _ ≤ ∑' n, (1/2 : ℝ≥0∞)^n := ENNReal.tsum_le_tsum (fun n => hb n θ)
        _ < ∞ := by rw [ENNReal.tsum_geometric]; norm_num
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) hs] with w hw
    exact tendsto_iff_norm_sub_tendsto_zero.2 hw.tendsto_atTop_zero
  obtain ⟨G, hG, hlim⟩ := exists_measurable_limit_on_convergence_set A hA
  refine ⟨G, hG, fun θ => ?_⟩
  filter_upwards [hae θ] with w hw
  exact tendsto_nhds_unique (hlim (θ,w) ⟨F θ w, hw⟩) hw

end SineBetaBKT.PhaseRestartJointVersion

namespace SineBetaBKT.CanonicalPhaseFamily
open FlowContinuousPathLp PhaseRestartJointVersion
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)

/-- Actual L2(C([0,1])) differentiability in deterministic initial angle. -/
theorem hasDerivAt_phasePathL2_angle (ell θ : ℝ) :
    HasDerivAt (fun s => phasePathL2 (families s) ell)
      (phaseVariationPathL2 families θ ell 1 0) θ := by
  have h := hasDerivAt_phasePathL2 families θ ell 1 0
  have hfun : (fun s : ℝ => phasePathL2 (families (θ+s*1)) (ell+s*0)) =
      (fun s : ℝ => phasePathL2 (families (θ+s)) ell) := by
    funext s
    rw [mul_one, mul_zero, add_zero]
  rw [hfun] at h
  have h' := HasDerivAt.comp_const_add (-θ) θ (by simpa only [neg_add_cancel] using h)
  have hfun' : (fun s : ℝ => phasePathL2 (families (θ+(-θ+s))) ell) =
      (fun s : ℝ => phasePathL2 (families s) ell) := by
    funext s
    rw [show θ + (-θ + s) = s by ring]
  rw [hfun'] at h'
  exact h'

theorem continuous_phasePathL2_angle (ell : ℝ) :
    Continuous (fun θ => phasePathL2 (families θ) ell) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_phasePathL2_angle families ell θ).continuousAt

/-- A jointly measurable representative of the actual continuous unit path,
with a.e. equality for every deterministic initial angle separately. -/
theorem exists_initialAngleUnitPath (ell : ℝ) :
    ∃ G : ℝ × ContinuousPairPath → FlowContinuousPathLp.UnitPath, Measurable G ∧ ∀ θ,
      (fun w => G (θ,w)) =ᵐ[P] phaseUnitPath (families θ) ell := by
  obtain ⟨G, hG, he⟩ := exists_jointlyMeasurable_L2_representative
    (fun θ => phasePathL2 (families θ) ell) (continuous_phasePathL2_angle families ell)
  exact ⟨G, hG, fun θ => (he θ).trans (MemLp.coeFn_toLp (phaseUnitPath_memLp (families θ) ell))⟩

/-- A fixed jointly measurable actual unit-path representative. -/
def initialAngleUnitPath (ell : ℝ) : ℝ × ContinuousPairPath → FlowContinuousPathLp.UnitPath :=
  (exists_initialAngleUnitPath families ell).choose

theorem measurable_initialAngleUnitPath (ell : ℝ) : Measurable (initialAngleUnitPath families ell) :=
  (exists_initialAngleUnitPath families ell).choose_spec.1

theorem initialAngleUnitPath_ae_eq (ell θ : ℝ) :
    (fun w => initialAngleUnitPath families ell (θ,w)) =ᵐ[P] phaseUnitPath (families θ) ell :=
  (exists_initialAngleUnitPath families ell).choose_spec.2 θ

/-- Equality to the actual canonical phase holds on one event for all times
in the unit interval, for each initial angle. -/
theorem initialAngleUnitPath_ae_eq_phasePath (ell θ : ℝ) :
    ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) 1,
      initialAngleUnitPath families ell (θ,w) t = phasePath (families θ) ell t w := by
  filter_upwards [initialAngleUnitPath_ae_eq families ell θ,
    phaseUnitPath_ae_eq (families θ) ell] with w hw hpath
  intro t
  rw [hw]
  exact hpath t

/-- Every deterministic time section is jointly measurable in angle and the
canonical sample. This does not assert measurability for the raw prefix sigma algebra. -/
theorem measurable_initialAngleUnitPath_eval (ell : ℝ) (t : Icc (0 : ℝ≥0) 1) :
    Measurable (fun z => initialAngleUnitPath families ell z t) :=
  (ContinuousMap.evalCLM ℝ t).continuous.measurable.comp (measurable_initialAngleUnitPath families ell)

/-- Joint measurability also includes the time variable, by continuous
evaluation of continuous paths. -/
theorem measurable_initialAngleUnitPath_joint_eval (ell : ℝ) :
    Measurable (fun z : (ℝ × ContinuousPairPath) × Icc (0 : ℝ≥0) 1 =>
      initialAngleUnitPath families ell z.1 z.2) := by
  have he : Continuous (fun p : FlowContinuousPathLp.UnitPath × Icc (0 : ℝ≥0) 1 => p.1 p.2) :=
    continuous_eval
  exact he.measurable.comp (((measurable_initialAngleUnitPath families ell).comp measurable_fst).prodMk measurable_snd)

theorem initialAngleUnitPath_memLp (ell θ : ℝ) :
    MemLp (fun w => initialAngleUnitPath families ell (θ,w)) 2 P :=
  (phaseUnitPath_memLp (families θ) ell).ae_eq (initialAngleUnitPath_ae_eq families ell θ).symm

/-- The jointly measurable unit-path representative has the actual terminal
phase at time one. -/
theorem initialAngleUnitPath_terminal_ae_eq (ell θ : ℝ) :
    (fun w => initialAngleUnitPath families ell (θ,w) ⟨1, by simp⟩) =ᵐ[P]
      terminal (families θ) ell := by
  filter_upwards [initialAngleUnitPath_ae_eq_phasePath families ell θ] with w hw
  exact hw ⟨1, by simp⟩

/-- The already constructed Markov kernel is the law of this joint version. -/
theorem terminalAngleKernel_eq_map_initialAngleUnitPath (ell θ : ℝ) :
    terminalAngleKernel families ell θ =
      P.map (fun w => initialAngleUnitPath families ell (θ,w) ⟨1, by simp⟩) := by
  rw [terminalAngleKernel_eq_map]
  exact Measure.map_congr (initialAngleUnitPath_terminal_ae_eq families ell θ).symm

end SineBetaBKT.CanonicalPhaseFamily
