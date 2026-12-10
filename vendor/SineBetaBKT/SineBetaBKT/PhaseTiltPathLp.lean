module

public import SineBetaBKT.PhaseTiltJetMoments
public import SineBetaBKT.PhaseJetPathCalculus

/-! Step 2 in the actual sup-norm path spaces of the paper. The moment
induction on any bounded tilt interval supplies the sectional caps for
the sample FTC and the Cameron--Martin pullback. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift
open SineBetaBKT.ItoParameterDifferentiation SineBetaBKT.PhaseSampleJets
open SineBetaBKT.PhaseHigherVariation SineBetaBKT.VariationalUniformFamily
open SineBetaBKT.PhaseJetPathCalculus

namespace SineBetaBKT.PhaseJetPathCalculus

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {P : Measure Ω}

/-- A real moment cap on a nonnegative envelope gives the corresponding
sectional `eLpNorm` cap. -/
theorem eLpNorm_le_of_real_envelope (p : ℝ≥0) (hp : p ≠ 0)
    (X : Ω → E) (hX : AEStronglyMeasurable X P)
    (V : Ω → ℝ) (hV : Measurable V) (hV₀ : ∀ w, 0 ≤ V w)
    (hVi : Integrable (fun w => V w ^ (p : ℝ)) P) (C : ℝ)
    (hVC : (∫ w, V w ^ (p : ℝ) ∂P) ≤ C)
    (hbound : ∀ᵐ w ∂P, ‖X w‖ ≤ V w) :
    eLpNorm X p P ≤ ENNReal.ofReal (C ^ (p : ℝ)⁻¹) := by
  have hVm : MemLp V p P := by
    apply (integrable_norm_rpow_iff hV.aestronglyMeasurable (by exact_mod_cast hp) ENNReal.coe_ne_top).mp
    convert hVi using 1
    funext w
    simp only [ENNReal.coe_toReal, Real.norm_of_nonneg (hV₀ w)]
  apply (eLpNorm_mono_ae_real hX hbound).trans
  rw [← ENNReal.ofReal_toReal hVm.eLpNorm_ne_top, toReal_eLpNorm,
    lpNorm_nnreal_eq_integral_norm_rpow hp hV.aestronglyMeasurable]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ?_ ?_ (inv_nonneg.mpr p.property))
  · exact integral_nonneg (fun w => Real.rpow_nonneg (norm_nonneg _) _)
  · simpa only [Real.norm_of_nonneg (hV₀ _)] using hVC

end SineBetaBKT.PhaseJetPathCalculus

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x θ : ℝ} (fam : Family P hB hC hBC a x θ)

local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "bind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The centered order-zero phase has uniform sup-norm moments on compact
tilt boxes for each fixed forcing and initial angle. -/
theorem centered_phasePath_real_envelopes
    (hS : HasSmoothSampleParameters P (phasePath fam))
    (R : ℝ) (hR : 0 ≤ R) (T : ℝ≥0) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : Icc (-R) R, ∃ V : ContinuousPairPath → ℝ,
      Measurable V ∧ (∀ w, 0 ≤ V w) ∧ Integrable (fun w => V w ^ r) P ∧
      (∫ w, V w ^ r ∂P) ≤ C ∧
      (∀ᵐ w ∂P, ∀ t, t ≤ T → ‖phasePath fam l t w - θ‖ ≤ V w) := by
  let S₀ := fun l : Icc (-R) R => tiltJetData fam hS 0 l.val
  let S : Icc (-R) R → ScalarData P ℱ := fun l =>
    { S₀ l with
      state := fun t w => (S₀ l).state t w - θ
      state_adapted := fun t => ((S₀ l).state_adapted t).sub stronglyMeasurable_const
      state_continuous := (S₀ l).state_continuous.mono fun _ h => h.sub continuous_const }
  have hEq (l : Icc (-R) R) : ScalarData.SatisfiesEquation continuousDrivers b ba bind (S l) := by
    filter_upwards [tiltJetData_equation fam hS 0 l.val] with w hw
    intro t
    have h := hw t
    change phasePath fam l t w - θ - (phasePath fam l 0 w - θ) -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), (S₀ l).drift r.toNNReal w) =
      ∑ j, (S₀ l).ito continuousDrivers b ba bind j t w
    change phasePath fam l t w - phasePath fam l 0 w -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), (S₀ l).drift r.toNNReal w) =
      ∑ j, (S₀ l).ito continuousDrivers b ba bind j t w at h
    convert h using 1
    ring
  have h0 (l : Icc (-R) R) : (S l).state 0 =ᵐ[P] 0 := by
    filter_upwards [fam.initial l.val] with w hw
    have h := congrFun hw 0
    simpa [S, S₀, tiltJetData, parameterJets, phasePath, initial] using sub_eq_zero.mpr h
  let F : ℝ := driftBound a x R
  have hD (l : Icc (-R) R) : ∀ᵐ w ∂P, ∀ t, ‖(S l).drift t w‖ ≤ 0 * ‖(S l).state t w‖ + ‖F‖ := by
    refine Eventually.of_forall fun w t => ?_
    let z : State := ![phasePath fam l t w, (t : ℝ)]
    have he : (S l).drift t w = drift a x l z 0 := by
      simp [S, S₀, tiltJetData, parameterJets, z, driftJet, sinJet, cosJet, noiseJet, drift]
    rw [he, zero_mul, zero_add, Real.norm_of_nonneg (driftBound a x R).coe_nonneg]
    apply (norm_drift_le a x l z 0).trans
    change forcingBound a x + |a| + 2 * |l.val| + 1 ≤ forcingBound a x + |a| + 2 * |R| + 1
    rw [abs_of_nonneg hR]
    gcongr
    exact abs_le.mpr l.property
  have hK (l : Icc (-R) R) (j : Fin 2) :
      ∀ᵐ w ∂P, ∀ t, ‖(S l).noise j t w‖ ≤ 0 * ‖(S l).state t w‖ + ‖(2 : ℝ)‖ := by
    refine Eventually.of_forall fun w t => ?_
    let z : State := ![phasePath fam l t w, (t : ℝ)]
    have he : (S l).noise j t w = diffusion z 0 j := by
      simp [S, S₀, tiltJetData, parameterJets, z, noiseJet, sinJet, cosJet, diffusion]
    rw [he, zero_mul, zero_add, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact norm_diffusion_le z 0 j
  exact scalar_uniform_real_path_envelopes continuousDrivers b ℱ ba bind
    (drivers_cross_increment_indep hBC)
    (drivers_joint_increment_indep hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC)
    S hEq h0 (fun _ _ _ => F) (fun _ _ _ _ => 2) (fun _ _ _ => stronglyMeasurable_const)
    (UniformTimeSectionMoments.const F) (UniformTimeSectionMoments.const 2)
    0 le_rfl hD hK T r hr

end SineBetaBKT.CanonicalPhaseFamily

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable (families : ∀ a x θ : ℝ, Family P hB hC hBC a x θ)
variable {a x θ : ℝ} (hx : 1 ≤ x) (hS : HasSmoothCanonicalTilt families a)

local notation "α" => phasePath (families a x θ)
local notation "U" => parameterJets α

include hx hS

set_option maxHeartbeats 1200000 in
/-- Uniform sectional `Lp` bounds on a compact tilt box, using one common
sample version of the continuous paths. -/
theorem eLpNorm_unitPathJets_bounded (J : ℕ → ℝ → ContinuousPairPath → FlowContinuousPathLp.UnitPath)
    (hJm : ∀ n l, Measurable (J n l))
    (hJ : ∀ᵐ w ∂P, ∀ n l t, J n l w t = U n l t.val w)
    (n : ℕ) (R : ℝ) (hR : 0 ≤ R) (r : ℝ≥0) (hr : 1 ≤ (r : ℝ≥0∞)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ l ∈ Icc (-R) R, eLpNorm (J n l) r P ≤ C := by
  have hr0 : r ≠ 0 := by
    intro he
    simp [he] at hr
  cases n with
  | zero =>
    let k : FlowContinuousPathLp.UnitPath := ContinuousMap.const _ θ
    let K : ContinuousPairPath → FlowContinuousPathLp.UnitPath := fun _ => k
    have hK : MemLp K r P := memLp_const k
    obtain ⟨C, _, hC⟩ := centered_phasePath_real_envelopes (families a x θ)
      (hS x hx θ) R hR 1 (r : ℝ) r.property
    refine ⟨ENNReal.ofReal (C ^ (r : ℝ)⁻¹) + eLpNorm K r P,
      ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hK.eLpNorm_ne_top⟩, ?_⟩
    intro l hl
    obtain ⟨V, hVm, hV₀, hVi, hVC, hbound⟩ := hC ⟨l, hl⟩
    have hdom : ∀ᵐ w ∂P, ‖(J 0 l - K) w‖ ≤ V w := by
      filter_upwards [hJ, hbound] with w hw hv
      apply (ContinuousMap.norm_le _ (hV₀ w)).2
      intro t
      change ‖J 0 l w t - θ‖ ≤ V w
      rw [hw 0 l t]
      exact hv t.val t.property.2
    have hM : AEStronglyMeasurable (J 0 l - K) P := ((hJm 0 l).sub measurable_const).aestronglyMeasurable
    have hcap := eLpNorm_le_of_real_envelope r hr0 _ hM V hVm hV₀ hVi C hVC hdom
    calc
      eLpNorm (J 0 l) r P = eLpNorm ((J 0 l - K) + K) r P := by rw [sub_add_cancel]
      _ ≤ eLpNorm (J 0 l - K) r P + eLpNorm K r P := eLpNorm_add_le (f := J 0 l - K) (g := K) hr
      _ ≤ _ := add_le_add_left hcap _
  | succ n =>
    obtain ⟨C, _, hC⟩ :=
      (tiltJet_uniform_moments_on_box families a hS R hR n).2 1 (r : ℝ) r.property
    refine ⟨ENNReal.ofReal (C ^ (r : ℝ)⁻¹), ENNReal.ofReal_ne_top, fun l hl => ?_⟩
    let q : PhaseParameterBox R := (⟨x, hx⟩, θ, ⟨l, hl⟩)
    obtain ⟨V, hVm, hV₀, hVi, hVC, hbound⟩ := hC q
    apply eLpNorm_le_of_real_envelope r hr0 _ (hJm (n+1) l).aestronglyMeasurable
      V hVm hV₀ hVi C hVC
    filter_upwards [hJ, hbound] with w hw hv
    apply (ContinuousMap.norm_le _ (hV₀ w)).2
    intro t
    rw [hw (n+1) l t]
    exact hv t.val t.property.2

set_option maxHeartbeats 1200000 in
/-- The sample tilt derivatives of every order give actual derivatives in
`L^r(C([-1,0]))`. The continuous-path classes use the same canonical
phase and agree on a simultaneous-in-tilt event with the sample jets. -/
theorem exists_tiltJetPathLp_derivatives (r : ℝ≥0) [Fact (1 ≤ (r : ℝ≥0∞))] :
    ∃ J : ℕ → ℝ → ContinuousPairPath → FlowContinuousPathLp.UnitPath,
      (∀ n l, Measurable (J n l)) ∧
      (∀ᵐ w ∂P, ∀ n l t, J n l w t = U n l t.val w) ∧
      ∃ hM : ∀ n l, MemLp (J n l) r P,
        ∀ n l, HasDerivAt (fun s => (hM n s).toLp (J n s))
          ((hM (n+1) l).toLp (J (n+1) l)) l := by
  have hmeas (n : ℕ) (l : ℝ) (t : ℝ≥0) : Measurable (U n l t) :=
    ((parameterJets_adapted α continuousPathFiltration
      (phasePath_adapted (families a x θ)) n l t).mono (continuousPathFiltration.le t)).measurable
  obtain ⟨J, hJm, hJ, hJd, hJc⟩ := exists_smoothUnitPathJets α hmeas (hS x hx θ)
  have hr : 1 ≤ (r : ℝ≥0∞) := Fact.out
  have hr₂ : 1 ≤ ((2*r : ℝ≥0) : ℝ≥0∞) := hr.trans (by
    simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using
      (le_mul_of_one_le_left (show (0 : ℝ≥0∞) ≤ r from zero_le) (by norm_num : (1 : ℝ≥0∞) ≤ 2)))
  have hbox (l : ℝ) : l ∈ Ioo (-(|l|+1)) (|l|+1) :=
    ⟨by linarith [neg_abs_le l], by linarith [le_abs_self l]⟩
  have hM (n : ℕ) (l : ℝ) : MemLp (J n l) r P := by
    obtain ⟨C, hC, hb⟩ := eLpNorm_unitPathJets_bounded families hx hS J hJm hJ n (|l|+1)
      (by positivity) r hr
    exact (hb l ⟨(hbox l).1.le, (hbox l).2.le⟩).trans_lt (lt_top_iff_ne_top.mpr hC)
  refine ⟨J, hJm, hJ, hM, fun n l => ?_⟩
  obtain ⟨C, hC, hb⟩ := eLpNorm_unitPathJets_bounded families hx hS J hJm hJ
    (n+1) (|l|+1) (by positivity) (2*r) hr₂
  have hl : ∀ᶠ s in 𝓝 l, eLpNorm (J (n+1) s) (2*r : ℝ≥0) P ≤ C :=
    (show ∀ᶠ s in 𝓝 l, s ∈ Ioo (-(|l|+1)) (|l|+1) from
      isOpen_Ioo.mem_nhds (hbox l)).mono fun s (hs : s ∈ Ioo _ _) => hb s ⟨hs.1.le, hs.2.le⟩
  obtain ⟨_, hDeriv⟩ := FlowLpFTC.hasDerivAt_toLp_of_samplewise_C1_two_mul r
    (J n) (J (n+1)) l (hM n) (hJm (n+1))
    (hJd.mono fun _ hw => hw n) (hJc.mono fun _ hw => hw (n+1)) C hC hl
  exact hDeriv

end SineBetaBKT.CanonicalPhaseFamily
