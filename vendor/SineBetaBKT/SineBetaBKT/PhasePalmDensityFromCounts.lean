module

public import SineBetaBKT.PhasePalmAngleLaw
public import SineBetaBKT.PhasePalmMarginalDifference
public import SineBetaBKT.PhaseEntranceInputs
public import SineBetaBKT.CorrelationDensity
public import SineBetaBKT.PhaseEntranceTightness

/-! From the checked phase equation and the terminal-angle count
representation to the pointwise continuous raw pair density. The physical
reduced-Palm intensity identification is kept as an interval-count input. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open SineBetaBKT.PhasePalmPrimitive SineBetaBKT.PhasePalmFourier
open SineBetaBKT.PhaseEntranceTightness

namespace SineBetaBKT.PhasePalmCount

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}

private def spectralClock (a z r : ℝ) : ℝ := z*Real.exp (a*(r-1)/2)
private def spectralSpeed (a z r : ℝ) : ℝ := a*z/2*Real.exp (a*(r-1)/2)

private theorem spectralClock_hasDerivAt (a z r : ℝ) :
    HasDerivAt (spectralClock a z) (spectralSpeed a z r) r := by
  unfold spectralClock spectralSpeed
  have h : HasDerivAt (fun u : ℝ => a*(u-1)/2) (a/2) r := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id r).sub_const 1).const_mul a).div_const 2
  convert h.exp.const_mul z using 1
  ring

private theorem spectralClock_pos {a z : ℝ} (hz : 0 < z) (r : ℝ) : 0 < spectralClock a z r :=
  mul_pos hz (Real.exp_pos _)

private theorem spectralSpeed_pos {a z : ℝ} (ha : 0 < a) (hz : 0 < z) (r : ℝ) :
    0 < spectralSpeed a z r := by
  unfold spectralSpeed
  positivity

private theorem spectralClock_strictMono {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    StrictMono (spectralClock a z) := by
  intro r t hrt
  unfold spectralClock
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hz
  linarith [mul_lt_mul_of_pos_left hrt ha]

private theorem subset_closure_rational_preimage {f : ℝ → ℝ} (hf : Continuous f)
    (hmono : StrictMono f) (a b : ℝ) :
    Ioo a b ⊆ closure (Ioo a b ∩ f ⁻¹' Set.range ((↑) : ℚ → ℝ)) := by
  intro t ht
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨l,u,⟨hlt,htu⟩,hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hU (Ioo_mem_nhds ht.1 ht.2))
  obtain ⟨q,hq⟩ := exists_rat_btwn (hmono (hlt.trans htu))
  have hq' : (q:ℝ) ∈ f '' Ioo l u := by
    rw [hf.continuousOn.image_Ioo_of_strictMonoOn (hlt.trans htu).le (hmono.strictMonoOn _)]
    exact hq
  obtain ⟨r,hr,hrq⟩ := hq'
  exact ⟨r,(hsub hr).1, (hsub hr).2, q,hrq.symm⟩

/-- The exact information from the bulk reduced Palm law, at the original
intensity `1/(2π)`, needed to identify the continuous pair density. -/
def HasRawPalmIntervalCounts (a : ℝ) (C : Ω × ℝ → Configuration)
    (ρ : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y, 0 < x → x ≤ y →
    (∫⁻ p, intervalCount x y (C p) ∂μ.prod (terminalAngleMeasure a)) =
      ENNReal.ofReal ((2*Real.pi)*∫ r in Ioc x y, rawPairDensity (2*Real.pi) ρ (0,r))

/-- The numerical count and its phase order are only needed at positive
rational interval endpoints. -/
def HasRationalTerminalPhaseOrder (phase : ℝ → Ω → ℝ) : Prop :=
  ∀ u v : ℚ, 0 < (u:ℝ) → u < v → ∀ᵐ w ∂μ, phase u w ≤ phase v w

def HasRawPalmRationalAngleCounts (a : ℝ) (phase : ℝ → Ω → ℝ)
    (ρ : ℝ × ℝ → ℝ) : Prop :=
  ∀ u v : ℚ, 0 < (u:ℝ) → u < v →
    (∫⁻ p, angleCount (2*Real.pi) (phase u p.1) (phase v p.1) p.2
      ∂μ.prod (terminalAngleMeasure a)) =
      ENNReal.ofReal ((2*Real.pi)*∫ r in Ioc (u:ℝ) (v:ℝ), rawPairDensity (2*Real.pi) ρ (0,r))

variable {a : ℝ} {ν : ℝ → Measure ℝ}
variable (S : ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a ν)

omit [IsProbabilityMeasure P] in
/-- Terminal and source time increments of the Palm primitive have the same
expectation along the spectral clock. Only the differences need moments. -/
private theorem spectral_primitive_expected_increment (ha : 0 < a) (hBC' : IndepFun
    (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    (z : ℝ) (hz : 0 < z) (t : ℝ≥0) (ht : t ≤ 1)
    (horder : ∀ᵐ w ∂μ, S.phase (spectralClock a z 0) 0 w ≤ S.phase (spectralClock a z t) 0 w) :
    Integrable (fun w => primitive a 0 (S.phase (spectralClock a z t) 0 w)-
      primitive a 0 (S.phase (spectralClock a z 0) 0 w)) μ ∧
    (∫ w, primitive a 0 (S.phase (spectralClock a z t) 0 w)-
      primitive a 0 (S.phase (spectralClock a z 0) 0 w) ∂μ) =
      ∫ r in Ioc (0:ℝ) (t:ℝ), spectralSpeed a z r*
        (∫ w, density a 0 (sourceWindow S.phase z r.toNNReal w) ∂μ) := by
  let F := S.future
  let Y := sourceWindow S.phase z
  have h := palm_expected_increment F.drivers (F.isBrownian (hB := hB) (hC := hC))
    F.filtration F.adapted F.increment (F.cross (hBC := hBC')) F.joint_increment
    a z Y (S.adapted_window z hz) (sourceWindow_continuous S.phase z (S.continuous_phase z hz))
    (S.equation z hz) ha t ht
  have hp := primitive_zero_continuous ha.le
  have hM (r : ℝ≥0) : Measurable (S.phase (spectralClock a z r) 0) :=
    S.measurable_phase _ (spectralClock_pos hz _) _
  have hY (r : ℝ≥0) : Measurable (Y r) := S.measurable_phase z hz _
  have hLaw (r : ℝ≥0) : μ.map (S.phase (spectralClock a z r) 0) = μ.map (Y r) := by
    have hf := S.scale_law (spectralClock a z r) (spectralClock_pos hz _) 0
    rw [mul_zero, zero_div, Real.exp_zero, mul_one] at hf
    rw [hf]
    exact (S.scale_law z hz ((r:ℝ)-1)).symm
  have hMap (r : ℝ≥0) :
      μ.map (fun w => primitive a 0 (S.phase (spectralClock a z r) 0 w)) =
        μ.map (fun w => primitive a 0 (Y r w)) := by
    change μ.map ((primitive a 0) ∘ S.phase (spectralClock a z r) 0) =
      μ.map ((primitive a 0) ∘ Y r)
    rw [← Measure.map_map hp.measurable (hM r), ← Measure.map_map hp.measurable (hY r), hLaw r]
  have hn := horder.mono fun _ hw => (primitive_mono ha.le) hw
  obtain ⟨hi,he⟩ := integrable_sub_of_same_marginal_laws (hp.measurable.comp (hM t))
    (hp.measurable.comp (hM 0)) (hp.measurable.comp (hY t)) (hp.measurable.comp (hY 0))
    (hMap t) (hMap 0) h.1 hn
  exact ⟨hi,he.trans h.2⟩

omit [IsProbabilityMeasure P] in
/-- Numerical Palm means at rational intervals determine the continuous
density via the stochastic primitive identity. No sample-level spectral
topology or configuration is needed for this receiving route. -/
theorem continuous_rawPairDensity_of_rational_angle_counts (ha : 0 < a)
    (hBC' : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {Q : Measure Configuration} {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint Q ρ)
    (horder : HasRationalTerminalPhaseOrder (μ := μ) (fun r => S.phase r 0))
    (hCounts : HasRawPalmRationalAngleCounts (μ := μ) a (fun r => S.phase r 0) ρ)
    {x : ℝ} (hx : 0 < x) :
    rawPairDensity (2*Real.pi) ρ (0,x) = ((2*Real.pi)^2)⁻¹ *
      (∫ θ, (1-Real.cos θ)^a/cosineMean a ∂ν x) := by
  -- Choose a rational left endpoint so the dense count identities
  -- cover a neighborhood of the desired positive separation.
  obtain ⟨q,hqL,hqR⟩ := exists_rat_btwn
    (mul_lt_of_lt_one_right hx (Real.exp_lt_one_iff.mpr (by linarith : -a/2 < 0)))
  have hq : 0 < (q:ℝ) := (mul_pos hx (Real.exp_pos _)).trans hqL
  let z := (q:ℝ)*Real.exp (a/2)
  have hz : 0 < z := mul_pos hq (Real.exp_pos _)
  let g := spectralClock a z
  let b := spectralSpeed a z
  have hgform (t : ℝ) : g t = (q:ℝ) * Real.exp (a*t/2) := by
    dsimp only [g,spectralClock,z]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hg0 : g 0 = q := by rw [hgform]; simp
  have hg1 : g 1 = z := by rw [hgform,mul_one]
  have hxG : x ∈ Ioo (g 0) (g 1) := by
    rw [hg0,hg1]
    refine ⟨hqR,?_⟩
    have hh := mul_lt_mul_of_pos_right hqL (Real.exp_pos (a/2))
    rwa [mul_assoc, ← Real.exp_add, show -a/2+a/2 = 0 by ring, Real.exp_zero, mul_one] at hh
  have hgC : Continuous g := by unfold g spectralClock; fun_prop
  have hgM : StrictMono g := spectralClock_strictMono ha hz
  have hxG' : x ∈ g '' Ioo (0:ℝ) 1 := by
    rw [hgC.continuousOn.image_Ioo_of_strictMonoOn zero_le_one (hgM.strictMonoOn _)]
    exact hxG
  obtain ⟨T,hT,hg⟩ := hxG'
  let L := 2*Real.pi
  let R := fun r : ℝ => rawPairDensity L ρ (0,r)
  have hR : Continuous R := (continuous_rawPairDensity L hρ.1).comp (continuous_const.prodMk continuous_id)
  have hRn (r : ℝ) : 0 ≤ R r := by
    unfold R rawPairDensity
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hρ.nonneg _)
  let Y := sourceWindow S.phase z
  let H := fun r : ℝ => b r * (∫ w, density a 0 (Y r.toNNReal w) ∂μ)
  have hH : Continuous H := by
    have hc := expected_test_continuous S.future.filtration Y (S.adapted_window z hz)
      (sourceWindow_continuous S.phase z (S.continuous_phase z hz)) (density a 0)
      (density_zero_continuous ha.le) ⟨3^a,Real.rpow_nonneg (by norm_num) _⟩
      (density_zero_bound ha.le)
    exact (by unfold b spectralSpeed; fun_prop : Continuous b).mul (hc.comp continuous_real_toNNReal)
  have hEq (t : ℝ≥0) (ht : t ≤ 1) (r : ℚ) (hr : g t = r) (hqr : q < r) :
      (L*∫ r in g 0..g t, R r) = (angleNormalizer a)⁻¹*(∫ r in (0:ℝ)..(t:ℝ), H r) := by
    have hpos : 0 < g 0 := spectralClock_pos hz _
    have hle : g 0 ≤ g t := hgM.monotone t.coe_nonneg
    have ho : ∀ᵐ w ∂μ, S.phase (g 0) 0 w ≤ S.phase (g t) 0 w := by
      simpa only [hg0,hr] using horder q r hq hqr
    obtain ⟨hi,he⟩ := spectral_primitive_expected_increment S ha hBC' z hz t ht ho
    have hn : 0 ≤ᵐ[μ] (fun w => primitive a 0 (S.phase (g t) 0 w)-
        primitive a 0 (S.phase (g 0) 0 w)) :=
      ho.mono fun _ hw => sub_nonneg.mpr ((primitive_mono ha.le) hw)
    have hcount := lintegral_angleCount_of_phase_endpoints ha
      (S.measurable_phase _ hpos 0) (S.measurable_phase _ (hpos.trans_le hle) 0) ho
    have hmean :
        (∫⁻ p, angleCount L (S.phase (g 0) 0 p.1) (S.phase (g t) 0 p.1) p.2
          ∂μ.prod (terminalAngleMeasure a)) =
          ENNReal.ofReal (L*∫ r in Ioc (g 0) (g t), R r) := by
      simpa only [hg0,hr] using hCounts q r hq hqr
    rw [hmean, ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (hn.mono fun w hw => div_nonneg hw (angleNormalizer_pos ha).le), integral_div, he] at hcount
    change ENNReal.ofReal (L*∫ r in Ioc (g 0) (g t), R r) =
      ENNReal.ofReal ((∫ r in Ioc (0:ℝ) (t:ℝ), H r)/angleNormalizer a) at hcount
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le t.coe_nonneg]
    rw [div_eq_inv_mul] at hcount
    have hnL : 0 ≤ L*∫ r in Ioc (g 0) (g t), R r :=
      mul_nonneg Real.two_pi_pos.le (integral_nonneg hRn)
    have hnR : 0 ≤ (angleNormalizer a)⁻¹ * (∫ r in Ioc (0:ℝ) (t:ℝ), H r) := by
      change 0 ≤ (angleNormalizer a)⁻¹ *
        (∫ r in Ioc (0:ℝ) (t:ℝ), spectralSpeed a z r *
          (∫ w, density a 0 (sourceWindow S.phase z r.toNNReal w) ∂μ))
      rw [← he]
      exact mul_nonneg (inv_nonneg.mpr (angleNormalizer_pos ha).le) (integral_nonneg_of_ae hn)
    simpa only [ENNReal.toReal_ofReal hnL, ENNReal.toReal_ofReal hnR] using
      congrArg ENNReal.toReal hcount
  let F₁ := fun t : ℝ => L*∫ r in g 0..g t, R r
  let F₂ := fun t : ℝ => (angleNormalizer a)⁻¹*∫ r in (0:ℝ)..t, H r
  have hc₁ : Continuous F₁ := by
    apply Continuous.const_mul
    exact (intervalIntegral.continuous_primitive (fun u v => hR.intervalIntegrable u v) (g 0)).comp hgC
  have hc₂ : Continuous F₂ :=
    (intervalIntegral.continuous_primitive (fun u v => hH.intervalIntegrable u v) 0).const_mul _
  have hEq' : Set.EqOn F₁ F₂ (Ioo (0:ℝ) 1) := by
    apply Set.EqOn.of_subset_closure (s := Ioo (0:ℝ) 1 ∩ g ⁻¹' Set.range ((↑) : ℚ → ℝ)) _
      hc₁.continuousOn hc₂.continuousOn inter_subset_left
      (subset_closure_rational_preimage hgC hgM 0 1)
    rintro t ⟨ht, r,hr⟩
    have hqr : q < r := by
      apply (Rat.cast_lt (K := ℝ)).mp
      rw [hr, ← hg0]
      exact hgM ht.1
    have hv : (t.toNNReal:ℝ) = t := Real.coe_toNNReal _ ht.1.le
    have h1 : t.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr ht.2.le
    simpa only [F₁,F₂,hv] using hEq t.toNNReal h1 r (by simpa only [hv] using hr.symm) hqr
  have hDerL : HasDerivAt (fun t : ℝ => L*∫ r in g 0..g t, R r) (L*(R (g T)*b T)) T :=
    (((hR.integral_hasStrictDerivAt (g 0) (g T)).hasDerivAt).comp T
      (spectralClock_hasDerivAt a z T)).const_mul L
  have hDerR : HasDerivAt (fun t : ℝ => (angleNormalizer a)⁻¹*(∫ r in (0:ℝ)..t, H r))
      ((angleNormalizer a)⁻¹*H T) T :=
    (hH.integral_hasStrictDerivAt 0 T).hasDerivAt.const_mul _
  have hEvent : (fun t : ℝ => L*∫ r in g 0..g t, R r) =ᶠ[𝓝 T]
      (fun t : ℝ => (angleNormalizer a)⁻¹*∫ r in (0:ℝ)..t, H r) :=
    hEq'.eventuallyEq_of_mem (Ioo_mem_nhds hT.1 hT.2)
  have hD := hDerL.unique (hDerR.congr_of_eventuallyEq hEvent)
  have hb : b T ≠ 0 := (spectralSpeed_pos ha hz T).ne'
  have hμ : μ.map (Y T.toNNReal) = ν x := by
    have hl : μ.map (Y T.toNNReal) = ν (g (T.toNNReal:ℝ)) :=
      S.scale_law z hz ((T.toNNReal:ℝ)-1)
    simpa only [Real.coe_toNNReal _ hT.1.le, hg] using hl
  have hYm : Measurable (Y T.toNNReal) := S.measurable_phase z hz _
  have hMean : (∫ w, density a 0 (Y T.toNNReal w) ∂μ) = ∫ θ, density a 0 θ ∂ν x := by
    rw [← hμ, integral_map hYm.aemeasurable (density_zero_continuous ha.le).aestronglyMeasurable]
  have he : L*R x = (angleNormalizer a)⁻¹ * ∫ θ, density a 0 θ ∂ν x := by
    have hd : L*(R x*b T) = (angleNormalizer a)⁻¹*(b T*∫ θ, density a 0 θ ∂ν x) := by
      simpa only [hg,H,hMean] using hD
    apply mul_right_cancel₀ hb
    linear_combination hd
  have hL : L ≠ 0 := Real.two_pi_pos.ne'
  have hM : cosineMean a ≠ 0 := (cosineMean_pos ha).ne'
  rw [show rawPairDensity (2*Real.pi) ρ (0,x) = R x from rfl]
  rw [← show L = 2*Real.pi from rfl]
  have hInt : (∫ θ, (1-Real.cos θ)^a/cosineMean a ∂ν x) =
      (∫ θ, density a 0 θ ∂ν x)/cosineMean a := by
    simp [density, base, integral_div]
  rw [hInt]
  unfold angleNormalizer at he
  change L*R x = (L*cosineMean a)⁻¹ * ∫ θ, density a 0 θ ∂ν x at he
  field_simp [hL,hM] at he ⊢
  linear_combination he

omit [IsProbabilityMeasure P] in
/-- The configuration form of the Palm receiver yields the same numerical
rational interval identities by counting actual level crossings. -/
theorem continuous_rawPairDensity_of_phase_counts (ha : 0 < a)
    (hBC' : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {Q : Measure Configuration} {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint Q ρ)
    (C : Ω × ℝ → Configuration)
    (hphase : ∀ x y, 0 < x → x ≤ y → ∀ᵐ w ∂μ,
      ContinuousOn (fun r => S.phase r 0 w) (Icc x y) ∧
      StrictMonoOn (fun r => S.phase r 0 w) (Icc x y))
    (hC : ∀ᵐ p ∂μ.prod (terminalAngleMeasure a),
      (C p).val = {r | ∃ k : ℤ, p.2+(k:ℝ)*(2*Real.pi) = S.phase r 0 p.1})
    (hCounts : HasRawPalmIntervalCounts (μ := μ) a C ρ) {x : ℝ} (hx : 0 < x) :
    rawPairDensity (2*Real.pi) ρ (0,x) = ((2*Real.pi)^2)⁻¹ *
      (∫ θ, (1-Real.cos θ)^a/cosineMean a ∂ν x) := by
  let _ := terminalAngleMeasure_isProbability ha
  refine continuous_rawPairDensity_of_rational_angle_counts S ha hBC' hρ ?_ ?_ hx
  · intro u v hu huv
    have hle : (u:ℝ) ≤ v := Rat.cast_le.mpr huv.le
    exact (hphase u v hu hle).mono
      (fun _ h => h.2.monotoneOn ⟨le_rfl,hle⟩ ⟨hle,le_rfl⟩ hle)
  · intro u v hu huv
    have hle : (u:ℝ) ≤ v := Rat.cast_le.mpr huv.le
    rw [← hCounts u v hu hle]
    apply lintegral_congr_ae
    have hLift := (measurePreserving_fst (μ := μ)
      (ν := terminalAngleMeasure a)).quasiMeasurePreserving.ae (hphase u v hu hle)
    filter_upwards [hC,hLift] with p hp h
    exact (count_eq_angleCount Real.two_pi_pos _ hle h.1 h.2 _ hp).symm

end SineBetaBKT.PhasePalmCount
