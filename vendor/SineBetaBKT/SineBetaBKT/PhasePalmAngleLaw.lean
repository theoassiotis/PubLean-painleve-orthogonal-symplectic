module

public import SineBetaBKT.PhasePalmCount
public import SineBetaBKT.PhasePalmFourier

/-! The normalized terminal-angle law and the average number of crossings
on a spectral interval. At this point the identification of the physical
reduced Palm process is a separate input. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set MeasureTheory
open scoped ENNReal
open SineBetaBKT.PhasePalmPrimitive SineBetaBKT.PhasePalmFourier

namespace SineBetaBKT.PhasePalmCount

/-- The area of the unnormalized angular weight over a period. -/
def angleNormalizer (a : ℝ) : ℝ := (2*Real.pi)*cosineMean a

theorem angleNormalizer_pos {a : ℝ} (ha : 0 < a) : 0 < angleNormalizer a :=
  mul_pos Real.two_pi_pos (cosineMean_pos ha)

/-- The real-tilt terminal law, written as the normalized periodic weight
on one copy of the angle interval. -/
def terminalAngleMeasure (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ico 0 (2*Real.pi))).withDensity
    (fun θ => ENNReal.ofReal (density a 0 θ / angleNormalizer a))

private theorem density_nonneg (a θ : ℝ) : 0 ≤ density a 0 θ := by
  exact Real.rpow_nonneg (by simpa only [base, add_zero, sub_nonneg] using Real.cos_le_one θ) _

private theorem normalized_angle_density_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (fun θ => density a 0 θ / angleNormalizer a) :=
  (density_zero_continuous ha.le).div_const _

private theorem integral_angleWeight (a : ℝ) :
    (∫ θ in Ico (0:ℝ) (2*Real.pi), density a 0 θ) = angleNormalizer a := by
  rw [integral_Ico_eq_integral_Ioc]
  unfold angleNormalizer cosineMean density base
  simp only [add_zero, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

theorem terminalAngleMeasure_isProbability {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (terminalAngleMeasure a) := by
  let L := 2*Real.pi
  let g := fun θ => density a 0 θ / angleNormalizer a
  have hL : 0 < L := Real.two_pi_pos
  have hi : IntegrableOn g (Ico 0 L) := (normalized_angle_density_continuous ha).integrableOn_Icc.mono_set
    Ico_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ico 0 L)] g :=
    ae_of_all _ fun θ => div_nonneg (density_nonneg a θ) (angleNormalizer_pos ha).le
  refine ⟨?_⟩
  change ((volume.restrict (Ico 0 L)).withDensity (fun θ => ENNReal.ofReal (g θ))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  change ENNReal.ofReal (∫ θ in Ico (0:ℝ) L, density a 0 θ / angleNormalizer a) = 1
  rw [integral_div, integral_angleWeight, div_self (angleNormalizer_pos ha).ne', ENNReal.ofReal_one]

/-- A probability law given by any nonnegative constant multiple of the
same angular weight must be the normalized terminal law. -/
theorem terminalAngleMeasure_eq_of_proportional {a : ℝ} (ha : 0 < a)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 ≤ b)
    (hν : ν = (volume.restrict (Ico 0 (2*Real.pi))).withDensity
      (fun θ => ENNReal.ofReal (b*density a 0 θ))) : ν = terminalAngleMeasure a := by
  have hi : IntegrableOn (fun θ => b*density a 0 θ) (Ico 0 (2*Real.pi)) :=
    (((density_zero_continuous ha.le).const_mul b).integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ico 0 (2*Real.pi))] (fun θ => b*density a 0 θ) :=
    ae_of_all _ fun θ => mul_nonneg hb (density_nonneg a θ)
  have hmass : ν univ = ENNReal.ofReal (b*angleNormalizer a) := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul, integral_angleWeight]
  have he : b*angleNormalizer a = 1 := by
    have hr := congrArg ENNReal.toReal hmass
    simpa only [measure_univ, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (mul_nonneg hb (angleNormalizer_pos ha).le)] using hr.symm
  have hρ (θ : ℝ) : b*density a 0 θ = density a 0 θ/angleNormalizer a := by
    apply (eq_div_iff (angleNormalizer_pos ha).ne').2
    linear_combination density a 0 θ * he
  rw [hν,terminalAngleMeasure]
  simp only [hρ]

/-- Averaging a deterministic angle lattice count gives the difference
of the exact stochastic Palm primitive divided by its period mass. -/
theorem lintegral_terminalAngle_count {a : ℝ} (ha : 0 < a) {u v : ℝ} (huv : u ≤ v) :
    (∫⁻ θ, angleCount (2*Real.pi) u v θ ∂terminalAngleMeasure a) =
      ENNReal.ofReal ((primitive a 0 v-primitive a 0 u) / angleNormalizer a) := by
  let f := fun θ => density a 0 θ / angleNormalizer a
  have hc : Continuous f := normalized_angle_density_continuous ha
  have hm : Measurable (ENNReal.ofReal ∘ f) := hc.measurable.ennreal_ofReal
  have hp : Function.Periodic (ENNReal.ofReal ∘ f) (2*Real.pi) := by
    intro θ
    dsimp only [f, Function.comp_apply]
    rw [density_periodic a 0 θ]
  have hCount := measurable_angleCount_of_endpoints (Ω := ℝ) (u := fun _ => u) (v := fun _ => v)
    (θ := id) measurable_const measurable_const measurable_id (2*Real.pi)
  change Measurable (angleCount (2*Real.pi) u v) at hCount
  change (∫⁻ θ, angleCount (2*Real.pi) u v θ ∂(volume.restrict (Ico 0 (2*Real.pi))).withDensity
    (ENNReal.ofReal ∘ f)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hCount]
  change (∫⁻ θ in Ico (0:ℝ) (2*Real.pi), (ENNReal.ofReal ∘ f) θ * angleCount (2*Real.pi) u v θ) = _
  rw [lintegral_angleCount Real.two_pi_pos (ENNReal.ofReal ∘ f) hm hp u v]
  have hi : IntegrableOn f (Ioc u v) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc u v)] f :=
    ae_of_all _ fun θ => div_nonneg (density_nonneg a θ) (angleNormalizer_pos ha).le
  change (∫⁻ r in Ioc u v, ENNReal.ofReal (f r)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  unfold f
  rw [integral_div, ← intervalIntegral.integral_of_le huv]
  have hc' := density_zero_continuous ha.le
  rw [← intervalIntegral.integral_interval_sub_left (hc'.intervalIntegrable 0 v)
    (hc'.intervalIntegrable 0 u)]
  rfl

def intervalCount (x y : ℝ) (c : Configuration) : ℝ≥0∞ :=
  ((c.val ∩ Ioc x y).ncard : ℝ≥0∞)

/-- The numerical lattice count under an independent angle has the same
mean as the normalized primitive increment, using only endpoint order. -/
theorem lintegral_angleCount_of_phase_endpoints
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (horder : ∀ᵐ w ∂μ, X w ≤ Y w) :
    (∫⁻ p : Ω × ℝ, angleCount (2*Real.pi) (X p.1) (Y p.1) p.2
      ∂μ.prod (terminalAngleMeasure a)) =
      ∫⁻ w, ENNReal.ofReal ((primitive a 0 (Y w)-primitive a 0 (X w)) /
        angleNormalizer a) ∂μ := by
  let _ := terminalAngleMeasure_isProbability ha
  let G := fun p : Ω × ℝ => angleCount (2*Real.pi) (X p.1) (Y p.1) p.2
  have hG : Measurable G := measurable_angleCount_of_endpoints (hX.comp measurable_fst)
    (hY.comp measurable_fst) measurable_snd _
  rw [lintegral_prod G hG.aemeasurable]
  apply lintegral_congr_ae
  exact horder.mono fun _ h => lintegral_terminalAngle_count ha h

/-- The mean count under an independent angle equals the normalized
primitive increment averaged over the terminal phase. -/
theorem lintegral_intervalCount_of_phaseRepresentation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (phase : ℝ → Ω → ℝ) {x y : ℝ} (hxy : x ≤ y)
    (hmx : Measurable (phase x)) (hmy : Measurable (phase y))
    (hphase : ∀ᵐ w ∂μ, ContinuousOn (fun r => phase r w) (Icc x y) ∧
      StrictMonoOn (fun r => phase r w) (Icc x y))
    (C : Ω × ℝ → Configuration)
    (hC : ∀ᵐ p ∂μ.prod (terminalAngleMeasure a),
      (C p).val = {r | ∃ k : ℤ, p.2+(k:ℝ)*(2*Real.pi) = phase r p.1}) :
    (∫⁻ p, intervalCount x y (C p) ∂μ.prod (terminalAngleMeasure a)) =
      ∫⁻ w, ENNReal.ofReal ((primitive a 0 (phase y w)-primitive a 0 (phase x w)) /
        angleNormalizer a) ∂μ := by
  let _ := terminalAngleMeasure_isProbability ha
  let G := fun p : Ω × ℝ => angleCount (2*Real.pi) (phase x p.1) (phase y p.1) p.2
  have hLift := (measurePreserving_fst (μ := μ) (ν := terminalAngleMeasure a)).quasiMeasurePreserving.ae hphase
  calc
    _ = ∫⁻ p, G p ∂μ.prod (terminalAngleMeasure a) := by
      apply lintegral_congr_ae
      filter_upwards [hC, hLift] with p hc hg
      exact count_eq_angleCount Real.two_pi_pos _ hxy hg.1 hg.2 _ hc
    _ = _ := lintegral_angleCount_of_phase_endpoints ha hmx hmy
      (hphase.mono fun _ h => h.2.monotoneOn ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy)

end SineBetaBKT.PhasePalmCount
