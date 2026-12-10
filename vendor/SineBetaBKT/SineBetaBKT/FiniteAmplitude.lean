module

public import SineBetaBKT.WeightedCorrection
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integral construction of the finite amplitudes in Section 4, including the oscillatory
integration by parts in equation (37). -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped Topology

namespace SineBetaBKT.Fourier

theorem timePower_sub_one (p : ℂ) {x : ℝ} (hx : 0 < x) :
    timePower (p - 1) x = timePower p x * (x : ℂ)⁻¹ := by
  have hexp : Complex.exp (Real.log x : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hx]
  rw [timePower, sub_mul, Complex.exp_sub, one_mul, hexp, timePower, div_eq_mul_inv]

theorem weightedIntegratingFactor_sub_one (p : ℂ) {x : ℝ} (hx : 0 < x) :
    weightedIntegratingFactor (p - 1) x = weightedIntegratingFactor p x * (x : ℂ)⁻¹ := by
  simp only [weightedIntegratingFactor, timePower_sub_one p hx, mul_assoc]

theorem continuousOn_weightedIntegratingFactor (p : ℂ) :
    ContinuousOn (weightedIntegratingFactor p) (Ioi 0) :=
  fun _ hx => (hasDerivAt_weightedIntegratingFactor p hx).continuousAt.continuousWithinAt

/-- One integration by parts: the oscillatory derivative leaves a term one power smaller. -/
theorem hasDerivAt_oscillatory_primitive (q : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Complex.I * weightedIntegratingFactor q t)
      (weightedIntegratingFactor q x + Complex.I * q * weightedIntegratingFactor (q - 1) x) x := by
  convert (hasDerivAt_weightedIntegratingFactor q hx).const_mul Complex.I using 1
  rw [weightedIntegratingFactor_sub_one q hx]
  linear_combination (weightedIntegratingFactor q x) * Complex.I_sq

/-- The regularized value of the oscillatory integral. Its remaining integral is absolutely
convergent whenever `re q < 0`. -/
noncomputable def oscillatoryIntegral (q : ℂ) : ℂ :=
  -(Complex.I * weightedIntegratingFactor q 1) - Complex.I * q *
    ∫ t in Ioi (1 : ℝ), weightedIntegratingFactor (q - 1) t

theorem integrableOn_weightedIntegratingFactor {q : ℂ} (hq : q.re < -1) :
    IntegrableOn (weightedIntegratingFactor q) (Ioi (1 : ℝ)) := by
  apply (integrableOn_Ioi_rpow_of_lt hq zero_lt_one).mono'
    (((continuousOn_weightedIntegratingFactor q).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_weightedIntegratingFactor q (by have h : 1 < t := ht; linarith : 0 < t)]

/-- Exact finite-interval integration by parts, with the source oscillatory sign. -/
theorem integral_weightedIntegratingFactor_eq (q : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    (∫ t in (1 : ℝ)..x, weightedIntegratingFactor q t) =
      Complex.I * weightedIntegratingFactor q x - Complex.I * weightedIntegratingFactor q 1 -
        Complex.I * q * ∫ t in (1 : ℝ)..x, weightedIntegratingFactor (q - 1) t := by
  have hcont (p : ℂ) : ContinuousOn (weightedIntegratingFactor p) (Icc 1 x) :=
    (continuousOn_weightedIntegratingFactor p).mono (fun t ht => by
      change 0 < t
      have h : 1 ≤ t := ht.1
      linarith)
  have hi := (hcont q).intervalIntegrable_of_Icc (μ := volume) hx
  have hi' := (hcont (q - 1)).intervalIntegrable_of_Icc (μ := volume) hx
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Complex.I * weightedIntegratingFactor q t)
    (f' := fun t => weightedIntegratingFactor q t +
      Complex.I * q * weightedIntegratingFactor (q - 1) t)
    (fun t ht => hasDerivAt_oscillatory_primitive q (by
      rw [uIcc_of_le hx] at ht
      linarith [ht.1])) (hi.add (hi'.const_mul _))
  rw [intervalIntegral.integral_add hi (hi'.const_mul _),
    intervalIntegral.integral_const_mul] at hFTC
  linear_combination hFTC

/-- The integrating factor tends to zero for every negative real exponent. -/
theorem weightedIntegratingFactor_tendsto_zero {q : ℂ} (hq : q.re < 0) :
    Tendsto (weightedIntegratingFactor q) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hpow : Tendsto (fun x : ℝ => x ^ q.re) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hq)
  apply hpow.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (norm_weightedIntegratingFactor q hx).symm

/-- Convergence of the conditionally integrable explicit term in equation (37). -/
theorem integral_weightedIntegratingFactor_tendsto {q : ℂ} (hq : q.re < 0) :
    Tendsto (fun x : ℝ => ∫ t in (1 : ℝ)..x, weightedIntegratingFactor q t) atTop
      (𝓝 (oscillatoryIntegral q)) := by
  have hprev : (q - 1).re < -1 := by simpa using (show q.re - 1 < -1 by linarith)
  have htail := intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_weightedIntegratingFactor hprev) tendsto_id
  have h := (((weightedIntegratingFactor_tendsto_zero hq).const_mul Complex.I).sub_const
    (Complex.I * weightedIntegratingFactor q 1)).sub (htail.const_mul (Complex.I * q))
  simp only [mul_zero, zero_sub] at h
  unfold oscillatoryIntegral
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (integral_weightedIntegratingFactor_eq q hx).symm

/-- The remainder of the oscillatory integration by parts consists of an endpoint and an
absolutely convergent integral. -/
theorem oscillatoryIntegral_sub_intervalIntegral {q : ℂ} (hq : q.re < 0)
    {x : ℝ} (hx : 1 ≤ x) :
    oscillatoryIntegral q - (∫ t in (1 : ℝ)..x, weightedIntegratingFactor q t) =
      -(Complex.I * weightedIntegratingFactor q x) - Complex.I * q *
        ∫ t in Ioi x, weightedIntegratingFactor (q - 1) t := by
  have hprev : (q - 1).re < -1 := by simpa using (show q.re - 1 < -1 by linarith)
  have hI := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_weightedIntegratingFactor hprev) hx
  rw [oscillatoryIntegral, integral_weightedIntegratingFactor_eq q hx]
  linear_combination -(Complex.I * q) * hI

/-- Absolute tail estimate for the integrable term produced by oscillatory integration by parts. -/
theorem norm_integral_Ioi_weightedIntegratingFactor_sub_one_le {q : ℂ} (hq : q.re < 0)
    {x : ℝ} (hx : 0 < x) :
    ‖∫ t in Ioi x, weightedIntegratingFactor (q - 1) t‖ ≤ x ^ q.re / (-q.re) := by
  calc
    _ ≤ ∫ t in Ioi x, ‖weightedIntegratingFactor (q - 1) t‖ := norm_integral_le_integral_norm _
    _ = ∫ t in Ioi x, t ^ (q.re - 1) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [norm_weightedIntegratingFactor (q - 1) (hx.trans ht)]
      simp only [Complex.sub_re, Complex.one_re]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by linarith : q.re - 1 < -1) hx]
      simp only [sub_add_cancel, div_neg, neg_div]

/-- Quantitative oscillatory tails for `re q < 0`, uniform under a strict exponent gap. -/
theorem norm_oscillatoryIntegral_tail_le {q : ℂ} (hq : q.re < 0)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖oscillatoryIntegral q - (∫ t in (1 : ℝ)..x, weightedIntegratingFactor q t)‖ ≤
      (1 + ‖q‖ / (-q.re)) * x ^ q.re := by
  have hxpos : 0 < x := by linarith
  rw [oscillatoryIntegral_sub_intervalIntegral hq hx]
  calc
    _ ≤ ‖Complex.I * weightedIntegratingFactor q x‖ +
        ‖Complex.I * q * ∫ t in Ioi x, weightedIntegratingFactor (q - 1) t‖ :=
      (norm_sub_le _ _).trans_eq (by rw [norm_neg])
    _ = x ^ q.re + ‖q‖ * ‖∫ t in Ioi x, weightedIntegratingFactor (q - 1) t‖ := by
      simp only [norm_mul, Complex.norm_I, one_mul, norm_weightedIntegratingFactor q hxpos]
    _ ≤ x ^ q.re + ‖q‖ * (x ^ q.re / (-q.re)) := by
      gcongr
      exact norm_integral_Ioi_weightedIntegratingFactor_sub_one_le hq hxpos
    _ = _ := by ring

/-- Integral definition of the amplitude associated to a scalar corrected trajectory. -/
noncomputable def scalarAmplitudeIntegral (G : ℝ → ℂ) (q c : ℂ) (g : ℝ → ℂ) : ℂ :=
  G 1 + c * oscillatoryIntegral q + ∫ t in Ioi (1 : ℝ), g t

/-- Finite-interval form of the scalar derivative identity in (37). -/
theorem scalarAmplitude_interval_identity
    {G g : ℝ → ℂ} {q c : ℂ} (hg : ContinuousOn g (Ici 1))
    (hG : ∀ x : ℝ, 1 ≤ x → HasDerivAt G (c * weightedIntegratingFactor q x + g x) x)
    {x : ℝ} (hx : 1 ≤ x) :
    G x = G 1 + c * (∫ t in (1 : ℝ)..x, weightedIntegratingFactor q t) +
      ∫ t in (1 : ℝ)..x, g t := by
  have hcontW : ContinuousOn (weightedIntegratingFactor q) (Icc 1 x) :=
    (continuousOn_weightedIntegratingFactor q).mono (fun t ht => by
      change 0 < t
      linarith [ht.1])
  have hWi := hcontW.intervalIntegrable_of_Icc (μ := volume) hx
  have hgi := (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hx
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := G) (f' := fun t => c * weightedIntegratingFactor q t + g t)
    (fun t ht => hG t (by rw [uIcc_of_le hx] at ht; exact ht.1))
    ((hWi.const_mul c).add hgi)
  rw [intervalIntegral.integral_add (hWi.const_mul c) hgi,
    intervalIntegral.integral_const_mul] at hFTC
  linear_combination -hFTC

/-- The amplitude is the actual large-time limit of the corrected trajectory. -/
theorem scalarAmplitudeIntegral_tendsto
    {G g : ℝ → ℂ} {q c : ℂ} (hq : q.re < 0) (hg : ContinuousOn g (Ici 1))
    (hgi : IntegrableOn g (Ioi (1 : ℝ)))
    (hG : ∀ x : ℝ, 1 ≤ x → HasDerivAt G (c * weightedIntegratingFactor q x + g x) x) :
    Tendsto G atTop (𝓝 (scalarAmplitudeIntegral G q c g)) := by
  have hi := intervalIntegral_tendsto_integral_Ioi 1 hgi tendsto_id
  have ho := integral_weightedIntegratingFactor_tendsto hq
  have h := ((ho.const_mul c).const_add (G 1)).add hi
  change Tendsto G atTop (𝓝 (G 1 + c * oscillatoryIntegral q + ∫ t in Ioi (1 : ℝ), g t))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (scalarAmplitude_interval_identity hg hG hx).symm

/-- Exact tail formula for the integral amplitude. -/
theorem scalarAmplitudeIntegral_tail_eq
    {G g : ℝ → ℂ} {q c : ℂ} (hg : ContinuousOn g (Ici 1))
    (hgi : IntegrableOn g (Ioi (1 : ℝ)))
    (hG : ∀ x : ℝ, 1 ≤ x → HasDerivAt G (c * weightedIntegratingFactor q x + g x) x)
    {x : ℝ} (hx : 1 ≤ x) :
    scalarAmplitudeIntegral G q c g - G x =
      c * (oscillatoryIntegral q - (∫ t in (1 : ℝ)..x, weightedIntegratingFactor q t)) +
        ∫ t in Ioi x, g t := by
  have hi := intervalIntegral.integral_Ioi_sub_Ioi hgi hx
  rw [scalarAmplitudeIntegral, scalarAmplitude_interval_identity hg hG hx]
  linear_combination hi

/-- A measurable integrable majorant controls the remaining nonoscillatory source term. -/
theorem amplitudeForcing_integrable_of_majorant
    {g : ℝ → ℂ} {m : ℝ → ℝ} (hg : ContinuousOn g (Ici 1))
    (hm : IntegrableOn m (Ioi (1 : ℝ))) (hgm : ∀ t : ℝ, 1 < t → ‖g t‖ ≤ m t) :
    IntegrableOn g (Ioi (1 : ℝ)) := by
  apply hm.mono' ((hg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hgm t ht

/-- Quantitative tails combine the explicit oscillatory estimate with the common integrable
majorant for the remaining source. -/
theorem norm_scalarAmplitudeIntegral_tail_le
    {G g : ℝ → ℂ} {q c : ℂ} {m : ℝ → ℝ} (hq : q.re < 0)
    (hg : ContinuousOn g (Ici 1)) (hm : IntegrableOn m (Ioi (1 : ℝ)))
    (hgm : ∀ t : ℝ, 1 < t → ‖g t‖ ≤ m t)
    (hG : ∀ x : ℝ, 1 ≤ x → HasDerivAt G (c * weightedIntegratingFactor q x + g x) x)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖scalarAmplitudeIntegral G q c g - G x‖ ≤
      ‖c‖ * (1 + ‖q‖ / (-q.re)) * x ^ q.re + ∫ t in Ioi x, m t := by
  have hgi := amplitudeForcing_integrable_of_majorant hg hm hgm
  rw [scalarAmplitudeIntegral_tail_eq hg hgi hG hx]
  have htail : ‖∫ t in Ioi x, g t‖ ≤ ∫ t in Ioi x, m t := by
    apply norm_integral_le_of_norm_le (hm.mono_set (Ioi_subset_Ioi hx))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hgm t (hx.trans_lt ht)
  calc
    _ ≤ ‖c * (oscillatoryIntegral q - ∫ t in (1 : ℝ)..x, weightedIntegratingFactor q t)‖ +
        ‖∫ t in Ioi x, g t‖ := norm_add_le _ _
    _ ≤ ‖c‖ * ((1 + ‖q‖ / (-q.re)) * x ^ q.re) + ∫ t in Ioi x, m t := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_oscillatoryIntegral_tail_le hq hx)
        (norm_nonneg _)) htail
    _ = _ := by ring

/-- Uniform tails over any parameter/rank index set, provided the exponent stays a fixed
distance below zero and the remaining sources share one integrable majorant. -/
theorem uniform_scalarAmplitudeIntegral_tails
    {ι : Type*} {G g : ι → ℝ → ℂ} {q c : ι → ℂ} {m : ℝ → ℝ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hqre : ∀ i, (q i).re ≤ -δ) (hqnorm : ∀ i, ‖q i‖ ≤ C) (hcnorm : ∀ i, ‖c i‖ ≤ C)
    (hg : ∀ i, ContinuousOn (g i) (Ici 1)) (hm : IntegrableOn m (Ioi (1 : ℝ)))
    (hgm : ∀ i t, 1 < t → ‖g i t‖ ≤ m t)
    (hG : ∀ (i : ι) (x : ℝ), 1 ≤ x →
      HasDerivAt (G i) (c i * weightedIntegratingFactor (q i) x + g i x) x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      ∀ i, ‖scalarAmplitudeIntegral (G i) (q i) (c i) (g i) - G i x‖ < ε := by
  have htail : Tendsto (fun x : ℝ => ∫ t in Ioi x, m t) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hR := ((tendsto_rpow_neg_atTop hδ).const_mul (C * (1 + C / δ))).add htail
  simp only [mul_zero, add_zero] at hR
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), hR.eventually (Iio_mem_nhds hε)] with x hx hRx
  intro i
  have hq : (q i).re < 0 := by have := hqre i; linarith
  have hdenpos : 0 < -(q i).re := neg_pos.mpr hq
  have hdiv : ‖q i‖ / (-(q i).re) ≤ C / δ := by
    apply (div_le_div_iff₀ (neg_pos.mpr hq) hδ).mpr
    calc
      ‖q i‖ * δ ≤ C * δ := mul_le_mul_of_nonneg_right (hqnorm i) hδ.le
      _ ≤ C * (-(q i).re) := mul_le_mul_of_nonneg_left (by have := hqre i; linarith) hC
  have hfac : ‖c i‖ * (1 + ‖q i‖ / (-(q i).re)) ≤ C * (1 + C / δ) :=
    mul_le_mul (hcnorm i) (add_le_add_right hdiv 1) (by positivity) hC
  have hpow : x ^ (q i).re ≤ x ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hx (hqre i)
  have hbound := norm_scalarAmplitudeIntegral_tail_le hq (hg i) hm (hgm i) (hG i) hx
  apply lt_of_le_of_lt (hbound.trans ?_) hRx
  apply add_le_add_left
  exact mul_le_mul hfac hpow (Real.rpow_nonneg (by linarith : 0 ≤ x) _) (by positivity)

/-- A direct amplitude bound to which the source polynomial initial-value and forcing-integral
estimates may be applied. -/
theorem norm_scalarAmplitudeIntegral_le
    {G g : ℝ → ℂ} {q c : ℂ} {m : ℝ → ℝ} (hq : q.re < 0)
    (hg : ContinuousOn g (Ici 1)) (hm : IntegrableOn m (Ioi (1 : ℝ)))
    (hgm : ∀ t : ℝ, 1 < t → ‖g t‖ ≤ m t)
    (hG : ∀ x : ℝ, 1 ≤ x → HasDerivAt G (c * weightedIntegratingFactor q x + g x) x) :
    ‖scalarAmplitudeIntegral G q c g‖ ≤ ‖G 1‖ + ‖c‖ * (1 + ‖q‖ / (-q.re)) +
      ∫ t in Ioi (1 : ℝ), m t := by
  have h := norm_scalarAmplitudeIntegral_tail_le hq hg hm hgm hG (x := 1) le_rfl
  simp only [Real.one_rpow, mul_one] at h
  calc
    _ = ‖(scalarAmplitudeIntegral G q c g - G 1) + G 1‖ := by congr 1; ring
    _ ≤ ‖scalarAmplitudeIntegral G q c g - G 1‖ + ‖G 1‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- A continuous negative exponent has a uniform strict gap from zero on a compact parameter
set, while both parameter coefficients have uniform norm bounds. -/
theorem compact_amplitude_parameter_bounds
    {K : Set ℂ} {q c : ℂ → ℂ} (hK : IsCompact K)
    (hq : ContinuousOn q K) (hc : ContinuousOn c K) (hnegative : ∀ a ∈ K, (q a).re < 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ a ∈ K, (q a).re ≤ -δ ∧ ‖q a‖ ≤ C ∧ ‖c a‖ ≤ C := by
  classical
  obtain ⟨Cq, hCq⟩ := hK.exists_bound_of_continuousOn hq
  obtain ⟨Cc, hCc⟩ := hK.exists_bound_of_continuousOn hc
  by_cases hne : K.Nonempty
  · obtain ⟨a₀, ha₀, hmax⟩ := hK.exists_isMaxOn hne (Complex.continuous_re.comp_continuousOn hq)
    refine ⟨-(q a₀).re, neg_pos.mpr (hnegative a₀ ha₀), max 0 (max Cq Cc),
      le_max_left _ _, ?_⟩
    intro a ha
    refine ⟨by simpa only [mem_ofPred_eq, Function.comp_apply, neg_neg] using hmax ha,
      (hCq a ha).trans ((le_max_left Cq Cc).trans (le_max_right 0 _)),
      (hCc a ha).trans ((le_max_right Cq Cc).trans (le_max_right 0 _))⟩
  · refine ⟨1, zero_lt_one, 0, le_rfl, ?_⟩
    intro a ha
    exact False.elim (hne ⟨a, ha⟩)

/-- Integral amplitudes for a parameter/rank family of corrected trajectories. -/
noncomputable def finiteAmplitudeIntegral {ι : Type*}
    (G g : ℂ → ι → ℝ → ℂ) (q c : ℂ → ℂ) (a : ℂ) (i : ι) : ℂ :=
  scalarAmplitudeIntegral (G a i) (q a) (c a) (g a i)

/-- The amplitude tails converge uniformly on compact parameter sets and over all ranks. -/
theorem finiteAmplitudeIntegral_uniform_tails
    {ι : Type*} {G g : ℂ → ι → ℝ → ℂ} {q c : ℂ → ℂ} {Ω : Set ℂ}
    (hq : ContinuousOn q Ω) (hc : ContinuousOn c Ω) (hnegative : ∀ a ∈ Ω, (q a).re < 0)
    (hg : ∀ a ∈ Ω, ∀ i, ContinuousOn (g a i) (Ici 1))
    (hmajorant : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
      ∃ m : ℝ → ℝ, IntegrableOn m (Ioi (1 : ℝ)) ∧
        ∀ a ∈ K, ∀ i t, 1 < t → ‖g a i t‖ ≤ m t)
    (hG : ∀ a ∈ Ω, ∀ i (x : ℝ), 1 ≤ x →
      HasDerivAt (G a i) (c a * weightedIntegratingFactor (q a) x + g a i x) x) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℝ in atTop, ∀ a ∈ K, ∀ i,
        ‖finiteAmplitudeIntegral G g q c a i - G a i x‖ < ε := by
  intro K hK hKΩ ε hε
  obtain ⟨δ, hδ, C, hC, hparameters⟩ := compact_amplitude_parameter_bounds hK
    (hq.mono hKΩ) (hc.mono hKΩ) (fun a ha => hnegative a (hKΩ ha))
  obtain ⟨m, hm, hgm⟩ := hmajorant K hK hKΩ
  have hu := uniform_scalarAmplitudeIntegral_tails
    (G := fun j : K × ι => G j.1 j.2) (g := fun j : K × ι => g j.1 j.2)
    (q := fun j : K × ι => q j.1) (c := fun j : K × ι => c j.1)
    hδ hC (fun j => (hparameters j.1 j.1.property).1)
    (fun j => (hparameters j.1 j.1.property).2.1)
    (fun j => (hparameters j.1 j.1.property).2.2)
    (fun j => hg j.1 (hKΩ j.1.property) j.2) hm
    (fun j => hgm j.1 j.1.property j.2)
    (fun j => hG j.1 (hKΩ j.1.property) j.2) ε hε
  filter_upwards [hu] with x hx
  intro a ha i
  exact hx (⟨a, ha⟩, i)

/-- Local uniform convergence, hence holomorphy, of the finite integral amplitudes. -/
theorem finiteAmplitudeIntegral_locallyUniform_and_analytic
    {ι : Type*} {G g : ℂ → ι → ℝ → ℂ} {q c : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContinuousOn q Ω) (hc : ContinuousOn c Ω) (hnegative : ∀ a ∈ Ω, (q a).re < 0)
    (hg : ∀ a ∈ Ω, ∀ i, ContinuousOn (g a i) (Ici 1))
    (hmajorant : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
      ∃ m : ℝ → ℝ, IntegrableOn m (Ioi (1 : ℝ)) ∧
        ∀ a ∈ K, ∀ i t, 1 < t → ‖g a i t‖ ≤ m t)
    (hG : ∀ a ∈ Ω, ∀ i (x : ℝ), 1 ≤ x →
      HasDerivAt (G a i) (c a * weightedIntegratingFactor (q a) x + g a i x) x)
    (hhol : ∀ x : ℝ, 1 ≤ x → ∀ i, AnalyticOnNhd ℂ (fun a => G a i x) Ω) :
    ∀ i, TendstoLocallyUniformlyOn (fun x a => G a i x)
      (fun a => finiteAmplitudeIntegral G g q c a i) atTop Ω ∧
      AnalyticOnNhd ℂ (fun a => finiteAmplitudeIntegral G g q c a i) Ω := by
  intro i
  have hlocal : TendstoLocallyUniformlyOn (fun x a => G a i x)
      (fun a => finiteAmplitudeIntegral G g q c a i) atTop Ω := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mpr
    intro K hKΩ hK u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
    filter_upwards [finiteAmplitudeIntegral_uniform_tails hq hc hnegative hg hmajorant hG K hK hKΩ ε hε]
      with x hx
    intro a ha
    apply hεu
    simpa only [dist_eq_norm] using hx a ha i
  refine ⟨hlocal, ?_⟩
  apply DifferentiableOn.analyticOnNhd _ hΩ
  apply hlocal.differentiableOn _ hΩ
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (hhol x hx i).differentiableOn

/-- The left side of (37), for an abstract finite weighted-mode family. -/
noncomputable def weightedAmplitudeTrajectory {ι : Type*} (p ψ₀ : ℂ → ℂ)
    (z : ℂ → ι → ℝ → ℕ → ℂ) (a : ℂ) (i : ι) (x : ℝ) : ℂ :=
  weightedIntegratingFactor (p a) x * weightedFirstCorrection (p a) (ψ₀ a) (z a i) x

/-- The nonexplicit source on the right side of (37). -/
noncomputable def weightedAmplitudeSource {ι : Type*} (p : ℂ → ℂ)
    (z : ℂ → ι → ℝ → ℕ → ℂ) (a : ℂ) (i : ι) (x : ℝ) : ℂ :=
  weightedIntegratingFactor (p a - 2) x * weightedCorrectionForcing (p a) (z a i x)

/-- The finite amplitude constructed by integrating (37), with its exact oscillatory sign. -/
noncomputable def finiteWeightedAmplitude {ι : Type*} (p ψ₀ : ℂ → ℂ)
    (z : ℂ → ι → ℝ → ℕ → ℂ) (a : ℂ) (i : ι) : ℂ :=
  finiteAmplitudeIntegral (weightedAmplitudeTrajectory p ψ₀ z) (weightedAmplitudeSource p z)
    (fun a => p a - 2) (fun a => Complex.I * (p a - 1) * ψ₀ a) a i

/-- Rewriting the exact source derivative identity into explicit-oscillation plus remainder form. -/
theorem hasDerivAt_weightedAmplitudeTrajectory_split
    {ι : Type*} {p ψ₀ : ℂ → ℂ} {z : ℂ → ι → ℝ → ℕ → ℂ} {a : ℂ} {i : ι} {x : ℝ}
    (hG : HasDerivAt (weightedAmplitudeTrajectory p ψ₀ z a i)
      (weightedIntegratingFactor (p a - 2) x *
        (Complex.I * (p a - 1) * ψ₀ a + weightedCorrectionForcing (p a) (z a i x))) x) :
    HasDerivAt (weightedAmplitudeTrajectory p ψ₀ z a i)
      ((Complex.I * (p a - 1) * ψ₀ a) * weightedIntegratingFactor (p a - 2) x +
        weightedAmplitudeSource p z a i x) x := by
  convert hG using 1
  unfold weightedAmplitudeSource
  ring

/-- The finite amplitude is the actual corrected first-mode limit under the source time
identity and an integrable remaining source. -/
theorem finiteWeightedAmplitude_tendsto
    {ι : Type*} {p ψ₀ : ℂ → ℂ} {z : ℂ → ι → ℝ → ℕ → ℂ} {a : ℂ} {i : ι}
    (hp : (p a).re < 2) (hg : ContinuousOn (weightedAmplitudeSource p z a i) (Ici 1))
    (hgi : IntegrableOn (weightedAmplitudeSource p z a i) (Ioi (1 : ℝ)))
    (hG : ∀ x : ℝ, 1 ≤ x → HasDerivAt (weightedAmplitudeTrajectory p ψ₀ z a i)
      (weightedIntegratingFactor (p a - 2) x *
        (Complex.I * (p a - 1) * ψ₀ a + weightedCorrectionForcing (p a) (z a i x))) x) :
    Tendsto (weightedAmplitudeTrajectory p ψ₀ z a i) atTop (𝓝 (finiteWeightedAmplitude p ψ₀ z a i)) := by
  exact scalarAmplitudeIntegral_tendsto (by simpa using (show (p a).re - 2 < 0 by linarith))
    hg hgi (fun x hx => hasDerivAt_weightedAmplitudeTrajectory_split (hG x hx))

/-- The source integral amplitude is holomorphic and has compact-uniform tails, uniformly over
all finite ranks. The hypotheses isolate the finite-trajectory estimates supplied by (35)–(37). -/
theorem finiteWeightedAmplitude_construction
    {ι : Type*} {p ψ₀ : ℂ → ℂ} {z : ℂ → ι → ℝ → ℕ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hp : ContinuousOn p Ω) (hψ : ContinuousOn ψ₀ Ω) (hpre : ∀ a ∈ Ω, (p a).re < 2)
    (hg : ∀ a ∈ Ω, ∀ i, ContinuousOn (weightedAmplitudeSource p z a i) (Ici 1))
    (hmajorant : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
      ∃ m : ℝ → ℝ, IntegrableOn m (Ioi (1 : ℝ)) ∧
        ∀ a ∈ K, ∀ i t, 1 < t → ‖weightedAmplitudeSource p z a i t‖ ≤ m t)
    (hG : ∀ a ∈ Ω, ∀ i (x : ℝ), 1 ≤ x →
      HasDerivAt (weightedAmplitudeTrajectory p ψ₀ z a i)
        (weightedIntegratingFactor (p a - 2) x *
          (Complex.I * (p a - 1) * ψ₀ a + weightedCorrectionForcing (p a) (z a i x))) x)
    (hhol : ∀ x : ℝ, 1 ≤ x → ∀ i,
      AnalyticOnNhd ℂ (fun a => weightedAmplitudeTrajectory p ψ₀ z a i x) Ω) :
    (∀ i, TendstoLocallyUniformlyOn (fun x a => weightedAmplitudeTrajectory p ψ₀ z a i x)
      (fun a => finiteWeightedAmplitude p ψ₀ z a i) atTop Ω ∧
      AnalyticOnNhd ℂ (fun a => finiteWeightedAmplitude p ψ₀ z a i) Ω) ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℝ in atTop, ∀ a ∈ K, ∀ i,
        ‖finiteWeightedAmplitude p ψ₀ z a i - weightedAmplitudeTrajectory p ψ₀ z a i x‖ < ε) := by
  have hq : ContinuousOn (fun a => p a - 2) Ω := hp.sub continuousOn_const
  have hc : ContinuousOn (fun a => Complex.I * (p a - 1) * ψ₀ a) Ω :=
    (continuousOn_const.mul (hp.sub continuousOn_const)).mul hψ
  have hn : ∀ a ∈ Ω, (p a - 2).re < 0 := by
    intro a ha
    simpa only [Complex.sub_re, Complex.re_ofNat] using (show (p a).re - 2 < 0 by linarith [hpre a ha])
  have hsplit := fun a ha i x hx => hasDerivAt_weightedAmplitudeTrajectory_split (hG a ha i x hx)
  exact ⟨finiteAmplitudeIntegral_locallyUniform_and_analytic hΩ hq hc hn hg hmajorant hsplit hhol,
    finiteAmplitudeIntegral_uniform_tails hq hc hn hg hmajorant hsplit⟩

/-- Pointwise amplitude bound ready for polynomial initial-value and forcing-integral estimates. -/
theorem norm_finiteWeightedAmplitude_le
    {ι : Type*} {p ψ₀ : ℂ → ℂ} {z : ℂ → ι → ℝ → ℕ → ℂ} {a : ℂ} {i : ι} {m : ℝ → ℝ}
    (hp : (p a).re < 2) (hg : ContinuousOn (weightedAmplitudeSource p z a i) (Ici 1))
    (hm : IntegrableOn m (Ioi (1 : ℝ)))
    (hgm : ∀ t : ℝ, 1 < t → ‖weightedAmplitudeSource p z a i t‖ ≤ m t)
    (hG : ∀ x : ℝ, 1 ≤ x → HasDerivAt (weightedAmplitudeTrajectory p ψ₀ z a i)
      (weightedIntegratingFactor (p a - 2) x *
        (Complex.I * (p a - 1) * ψ₀ a + weightedCorrectionForcing (p a) (z a i x))) x) :
    ‖finiteWeightedAmplitude p ψ₀ z a i‖ ≤ ‖weightedAmplitudeTrajectory p ψ₀ z a i 1‖ +
      ‖p a - 1‖ * ‖ψ₀ a‖ * (1 + ‖p a - 2‖ / (2 - (p a).re)) + ∫ t in Ioi (1 : ℝ), m t := by
  have h := norm_scalarAmplitudeIntegral_le
    (q := p a - 2) (c := Complex.I * (p a - 1) * ψ₀ a)
    (by simpa using (show (p a).re - 2 < 0 by linarith)) hg hm hgm
    (fun x hx => hasDerivAt_weightedAmplitudeTrajectory_split (hG x hx))
  simpa only [finiteWeightedAmplitude, finiteAmplitudeIntegral, norm_mul, Complex.norm_I,
    one_mul, Complex.sub_re, Complex.re_ofNat, neg_sub] using h

end SineBetaBKT.Fourier
