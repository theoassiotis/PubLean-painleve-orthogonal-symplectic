module

public import SineBetaBKT.FiniteAmplitude
public import SineBetaBKT.FiniteAmplitudeInputs

/-! Quantitative amplitude bounds for the actual finite entrance trajectories. -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaBKT.FiniteEnergy

open Fourier

/-- The rank indexing starts at the first system containing the three correction modes. -/
noncomputable def amplitudeModes (a : ℂ) (n : ℕ) : ℝ → ℕ → ℂ := finiteTrajectory a (n + 2)

noncomputable def trajectoryAmplitudeSource (a : ℂ) (n : ℕ) : ℝ → ℂ :=
  weightedAmplitudeSource continuationExponent amplitudeModes a n

noncomputable def trajectoryAmplitude (a : ℂ) (n : ℕ) : ℂ :=
  finiteWeightedAmplitude continuationExponent (fun a => entranceFourierWeight a 0) amplitudeModes a n

/-- The first-three-mode forcing in (37) has a rank-independent row bound. -/
theorem norm_weightedCorrectionForcing_le_sixty
    {p : ℂ} (hp : ‖p‖ ≤ 2) {N : ℕ} (hN : 2 ≤ N) (u : ℕ → ℂ) :
    ‖weightedCorrectionForcing p u‖ ≤ 60 * finiteNorm N u := by
  have h1 : ‖1 + p‖ ≤ 3 := by
    have h := norm_add_le (1 : ℂ) p
    simp only [norm_one] at h
    linarith
  have h2 : ‖p - 2‖ ≤ 4 := by
    have h := norm_sub_le p (2 : ℂ)
    simp only [Complex.norm_ofNat] at h
    linarith
  have h31 : ‖3 * p + 1‖ ≤ 7 := by
    have h := norm_add_le (3 * p) 1
    simp only [norm_mul, Complex.norm_ofNat, norm_one] at h
    linarith
  have h32 : ‖3 * p + 2‖ ≤ 8 := by
    have h := norm_add_le (3 * p) 2
    simp only [norm_mul, Complex.norm_ofNat] at h
    linarith
  have hu0 := norm_le_finiteNorm (N := N) (k := 0) (by omega) u
  have hu1 := norm_le_finiteNorm (N := N) (k := 1) (by omega) u
  have hu2 := norm_le_finiteNorm hN u
  have hlin : ‖(p - 2) * u 0 - (3 * p + 1) * u 1 + (3 * p + 2) * u 2‖ ≤
      19 * finiteNorm N u := by
    calc
      _ ≤ ‖(p - 2) * u 0 - (3 * p + 1) * u 1‖ + ‖(3 * p + 2) * u 2‖ := norm_add_le _ _
      _ ≤ (‖(p - 2) * u 0‖ + ‖(3 * p + 1) * u 1‖) + ‖(3 * p + 2) * u 2‖ :=
        add_le_add_left (norm_sub_le _ _) _
      _ = ‖p - 2‖ * ‖u 0‖ + ‖3 * p + 1‖ * ‖u 1‖ + ‖3 * p + 2‖ * ‖u 2‖ := by simp only [norm_mul]
      _ ≤ 4 * finiteNorm N u + 7 * finiteNorm N u + 8 * finiteNorm N u := by gcongr
      _ = _ := by ring
  rw [weightedCorrectionForcing, norm_mul, norm_mul, Complex.norm_I, one_mul]
  have h := mul_le_mul h1 hlin (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith [finiteNorm_nonneg N u]

theorem norm_continuationExponent_le_two {a : ℂ} (ha : a ∈ continuationDomain) :
    ‖continuationExponent a‖ ≤ 2 := by
  rw [continuationExponent, div_eq_mul_inv, norm_mul, Complex.norm_ofNat]
  nlinarith [norm_inv_le_one ha]

/-- The source remainder is controlled by the weighted finite trajectory norm. -/
theorem norm_trajectoryAmplitudeSource_le {a : ℂ} (ha : a ∈ continuationDomain)
    (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖trajectoryAmplitudeSource a n x‖ ≤
      60 * (x ^ (2 * a⁻¹.re - 2) * finiteNorm (n + 2) (finiteTrajectory a (n + 2) x)) := by
  have hxpos : 0 < x := by linarith
  rw [trajectoryAmplitudeSource, weightedAmplitudeSource, norm_mul,
    norm_weightedIntegratingFactor _ hxpos]
  simp only [Complex.sub_re, Complex.re_ofNat, re_continuationExponent]
  have h := mul_le_mul_of_nonneg_left
    (norm_weightedCorrectionForcing_le_sixty (norm_continuationExponent_le_two ha)
      (N := n + 2) (by omega) (finiteTrajectory a (n + 2) x))
    (Real.rpow_nonneg hxpos.le (2 * a⁻¹.re - 2))
  simpa only [amplitudeModes, mul_left_comm] using h

/-- Compact parameter sets share one integrable amplitude-source majorant over all ranks. -/
theorem trajectoryAmplitudeSource_compact_majorant
    {K : Set ℂ} (hK : IsCompact K) (hΩ : K ⊆ continuationDomain) :
    ∃ m : ℝ → ℝ, IntegrableOn m (Ioi (1 : ℝ)) ∧
      ∀ a ∈ K, ∀ n (x : ℝ), 1 < x → ‖trajectoryAmplitudeSource a n x‖ ≤ m x := by
  obtain ⟨C, m, M, hC, hm, hM, hbound⟩ := finiteTrajectory_compact_majorant hK hΩ
  refine ⟨fun x => (60 * C) * largeTimeMajorant m M x,
    (largeTimeMajorant_integrable hm hM).const_mul _, ?_⟩
  intro a ha n x hx
  calc
    _ ≤ 60 * (x ^ (2 * a⁻¹.re - 2) * finiteNorm (n + 2) (finiteTrajectory a (n + 2) x)) :=
      norm_trajectoryAmplitudeSource_le (hΩ ha) n hx.le
    _ ≤ 60 * (C * largeTimeMajorant m M x) :=
      mul_le_mul_of_nonneg_left (hbound a ha (n + 2) (by omega) x hx.le) (by norm_num)
    _ = _ := by ring

/-- Time continuity of each mode needed by the source amplitude integral construction. -/
theorem continuousOn_finiteTrajectory_coordinate {a : ℂ} (ha : a ∈ continuationDomain)
    (N : ℕ) {k : ℕ} (hk : k ≤ N) :
    ContinuousOn (fun x => finiteTrajectory a N x k) (Ici 1) := by
  intro x hx
  have hxpos : 0 < x := by have h : 1 ≤ x := hx; linarith
  exact ((hasInhomogeneousDerivAt_finiteTrajectory ha N hxpos) k hk).continuousAt.continuousWithinAt

theorem continuousOn_trajectoryAmplitudeSource {a : ℂ} (ha : a ∈ continuationDomain) (n : ℕ) :
    ContinuousOn (trajectoryAmplitudeSource a n) (Ici 1) := by
  have h0 := continuousOn_finiteTrajectory_coordinate ha (n + 2) (k := 0) (by omega)
  have h1 := continuousOn_finiteTrajectory_coordinate ha (n + 2) (k := 1) (by omega)
  have h2 := continuousOn_finiteTrajectory_coordinate ha (n + 2) (k := 2) (by omega)
  have hW : ContinuousOn (weightedIntegratingFactor (continuationExponent a - 2)) (Ici 1) :=
    (continuousOn_weightedIntegratingFactor _).mono (fun x hx => by
      change 0 < x
      have h : 1 ≤ x := hx
      linarith)
  unfold trajectoryAmplitudeSource weightedAmplitudeSource weightedCorrectionForcing amplitudeModes
  fun_prop

theorem finiteNorm_finiteTrajectory_one_le {a : ℂ} (ha : a ∈ continuationDomain) (N : ℕ) :
    finiteNorm N (finiteTrajectory a N 1) ≤ 1 + coefficientBound a := by
  let ψ := projectModes (entranceFourierWeight a)
  have hsub := finiteNorm_trajectory_sub_entrance_le ha N zero_lt_one
  simp only [one_mul] at hsub
  have hent := finiteNorm_entrance_le_one ha N
  have hsum := finiteNorm_add_le N (fun k => finiteTrajectory a N 1 k - ψ k) ψ
  have he : (fun k => (finiteTrajectory a N 1 k - ψ k) + ψ k) = finiteTrajectory a N 1 := by
    funext k
    simp only [sub_add_cancel]
  rw [he] at hsum
  linarith

/-- The corrected expression at time one is bounded independently of the finite rank. -/
theorem norm_finiteCorrectedExpression_one_le {a : ℂ} (ha : a ∈ continuationDomain)
    {N : ℕ} (hN : 2 ≤ N) :
    ‖finiteCorrectedExpression a N 1‖ ≤ 5 + 4 * coefficientBound a := by
  have hz0 := (norm_le_finiteNorm (N := N) (k := 0) (by omega) (finiteTrajectory a N 1)).trans
    (finiteNorm_finiteTrajectory_one_le ha N)
  have hz1 := (norm_le_finiteNorm (N := N) (k := 1) (by omega) (finiteTrajectory a N 1)).trans
    (finiteNorm_finiteTrajectory_one_le ha N)
  have hψ := norm_entranceFourierWeight_le_one ha (0 : ℤ)
  have hp : ‖1 + continuationExponent a‖ ≤ 3 := by
    have h := norm_add_le (1 : ℂ) (continuationExponent a)
    simp only [norm_one] at h
    linarith [norm_continuationExponent_le_two ha]
  rw [finiteCorrectedExpression, norm_mul, norm_weightedIntegratingFactor _ zero_lt_one,
    Real.one_rpow, one_mul]
  simp only [weightedFirstCorrection, Complex.ofReal_one, inv_one, mul_one]
  calc
    _ ≤ ‖finiteTrajectory a N 1 0‖ +
        ‖Complex.I * (entranceFourierWeight a 0 + (1 + continuationExponent a) * finiteTrajectory a N 1 1)‖ :=
      norm_add_le _ _
    _ = ‖finiteTrajectory a N 1 0‖ +
        ‖entranceFourierWeight a 0 + (1 + continuationExponent a) * finiteTrajectory a N 1 1‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ‖finiteTrajectory a N 1 0‖ +
        (‖entranceFourierWeight a 0‖ + ‖1 + continuationExponent a‖ * ‖finiteTrajectory a N 1 1‖) := by
      rw [← norm_mul]
      exact add_le_add_right (norm_add_le _ _) _
    _ ≤ (1 + coefficientBound a) + (1 + 3 * (1 + coefficientBound a)) := by gcongr
    _ = _ := by ring

/-- A coarse cubic envelope for the entrance coefficient on the smaller source half-plane. -/
theorem coefficientBound_le_norm_cube {a : ℂ} (ha : 3 < a.re) :
    coefficientBound a ≤ ‖a‖ ^ 3 := by
  obtain ⟨hσ0, _, _, hrec⟩ := reciprocal_bounds_of_three_lt_re ha
  have hden : a⁻¹.re ≤ 1 - kappa a := by unfold kappa; linarith
  calc
    coefficientBound a ≤ ‖a‖ / a⁻¹.re :=
      div_le_div_of_nonneg_left (norm_nonneg _) hσ0 hden
    _ = ‖a‖ * (a⁻¹.re)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ ‖a‖ * (‖a‖ ^ 2 / 3) := mul_le_mul_of_nonneg_left hrec (norm_nonneg _)
    _ ≤ ‖a‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg a) 3]

/-- The exact source time derivative for the shifted rank family used by the amplitudes. -/
theorem hasDerivAt_amplitudeModes_corrected {a : ℂ} (ha : a ∈ continuationDomain)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (weightedAmplitudeTrajectory continuationExponent
      (fun a => entranceFourierWeight a 0) amplitudeModes a n)
      (weightedIntegratingFactor (continuationExponent a - 2) x *
        (Complex.I * (continuationExponent a - 1) * entranceFourierWeight a 0 +
          weightedCorrectionForcing (continuationExponent a) (amplitudeModes a n x))) x := by
  exact hasDerivAt_finiteCorrectedExpression ha (N := n + 2) (by omega) hx

/-- A uniform degree-five amplitude bound on `re a > 3`, with an explicit absolute constant. -/
theorem norm_trajectoryAmplitude_le_degree_five {a : ℂ} (ha : 3 < a.re) (n : ℕ) :
    ‖trajectoryAmplitude a n‖ ≤ 7000 * (1 + ‖a‖) ^ 5 := by
  have haΩ : a ∈ continuationDomain := by change 1 < a.re; linarith
  obtain ⟨hσ0, hσ3, _, _⟩ := reciprocal_bounds_of_three_lt_re ha
  have hpre : (continuationExponent a).re < 2 := by rw [re_continuationExponent]; linarith
  let m : ℝ → ℝ := fun x =>
    60 * (x ^ (2 * a⁻¹.re - 2) * finiteNorm (n + 2) (finiteTrajectory a (n + 2) x))
  have hi := finiteTrajectory_integrated_degree_five ha (N := n + 2) (by omega)
  have hm : IntegrableOn m (Ioi (1 : ℝ)) := hi.1.const_mul 60
  have hgm : ∀ x : ℝ, 1 < x → ‖trajectoryAmplitudeSource a n x‖ ≤ m x :=
    fun x hx => norm_trajectoryAmplitudeSource_le haΩ n hx.le
  have hbound := norm_finiteWeightedAmplitude_le hpre (continuousOn_trajectoryAmplitudeSource haΩ n)
    hm hgm (fun x hx => hasDerivAt_amplitudeModes_corrected haΩ n (by linarith))
  have hinit : ‖weightedAmplitudeTrajectory continuationExponent
      (fun a => entranceFourierWeight a 0) amplitudeModes a n 1‖ ≤ 5 + 4 * coefficientBound a :=
    norm_finiteCorrectedExpression_one_le haΩ (N := n + 2) (by omega)
  have hp1 : ‖continuationExponent a - 1‖ ≤ 3 := by
    have h := norm_sub_le (continuationExponent a) (1 : ℂ)
    simp only [norm_one] at h
    linarith [norm_continuationExponent_le_two haΩ]
  have hp2 : ‖continuationExponent a - 2‖ ≤ 4 := by
    have h := norm_sub_le (continuationExponent a) (2 : ℂ)
    simp only [Complex.norm_ofNat] at h
    linarith [norm_continuationExponent_le_two haΩ]
  have hden : 0 < 2 - (continuationExponent a).re := by linarith
  have hdiv : ‖continuationExponent a - 2‖ / (2 - (continuationExponent a).re) ≤ 3 := by
    apply (div_le_iff₀ hden).mpr
    rw [re_continuationExponent]
    linarith
  have hosc : ‖continuationExponent a - 1‖ * ‖entranceFourierWeight a 0‖ *
      (1 + ‖continuationExponent a - 2‖ / (2 - (continuationExponent a).re)) ≤ 12 := by
    calc
      ‖continuationExponent a - 1‖ * ‖entranceFourierWeight a 0‖ *
          (1 + ‖continuationExponent a - 2‖ / (2 - (continuationExponent a).re)) ≤
          3 * 1 * (1 + 3) := by
        gcongr
        exact norm_entranceFourierWeight_le_one haΩ (0 : ℤ)
      _ = 12 := by norm_num
  have hint : (∫ x in Ioi (1 : ℝ), m x) ≤ 6000 * (1 + ‖a‖) ^ 5 := by
    rw [show m = (fun x => 60 *
      (x ^ (2 * a⁻¹.re - 2) * finiteNorm (n + 2) (finiteTrajectory a (n + 2) x))) from rfl,
      integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hi.2 (by norm_num : (0 : ℝ) ≤ 60)]
  change ‖trajectoryAmplitude a n‖ ≤ _ at hbound
  have hcoef := coefficientBound_le_norm_cube ha
  have hnonneg := norm_nonneg a
  have h3 := pow_nonneg hnonneg 3
  have h4 := pow_nonneg hnonneg 4
  have h5 := pow_nonneg hnonneg 5
  nlinarith

theorem continuousOn_continuationExponent : ContinuousOn continuationExponent continuationDomain := by
  intro a ha
  have hane : a ≠ 0 := by
    intro h
    change 1 < a.re at ha
    norm_num [h] at ha
  apply ContinuousAt.continuousWithinAt
  unfold continuationExponent
  fun_prop (disch := exact hane)

/-- Rank-uniform amplitude bounds on every compact subset of the continuation domain. -/
theorem trajectoryAmplitude_compact_bound
    {K : Set ℂ} (hK : IsCompact K) (hΩ : K ⊆ continuationDomain) :
    ∃ B : ℝ, ∀ a ∈ K, ∀ n : ℕ, ‖trajectoryAmplitude a n‖ ≤ B := by
  let q : ℂ → ℂ := fun a => continuationExponent a - 2
  let c : ℂ → ℂ := fun a => Complex.I * (continuationExponent a - 1) * entranceFourierWeight a 0
  have hq : ContinuousOn q continuationDomain := continuousOn_continuationExponent.sub continuousOn_const
  have hc : ContinuousOn c continuationDomain :=
    (continuousOn_const.mul (continuousOn_continuationExponent.sub continuousOn_const)).mul
      (analyticOnNhd_entranceFourierWeight 0).continuousOn
  have hnegative : ∀ a ∈ K, (q a).re < 0 := by
    intro a ha
    dsimp [q]
    rw [re_continuationExponent]
    linarith [(inv_re_bounds (hΩ ha)).2]
  obtain ⟨δ, hδ, C, hC, hparameters⟩ := compact_amplitude_parameter_bounds hK
    (hq.mono hΩ) (hc.mono hΩ) hnegative
  obtain ⟨m, hm, hgm⟩ := trajectoryAmplitudeSource_compact_majorant hK hΩ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_coefficientBound.mono hΩ)
  refine ⟨5 + 4 * B + C * (1 + C / δ) + ∫ t in Ioi (1 : ℝ), m t, ?_⟩
  intro a ha n
  have hqneg := hnegative a ha
  have hdenpos : 0 < -(q a).re := neg_pos.mpr hqneg
  have hdiv : ‖q a‖ / (-(q a).re) ≤ C / δ := by
    apply (div_le_div_iff₀ hdenpos hδ).mpr
    calc
      ‖q a‖ * δ ≤ C * δ := mul_le_mul_of_nonneg_right (hparameters a ha).2.1 hδ.le
      _ ≤ C * (-(q a).re) := mul_le_mul_of_nonneg_left (by have := (hparameters a ha).1; linarith) hC
  have hcoeff : ‖c a‖ * (1 + ‖q a‖ / (-(q a).re)) ≤ C * (1 + C / δ) :=
    mul_le_mul (hparameters a ha).2.2 (add_le_add_right hdiv 1) (by positivity) hC
  have hcoef : coefficientBound a ≤ B := (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using hB a ha)
  have hinit : ‖weightedAmplitudeTrajectory continuationExponent
      (fun a => entranceFourierWeight a 0) amplitudeModes a n 1‖ ≤ 5 + 4 * B := by
    have h := norm_finiteCorrectedExpression_one_le (hΩ ha) (N := n + 2) (by omega)
    change ‖weightedAmplitudeTrajectory continuationExponent
      (fun a => entranceFourierWeight a 0) amplitudeModes a n 1‖ ≤ _ at h
    linarith
  have hb := norm_scalarAmplitudeIntegral_le (q := q a) (c := c a)
    hqneg (continuousOn_trajectoryAmplitudeSource (hΩ ha) n) hm (hgm a ha n)
    (fun x hx => hasDerivAt_weightedAmplitudeTrajectory_split
      (hasDerivAt_amplitudeModes_corrected (hΩ ha) n (by linarith)))
  change ‖trajectoryAmplitude a n‖ ≤ _ at hb
  linarith

end SineBetaBKT.FiniteEnergy
