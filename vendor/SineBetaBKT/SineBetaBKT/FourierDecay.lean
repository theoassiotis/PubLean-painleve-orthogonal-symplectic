module

public import SineBetaBKT.FourierBounds
public import SineBetaBKT.ScalarDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The decay bootstrap of arXiv:2610.13484v1, §3.2. -/

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace SineBetaBKT.Fourier

open Complex

private theorem continuousOn_T (a : ℝ) {r : ℝ → Modes} {S : Set ℝ}
    (hr : ∀ n : ℤ, ContinuousOn (fun x => r x n) S) (n : ℤ) :
    ContinuousOn (fun x => T a (r x) n) S := by
  simp only [T_apply]
  exact ((hr (n - 1)).const_mul _).add ((hr (n + 1)).const_mul _)

private theorem continuousOn_diagonal (a : ℝ) {r : ℝ → Modes} {S : Set ℝ}
    (hr : ∀ n : ℤ, ContinuousOn (fun x => r x n) S) (n : ℤ) :
    ContinuousOn (fun x => diagonal a (r x) n) S := by
  change ContinuousOn (fun x => (-(decay a : ℂ) * (n : ℂ) ^ 2) * r x n) S
  exact (hr n).const_mul _

private theorem continuousOn_B (a : ℝ) {r : ℝ → Modes} {S : Set ℝ}
    (hr : ∀ n : ℤ, ContinuousOn (fun x => r x n) S) (n : ℤ) :
    ContinuousOn (fun x => B a (r x) n) S := by
  simp only [B_apply]
  exact ((continuousOn_diagonal a hr n).add ((hr (n - 1)).const_mul _)).add
    ((hr (n + 1)).const_mul _)

private theorem continuousOn_correctionSource {a : ℝ} {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (n : ℤ) :
    ContinuousOn (fun x => correctionSource a (residual a q) x n) (Ici 1) := by
  have hr (k : ℤ) : ContinuousOn (fun x => residual a q x k) (Ici 1) := by
    intro x hx
    exact (hasDerivAt_residual hq (zero_lt_one.trans_le hx) k).continuousAt.continuousWithinAt
  have hF : ContinuousOn (fun x => F a (residual a q x) n) (Ici 1) := by
    simp only [F, LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
    exact ((continuousOn_T a (continuousOn_B a hr) n).sub (continuousOn_T a hr n)).sub
      (continuousOn_diagonal a (continuousOn_T a hr) n)
  have hi : ContinuousOn (fun x : ℝ => (x : ℂ)⁻¹) (Ici 1) :=
    continuous_ofReal.continuousOn.inv₀
      (fun x hx => ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne')
  simp only [correctionSource, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (((hi.pow 2).mul hF).add ((hi.pow 4).mul continuousOn_const)).add
    ((hi.pow 5).mul continuousOn_const)

private theorem corrected_coordinate_ode {a : ℝ} {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (n : ℤ) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (fun y => corrected a (residual a q) y n)
      ((I * (n : ℂ) - ((decay a * (n : ℝ) ^ 2 : ℝ) : ℂ) / (x : ℂ)) *
        corrected a (residual a q) x n + correctionSource a (residual a q) x n) x := by
  convert hasDerivAt_corrected hq (zero_lt_one.trans_le hx) n using 1
  simp only [diagonalSlope, correctionSource, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast]
  change (I * (n : ℂ) - (decay a : ℂ) * (n : ℂ) ^ 2 / (x : ℂ)) * _ + _ =
    I * ((n : ℂ) * _) + (x : ℂ)⁻¹ * (-(decay a : ℂ) * (n : ℂ) ^ 2 * _) + _ + _ + _
  ring

/-- Uniform decay restricted to rows whose homogeneous exponent is at least `d₀`. -/
theorem corrected_bound_of_forcing {a : ℝ} {q : ℝ → Modes} (hq : HasMomentHierarchy a q)
    {s : ℕ} {η γ d₀ : ℝ} (hr : HasAllPowerBounds (residual a q) η)
    (hγ : γ < d₀) (hη : γ + 1 ≤ η + 2) (h4 : γ + 1 ≤ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ n : ℤ,
      d₀ ≤ decay a * (n : ℝ) ^ 2 →
      modeWeight n ^ s * ‖corrected a (residual a q) x n‖ ≤ C * x ^ (-γ) := by
  obtain ⟨E, hE, hinit⟩ := hasPowerBound_corrected a hr s
  obtain ⟨C, hC, hsrc⟩ := hasPowerBound_correctionSource a hr hη h4 s
  refine ⟨E + C / (d₀ - γ), add_nonneg hE (div_nonneg hC (sub_pos.mpr hγ).le),
    fun x hx n hn => ?_⟩
  let d := decay a * (n : ℝ) ^ 2
  let c : ℂ := ((modeWeight n ^ s : ℝ) : ℂ)
  have hnorm (z : ℂ) : ‖c * z‖ = modeWeight n ^ s * ‖z‖ := by
    have hw : 0 ≤ modeWeight n ^ s := pow_nonneg (zero_le_one.trans (one_le_modeWeight n)) _
    rw [norm_mul, show ‖c‖ = modeWeight n ^ s by
      dsimp only [c]
      rw [Complex.norm_real, Real.norm_of_nonneg hw]]
  have hf : ContinuousOn (fun t => c * correctionSource a (residual a q) t n) (Ici 1) :=
    (continuousOn_correctionSource hq n).const_mul c
  have hu (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt (fun y => c * corrected a (residual a q) y n)
        ((I * ((n : ℝ) : ℂ) - (d : ℂ) / (t : ℂ)) *
          (c * corrected a (residual a q) t n) + c * correctionSource a (residual a q) t n) t := by
    convert (corrected_coordinate_ode hq n ht).const_mul c using 1
    dsimp only [d]
    rw [Complex.ofReal_intCast]
    ring
  have hforcing (t : ℝ) (ht : 1 ≤ t) :
      ‖c * correctionSource a (residual a q) t n‖ ≤ C * t ^ (-γ - 1) := by
    rw [hnorm, show -γ - 1 = -(γ + 1) by ring]
    exact hsrc t ht n
  have hbound := scalar_ode_decay hf hu (hγ.trans_le hn) hC hforcing hx
  rw [hnorm, hnorm] at hbound
  have hinit' : modeWeight n ^ s * ‖corrected a (residual a q) 1 n‖ ≤ E := by
    simpa using hinit 1 le_rfl n
  have hd : C / (d - γ) ≤ C / (d₀ - γ) :=
    div_le_div_of_nonneg_left hC (sub_pos.mpr hγ) (sub_le_sub_right hn _)
  exact hbound.trans (mul_le_mul_of_nonneg_right (add_le_add hinit' hd)
    (Real.rpow_nonneg (zero_le_one.trans hx) _))

private theorem decay_le_row {a : ℝ} (ha : 0 < a) {n : ℤ} (hn : n ≠ 0) :
    decay a ≤ decay a * (n : ℝ) ^ 2 := by
  have hpos : 0 < |n| := abs_pos.mpr hn
  have h : (1 : ℤ) ≤ |n| := by omega
  have hr : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h
  have hs : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc
      1 = (1 : ℝ) ^ 2 := by norm_num
      _ ≤ |(n : ℝ)| ^ 2 := pow_le_pow_left₀ zero_le_one hr 2
      _ = _ := sq_abs _
  exact le_mul_of_one_le_right (div_nonneg (by norm_num) ha.le) hs

/-- One iteration of the argument following (20), including recovery of the uncorrected residual. -/
theorem residual_bootstrap {a : ℝ} (ha : 0 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 1 ≤ x → q x 0 = 1)
    {η γ : ℝ} (hr : HasAllPowerBounds (residual a q) η)
    (hγ : γ < decay a) (hη : γ ≤ η + 1) (h3 : γ ≤ 3) :
    HasAllPowerBounds (residual a q) γ := by
  intro s
  obtain ⟨C, hC, hw⟩ := corrected_bound_of_forcing (s := s) hq hr hγ
    (by linarith : γ + 1 ≤ η + 2) (by linarith : γ + 1 ≤ 4)
  have hw' : HasPowerBound (corrected a (residual a q)) s γ := by
    refine ⟨C, hC, fun x hx n => ?_⟩
    by_cases hn : n = 0
    · subst n
      simp only [corrected_at_zero, residual, Pi.sub_apply, hq0 x hx,
        approximation_at_zero, sub_self, norm_zero, mul_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans hx) _)
    · exact hw x hx n (decay_le_row ha hn)
  have ht : HasPowerBound (fun x => (x : ℂ)⁻¹ • T a (residual a q x)) s γ := by
    simpa only [pow_one] using (((hr (s + 2)).T a).inv_power_smul 1).mono_rate
      (by simpa only [Nat.cast_one] using hη)
  have heq : (fun x => corrected a (residual a q) x - (x : ℂ)⁻¹ • T a (residual a q x)) =
      residual a q := by
    funext x
    simp only [corrected, add_sub_cancel_right]
  rw [← heq]
  exact hw'.sub ht

theorem residual_preliminary_decay {a : ℝ} (ha : 0 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 1 ≤ x → q x 0 = 1)
    (hqBound : HasAllPowerBounds q 0) :
    HasAllPowerBounds (residual a q) (min 1 (decay a / 2)) := by
  have hd : 0 < decay a := div_pos (by norm_num) ha
  have hr : HasAllPowerBounds (residual a q) 0 := fun s =>
    (hqBound s).sub (hasPowerBound_approximation a s)
  apply residual_bootstrap ha hq hq0 hr
  · exact (min_le_right _ _).trans_lt (by linarith)
  · simpa only [zero_add] using (min_le_left (1 : ℝ) (decay a / 2))
  · exact (min_le_left _ _).trans (by norm_num)

/-- Subcritical decay strictly faster than two powers, uniformly at every Fourier weight. -/
theorem subcritical_residual_decay {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 1 ≤ x → q x 0 = 1)
    (hqBound : HasAllPowerBounds q 0) :
    ∃ γ : ℝ, 2 < γ ∧ HasAllPowerBounds (residual a q) γ := by
  have hp : 2 < decay a := (lt_div_iff₀ ha).mpr (by linarith)
  have h1 : HasAllPowerBounds (residual a q) 1 := by
    simpa only [min_eq_left (by linarith : 1 ≤ decay a / 2)] using
      residual_preliminary_decay ha hq hq0 hqBound
  have h2 : HasAllPowerBounds (residual a q) 2 :=
    residual_bootstrap ha hq hq0 h1 hp (by norm_num) (by norm_num)
  let γ := (2 + min (decay a) 3) / 2
  have hmin : 2 < min (decay a) 3 := lt_min hp (by norm_num)
  have hγ : γ < min (decay a) 3 := by dsimp [γ]; linarith
  refine ⟨γ, by dsimp [γ]; linarith, residual_bootstrap ha hq hq0 h2 ?_ ?_ ?_⟩
  · exact hγ.trans_le (min_le_left _ _)
  · exact hγ.le.trans ((min_le_right _ _).trans (by norm_num))
  · exact hγ.le.trans (min_le_right _ _)


private noncomputable def approximationTail (a x : ℝ) : Modes :=
  ((x : ℂ)⁻¹) ^ 2 • coefficient a 2 + ((x : ℂ)⁻¹) ^ 3 • coefficient a 3

private theorem hasPowerBound_approximationTail (a : ℝ) (s : ℕ) :
    HasPowerBound (approximationTail a) s 2 := by
  have h2 := (hasPowerBound_const_of_support (coefficient a 2) s 2
    (coefficient_support a 2)).inv_power_smul 2
  have h3 := (hasPowerBound_const_of_support (coefficient a 3) s 3
    (coefficient_support a 3)).inv_power_smul 3
  have h2' : HasPowerBound (fun x => ((x : ℂ)⁻¹) ^ 2 • coefficient a 2) s 2 := by
    simpa only [Nat.cast_ofNat, zero_add] using h2
  exact h2'.add (h3.mono_rate (by norm_num))

private noncomputable def recoveryError (a : ℝ) (q : ℝ → Modes) (x : ℝ) : Modes :=
  approximationTail a x - (x : ℂ)⁻¹ • T a (residual a q x)

private theorem hasPowerBound_recoveryError (a : ℝ) {q : ℝ → Modes} {η : ℝ}
    (hη : η ≤ 1) (hr : HasAllPowerBounds (residual a q) η) (s : ℕ) :
    HasPowerBound (recoveryError a q) s (η + 1) := by
  have ht := ((hr (s + 2)).T a).inv_power_smul 1
  have htail := (hasPowerBound_approximationTail a s).mono_rate (by linarith : η + 1 ≤ 2)
  have htc : HasPowerBound (fun x => ((x : ℂ)⁻¹) • T a (residual a q x)) s (η + 1) := by
    simpa only [pow_one, Nat.cast_one] using ht
  exact htail.sub htc

private theorem recover_coordinate (a : ℝ) (q : ℝ → Modes) (x : ℝ) {n : ℤ} (hn : n ≠ 0) :
    q x n - (x : ℂ)⁻¹ * coefficient a 1 n =
      corrected a (residual a q) x n + recoveryError a q x n := by
  simp only [corrected, recoveryError, approximationTail, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  have hres : residual a q x n = q x n - approximation a x n := rfl
  rw [hres]
  simp only [approximation, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, ite_eq_right hn]
  ring

private theorem decay_lt_two (a : ℝ) (ha1 : 1 < a) : decay a < 2 :=
  (div_lt_iff₀ (by linarith : 0 < a)).mpr (by linarith)

/-- The corrected first mode has a limit after multiplication by the integrating factor. -/
theorem supercritical_first_corrected_limit {a : ℝ} (ha1 : 1 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 1 ≤ x → q x 0 = 1)
    (hqBound : HasAllPowerBounds q 0) :
    ∃ L : ℂ, Tendsto (fun x => scalarIntegratingFactor 1 (decay a) x *
      corrected a (residual a q) x 1) atTop (𝓝 L) := by
  have hp := decay_lt_two a ha1
  have hr : HasAllPowerBounds (residual a q) (decay a / 2) := by
    simpa only [min_eq_right (by linarith : decay a / 2 ≤ 1)] using
      residual_preliminary_decay (by linarith : 0 < a) hq hq0 hqBound
  obtain ⟨C, _, hC⟩ := hasPowerBound_correctionSource a hr (le_refl (decay a / 2 + 2))
    (by linarith : decay a / 2 + 2 ≤ 4) 0
  refine scalar_ode_limit_of_power_forcing (C := C)
    (continuousOn_correctionSource hq 1) (fun x hx => ?_)
    (by linarith : decay a + 1 < decay a / 2 + 2) (fun x hx => ?_)
  · simpa only [Int.cast_one, Complex.ofReal_one, one_pow, mul_one] using corrected_coordinate_ode hq 1 hx
  · simpa only [pow_zero, one_mul] using hC x hx 1

/-- The higher supercritical modes have uniform decay strictly faster than `x⁻ᵖ`. -/
theorem supercritical_higher_decay {a : ℝ} (ha1 : 1 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 1 ≤ x → q x 0 = 1)
    (hqBound : HasAllPowerBounds q 0) :
    ∃ γ : ℝ, decay a < γ ∧ ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 1 ≤ x → ∀ n : ℤ, 2 ≤ |n| → modeWeight n ^ s * ‖q x n‖ ≤ C * x ^ (-γ) := by
  have ha : 0 < a := zero_lt_one.trans ha1
  have hp0 : 0 < decay a := div_pos (by norm_num) ha
  have hp2 := decay_lt_two a ha1
  have hr : HasAllPowerBounds (residual a q) (decay a / 2) := by
    simpa only [min_eq_right (by linarith : decay a / 2 ≤ 1)] using
      residual_preliminary_decay ha hq hq0 hqBound
  let γ := (decay a + min (4 * decay a) (decay a / 2 + 1)) / 2
  have hmin : decay a < min (4 * decay a) (decay a / 2 + 1) := lt_min (by linarith) (by linarith)
  have hγ : γ < min (4 * decay a) (decay a / 2 + 1) := by dsimp [γ]; linarith
  have hγη : γ ≤ decay a / 2 + 1 := hγ.le.trans (min_le_right _ _)
  refine ⟨γ, by dsimp [γ]; linarith, fun s => ?_⟩
  obtain ⟨C, hC, hw⟩ := corrected_bound_of_forcing (s := s) hq hr
    (hγ.trans_le (min_le_left _ _)) (by linarith : γ + 1 ≤ decay a / 2 + 2)
    (by linarith : γ + 1 ≤ 4)
  obtain ⟨D, hD, he⟩ := (hasPowerBound_recoveryError a (by linarith : decay a / 2 ≤ 1) hr s).mono_rate hγη
  refine ⟨C + D, add_nonneg hC hD, fun x hx n hn => ?_⟩
  have hnr : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn
  have hs : 4 * decay a ≤ decay a * (n : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ (2 : ℝ) by norm_num) hnr 2
    rw [sq_abs] at hsq
    norm_num at hsq
    simpa only [mul_comm (4 : ℝ)] using mul_le_mul_of_nonneg_left hsq hp0.le
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  have hout : n < -(1 : ℤ) ∨ (1 : ℤ) < n := by
    by_cases hnneg : n ≤ 0
    · rw [abs_of_nonpos hnneg] at hn
      omega
    · rw [abs_of_nonneg (by omega : 0 ≤ n)] at hn
      omega
  have hsplit := recover_coordinate a q x hn0
  simp only [coefficient_support a 1 n (by simpa using hout), mul_zero, sub_zero] at hsplit
  rw [hsplit]
  calc
    _ ≤ modeWeight n ^ s *
        (‖corrected a (residual a q) x n‖ + ‖recoveryError a q x n‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _)
        (pow_nonneg (zero_le_one.trans (one_le_modeWeight n)) _)
    _ ≤ _ := by rw [mul_add, add_mul]; exact add_le_add (hw x hx n hs) (he x hx n)


/-- Removing the explicit `x⁻¹` term from the original first mode gives the same limit. -/
theorem supercritical_first_mode_limit {a : ℝ} (ha1 : 1 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 1 ≤ x → q x 0 = 1)
    (hqBound : HasAllPowerBounds q 0) :
    ∃ L : ℂ, Tendsto (fun x => scalarIntegratingFactor 1 (decay a) x *
      (q x 1 - (x : ℂ)⁻¹ * coefficient a 1 1)) atTop (𝓝 L) := by
  have ha : 0 < a := zero_lt_one.trans ha1
  have hp := decay_lt_two a ha1
  have hr : HasAllPowerBounds (residual a q) (decay a / 2) := by
    simpa only [min_eq_right (by linarith : decay a / 2 ≤ 1)] using
      residual_preliminary_decay ha hq hq0 hqBound
  obtain ⟨L, hL⟩ := supercritical_first_corrected_limit ha1 hq hq0 hqBound
  obtain ⟨C, _, hC⟩ := hasPowerBound_recoveryError a (by linarith) hr 0
  have hsmall : Tendsto (fun x => scalarIntegratingFactor 1 (decay a) x *
      recoveryError a q x 1) atTop (𝓝 0) := by
    have he : 0 < decay a / 2 + 1 - decay a := by linarith
    have hpow := (tendsto_rpow_neg_atTop he).const_mul C
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hpow)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    rw [norm_mul, norm_scalarIntegratingFactor 1 (decay a) hxpos.le]
    calc
      x ^ decay a * ‖recoveryError a q x 1‖ ≤ x ^ decay a * (C * x ^ (-(decay a / 2 + 1))) :=
        mul_le_mul_of_nonneg_left (by simpa only [pow_zero, one_mul] using hC x hx 1)
          (Real.rpow_nonneg hxpos.le _)
      _ = C * x ^ (-(decay a / 2 + 1 - decay a)) := by
        rw [mul_left_comm, ← Real.rpow_add hxpos]
        congr 2
        ring
  refine ⟨L, ?_⟩
  simpa only [← mul_add, ← recover_coordinate a q _ (by norm_num : (1 : ℤ) ≠ 0), add_zero]
    using hL.add hsmall

end SineBetaBKT.Fourier
