module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exponential maximum inequality used in Lemma 3.1, Step 1.
Construction and submartingale status of the exponential processes are premises. -/

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

/-- Finite-grid Doob inequality in real probability notation. -/
theorem submartingale_finite_maximum_le
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : Filtration ℕ m0} {f : ℕ → Ω → ℝ}
    (hf : Submartingale f 𝒢 μ) (hf0 : 0 ≤ f) {n : ℕ}
    (hexpect : (∫ ω, f n ω ∂μ) ≤ 1) {r : ℝ} (hr : 0 < r) :
    μ.real {ω | ∃ k : ℕ, k ≤ n ∧ r ≤ f k ω} ≤ 1 / r := by
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  let E : Set Ω := {ω | r ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => f k ω)}
  have heq : E = {ω | ∃ k : ℕ, k ≤ n ∧ r ≤ f k ω} := by
    ext ω
    simp only [E, mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
  have h := MeasureTheory.maximal_ineq hf hf0 (ε := ε) n
  have hset : (∫ ω in E, f n ω ∂μ) ≤ 1 :=
    (setIntegral_le_integral (hf.integrable n) (Eventually.of_forall (hf0 n))).trans hexpect
  have hbound : ENNReal.ofReal r * μ E ≤ 1 := by
    calc
      ENNReal.ofReal r * μ E = (ε : ℝ≥0∞) * μ E := by rw [ENNReal.coe_nnreal_eq]; rfl
      _ ≤ ENNReal.ofReal (∫ ω in E, f n ω ∂μ) := h
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hset
      _ = 1 := by norm_num
  have hreal := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hbound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_one] at hreal
  rw [← heq]
  apply (le_div_iff₀ hr).mpr
  simpa only [Measure.real, mul_comm] using hreal

noncomputable def exponentialProcess {Ω : Type*} (M Q : ℕ → Ω → ℝ) (lam : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  Real.exp (lam * M k ω - lam ^ 2 * Q k ω / 2)

/-- One-sided exponential bound on a finite deterministic grid. -/
theorem exponential_finite_grid_one_sided
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M Q : ℕ → Ω → ℝ} {lam A B : ℝ} {n : ℕ} (hlam : 0 < lam)
    {𝒢 : Filtration ℕ m0} (hsub : Submartingale (exponentialProcess M Q lam) 𝒢 μ)
    (hexpect : (∫ ω, exponentialProcess M Q lam n ω ∂μ) ≤ 1)
    (hQ : ∀ᵐ ω ∂μ, ∀ k, k ≤ n → Q k ω ≤ Q n ω) :
    μ.real {ω | (∃ k : ℕ, k ≤ n ∧ A ≤ M k ω) ∧ Q n ω ≤ B} ≤
      Real.exp (-lam * A + lam ^ 2 * B / 2) := by
  let r : ℝ := Real.exp (lam * A - lam ^ 2 * B / 2)
  have hr : 0 < r := Real.exp_pos _
  have hmax := submartingale_finite_maximum_le hsub
    (fun k ω => (Real.exp_pos _).le) hexpect hr
  have hsubevent : {ω | (∃ k : ℕ, k ≤ n ∧ A ≤ M k ω) ∧ Q n ω ≤ B} ≤ᵐ[μ]
      {ω | ∃ k : ℕ, k ≤ n ∧ r ≤ exponentialProcess M Q lam k ω} := by
    filter_upwards [hQ] with ω hω
    rintro ⟨⟨k, hk, hM⟩, hQB⟩
    refine ⟨k, hk, ?_⟩
    apply Real.exp_le_exp.mpr
    have hMk := mul_le_mul_of_nonneg_left hM hlam.le
    have hQk := hω k hk |>.trans hQB
    have hQmul := mul_le_mul_of_nonneg_left hQk (sq_nonneg lam)
    nlinarith
  apply (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsubevent)).trans
  apply hmax.trans_eq
  dsimp [r]
  rw [one_div, ← Real.exp_neg]
  congr 1
  ring

/-- The source constant, optimized at lam=A/B, for the one-sided finite maximum. -/
theorem exponential_finite_grid_one_sided_optimal
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M Q : ℕ → Ω → ℝ} {A B : ℝ} {n : ℕ} (hA : 0 < A) (hB : 0 < B)
    {𝒢 : Filtration ℕ m0} (hsub : Submartingale (exponentialProcess M Q (A / B)) 𝒢 μ)
    (hexpect : (∫ ω, exponentialProcess M Q (A / B) n ω ∂μ) ≤ 1)
    (hQ : ∀ᵐ ω ∂μ, ∀ k, k ≤ n → Q k ω ≤ Q n ω) :
    μ.real {ω | (∃ k : ℕ, k ≤ n ∧ A ≤ M k ω) ∧ Q n ω ≤ B} ≤
      Real.exp (-A ^ 2 / (2 * B)) := by
  have h := exponential_finite_grid_one_sided (A := A) (B := B) (div_pos hA hB) hsub hexpect hQ
  apply h.trans_eq
  congr 1
  field_simp
  ring

/-- The exact two-sided source maximum estimate on a finite deterministic grid. -/
theorem exponential_finite_grid_maximum
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M Q : ℕ → Ω → ℝ} {A B : ℝ} {n : ℕ} (hA : 0 < A) (hB : 0 < B)
    {𝒢plus 𝒢minus : Filtration ℕ m0}
    (hplus : Submartingale (exponentialProcess M Q (A / B)) 𝒢plus μ)
    (hminus : Submartingale (exponentialProcess (fun k ω => -M k ω) Q (A / B)) 𝒢minus μ)
    (heplus : (∫ ω, exponentialProcess M Q (A / B) n ω ∂μ) ≤ 1)
    (heminus : (∫ ω, exponentialProcess (fun k ω => -M k ω) Q (A / B) n ω ∂μ) ≤ 1)
    (hQ : ∀ᵐ ω ∂μ, ∀ k, k ≤ n → Q k ω ≤ Q n ω) :
    μ.real {ω | (∃ k : ℕ, k ≤ n ∧ A ≤ |M k ω|) ∧ Q n ω ≤ B} ≤
      2 * Real.exp (-A ^ 2 / (2 * B)) := by
  have hp := exponential_finite_grid_one_sided_optimal hA hB hplus heplus hQ
  have hm := exponential_finite_grid_one_sided_optimal hA hB hminus heminus hQ
  let Ep : Set Ω := {ω | (∃ k : ℕ, k ≤ n ∧ A ≤ M k ω) ∧ Q n ω ≤ B}
  let Em : Set Ω := {ω | (∃ k : ℕ, k ≤ n ∧ A ≤ -M k ω) ∧ Q n ω ≤ B}
  have hsub : {ω | (∃ k : ℕ, k ≤ n ∧ A ≤ |M k ω|) ∧ Q n ω ≤ B} ⊆ Ep ∪ Em := by
    rintro ω ⟨⟨k, hk, hM⟩, hQB⟩
    rcases le_abs.mp hM with hM | hM
    · exact Or.inl ⟨⟨k, hk, hM⟩, hQB⟩
    · exact Or.inr ⟨⟨k, hk, hM⟩, hQB⟩
  have hu := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le (μ := μ) Ep Em)
  dsimp [Ep, Em] at hu
  linarith

/-- Dyadic grids, stopped at the terminal time to define a process on all naturals. -/
noncomputable def dyadicTime (n k : ℕ) : ℝ := min ((k : ℝ) / (2 : ℝ) ^ n) 1

theorem dyadicTime_mem (n k : ℕ) : dyadicTime n k ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_min (div_nonneg (Nat.cast_nonneg k) (pow_nonneg (by norm_num) _)) zero_le_one
  · exact min_le_right _ _

@[simp] theorem dyadicTime_terminal (n : ℕ) : dyadicTime n (2 ^ n) = 1 := by
  simp [dyadicTime]

@[simp] theorem dyadicTime_double (n k : ℕ) : dyadicTime (n + 1) (2 * k) = dyadicTime n k := by
  unfold dyadicTime
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

private theorem dyadic_floor_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ⌊t * (2 : ℝ) ^ n⌋₊ ≤ 2 ^ n := by
  have hfloor := Nat.floor_le (mul_nonneg ht.1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n))
  have hbound := mul_le_mul_of_nonneg_right ht.2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
  have hreal : (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, one_mul] using hfloor.trans hbound
  exact_mod_cast hreal

private theorem dyadic_approximation_tendsto {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => dyadicTime n ⌊t * (2 : ℝ) ^ n⌋₊) atTop (nhds t) := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have h := ((tendsto_nat_floor_mul_div_atTop ht.1).comp hpow).min
    (tendsto_const_nhds (x := (1 : ℝ)))
  simpa only [Function.comp_def, min_eq_left ht.2, dyadicTime] using h

/-- Named exponential-process premise on each dyadic grid.
No martingale construction, localization, or SDE theorem is hidden in this input. -/
def HasDyadicExponentialInput
    {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) (M Q : ℝ → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (lam : ℝ), 0 < lam → ∃ 𝒢plus 𝒢minus : Filtration ℕ m0,
    Submartingale (exponentialProcess (fun k => M (dyadicTime n k))
      (fun k => Q (dyadicTime n k)) lam) 𝒢plus μ ∧
    Submartingale (exponentialProcess (fun k ω => -M (dyadicTime n k) ω)
      (fun k => Q (dyadicTime n k)) lam) 𝒢minus μ ∧
    (∫ ω, exponentialProcess (fun k => M (dyadicTime n k))
      (fun k => Q (dyadicTime n k)) lam (2 ^ n) ω ∂μ) ≤ 1 ∧
    (∫ ω, exponentialProcess (fun k ω => -M (dyadicTime n k) ω)
      (fun k => Q (dyadicTime n k)) lam (2 ^ n) ω ∂μ) ≤ 1

/-- The strict continuous-time event is detected by the increasing dyadic grids. -/
theorem exponential_continuous_maximum_strict
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M Q : ℝ → Ω → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hM : ∀ᵐ ω ∂μ, ContinuousOn (fun t => M t ω) (Icc 0 1))
    (hQ : ∀ᵐ ω ∂μ, MonotoneOn (fun t => Q t ω) (Icc 0 1))
    (hexp : HasDyadicExponentialInput μ M Q) :
    μ.real {ω | (∃ t ∈ Icc (0 : ℝ) 1, A < |M t ω|) ∧ Q 1 ω ≤ B} ≤
      2 * Real.exp (-A ^ 2 / (2 * B)) := by
  let E : ℕ → Set Ω := fun n =>
    {ω | (∃ k : ℕ, k ≤ 2 ^ n ∧ A ≤ |M (dyadicTime n k) ω|) ∧ Q 1 ω ≤ B}
  have hbound (n : ℕ) : μ.real (E n) ≤ 2 * Real.exp (-A ^ 2 / (2 * B)) := by
    obtain ⟨𝒢p, 𝒢m, hp, hm, hep, hem⟩ := hexp n (A / B) (div_pos hA hB)
    have h := exponential_finite_grid_maximum hA hB hp hm hep hem (hQ.mono (fun ω hω k _ => by
      rw [dyadicTime_terminal]
      exact hω (dyadicTime_mem n k) ⟨zero_le_one, le_rfl⟩ (dyadicTime_mem n k).2))
    simpa only [dyadicTime_terminal, E] using h
  have hmono : Monotone E := by
    apply monotone_nat_of_le_succ
    intro n ω hω
    rcases hω with ⟨⟨k, hk, hM⟩, hQB⟩
    refine ⟨⟨2 * k, ?_, ?_⟩, hQB⟩
    · calc
        2 * k ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hk
        _ = 2 ^ (n + 1) := by rw [pow_succ]; omega
    · simpa only [dyadicTime_double] using hM
  have hdetect : {ω | (∃ t ∈ Icc (0 : ℝ) 1, A < |M t ω|) ∧ Q 1 ω ≤ B} ≤ᵐ[μ] (⋃ n, E n) := by
    filter_upwards [hM] with ω hω
    rintro ⟨⟨t, ht, hAt⟩, hQB⟩
    have htend : Tendsto (fun n : ℕ => dyadicTime n ⌊t * (2 : ℝ) ^ n⌋₊)
        atTop (nhdsWithin t (Icc 0 1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨dyadic_approximation_tendsto ht,
        Eventually.of_forall (fun n => dyadicTime_mem n _)⟩
    have hlim := ((hω t ht).norm.tendsto).comp htend
    have hev : ∀ᶠ n : ℕ in atTop, A < |M (dyadicTime n ⌊t * (2 : ℝ) ^ n⌋₊) ω| := by
      simpa only [Real.norm_eq_abs, Function.comp_def] using hlim.eventually (lt_mem_nhds hAt)
    obtain ⟨n, hn⟩ := hev.exists
    exact mem_iUnion.mpr ⟨n, ⟨⟨_, dyadic_floor_le ht n, hn.le⟩, hQB⟩⟩
  have hμ (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (2 * Real.exp (-A ^ 2 / (2 * B))) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hunion : μ (⋃ n, E n) ≤ ENNReal.ofReal (2 * Real.exp (-A ^ 2 / (2 * B))) := by
    rw [hmono.measure_iUnion]
    exact iSup_le hμ
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hunion
  have hreal' : μ.real (⋃ n, E n) ≤ 2 * Real.exp (-A ^ 2 / (2 * B)) := by
    have hconst : 0 ≤ 2 * Real.exp (-A ^ 2 / (2 * B)) := by positivity
    simpa only [Measure.real, ENNReal.toReal_ofReal hconst] using hreal
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hdetect)).trans hreal'

/-- The source continuous maximum estimate, including the non-strict threshold.
For continuous paths the event is equivalent to the usual compact-interval maximum event. -/
theorem exponential_continuous_maximum
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M Q : ℝ → Ω → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hM : ∀ᵐ ω ∂μ, ContinuousOn (fun t => M t ω) (Icc 0 1))
    (hQ : ∀ᵐ ω ∂μ, MonotoneOn (fun t => Q t ω) (Icc 0 1))
    (hexp : HasDyadicExponentialInput μ M Q) :
    μ.real {ω | (∃ t ∈ Icc (0 : ℝ) 1, A ≤ |M t ω|) ∧ Q 1 ω ≤ B} ≤
      2 * Real.exp (-A ^ 2 / (2 * B)) := by
  have hcont : Continuous (fun a : ℝ => 2 * Real.exp (-a ^ 2 / (2 * B))) := by fun_prop
  have hlim := hcont.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := A) (s := Iio A))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  have hpos : ∀ᶠ a : ℝ in nhdsWithin A (Iio A), 0 < a :=
    (lt_mem_nhds hA).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hpos] with a haA ha0
  have hsub : {ω | (∃ t ∈ Icc (0 : ℝ) 1, A ≤ |M t ω|) ∧ Q 1 ω ≤ B} ⊆
      {ω | (∃ t ∈ Icc (0 : ℝ) 1, a < |M t ω|) ∧ Q 1 ω ≤ B} := by
    rintro ω ⟨⟨t, ht, hAt⟩, hQB⟩
    exact ⟨⟨t, ht, lt_of_lt_of_le haA hAt⟩, hQB⟩
  exact (measureReal_mono hsub).trans (exponential_continuous_maximum_strict ha0 hB hM hQ hexp)

noncomputable def unitIntervalMaximumAbs {Ω : Type*} (M : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  sSup ((fun t : ℝ => |M t ω|) '' Icc (0 : ℝ) 1)

/-- Compactness identifies the supremum event with an attained maximum. -/
theorem unitIntervalMaximumAbs_ge_iff
    {Ω : Type*} {M : ℝ → Ω → ℝ} {ω : Ω}
    (hM : ContinuousOn (fun t => M t ω) (Icc 0 1)) (A : ℝ) :
    A ≤ unitIntervalMaximumAbs M ω ↔ ∃ t ∈ Icc (0 : ℝ) 1, A ≤ |M t ω| := by
  have hcont : ContinuousOn (fun t => |M t ω|) (Icc (0 : ℝ) 1) := by
    simpa only [Real.norm_eq_abs] using hM.norm
  have hcompact := isCompact_Icc.image_of_continuousOn hcont
  have hne : ((fun t : ℝ => |M t ω|) '' Icc (0 : ℝ) 1).Nonempty :=
    ⟨|M 0 ω|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  constructor
  · intro hA
    obtain ⟨t, ht, heq⟩ := hcompact.sSup_mem hne
    exact ⟨t, ht, by simpa only [unitIntervalMaximumAbs, ← heq] using hA⟩
  · rintro ⟨t, ht, hAt⟩
    exact hAt.trans (le_csSup hcompact.bddAbove ⟨t, ht, rfl⟩)

/-- Literal supremum form of the source exponential martingale maximum estimate. -/
theorem exponential_continuous_supremum
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M Q : ℝ → Ω → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hM : ∀ᵐ ω ∂μ, ContinuousOn (fun t => M t ω) (Icc 0 1))
    (hQ : ∀ᵐ ω ∂μ, MonotoneOn (fun t => Q t ω) (Icc 0 1))
    (hexp : HasDyadicExponentialInput μ M Q) :
    μ.real {ω | A ≤ unitIntervalMaximumAbs M ω ∧ Q 1 ω ≤ B} ≤
      2 * Real.exp (-A ^ 2 / (2 * B)) := by
  have heq : {ω | A ≤ unitIntervalMaximumAbs M ω ∧ Q 1 ω ≤ B} =ᵐ[μ]
      {ω | (∃ t ∈ Icc (0 : ℝ) 1, A ≤ |M t ω|) ∧ Q 1 ω ≤ B} := by
    filter_upwards [hM] with ω hω
    exact propext (and_congr_left' (unitIntervalMaximumAbs_ge_iff hω A))
  rw [measureReal_congr heq]
  exact exponential_continuous_maximum hA hB hM hQ hexp

end SineBetaBKT
