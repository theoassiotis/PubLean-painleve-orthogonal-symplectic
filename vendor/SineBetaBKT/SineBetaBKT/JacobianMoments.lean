module

public import SineBetaBKT.ExponentialMartingaleTail
public import SineBetaBKT.OccupationInverseMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform Jacobian moments from the standard log-Jacobian representation.
The variational SDE and its logarithmic Itô formula are explicit remaining
source inputs. The martingale maximum and Gaussian-tail integration are proved. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SineBetaBKT
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

/-- Gaussian upper tails imply uniform exponential moments of every
nonnegative real order. -/
theorem uniform_exponential_moments_of_gaussian_tail
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ι → Ω → ℝ) (hYm : ∀ i, Measurable (Y i))
    (hY0 : ∀ i ω, 0 ≤ Y i ω)
    (htail : ∀ (i : ι) (n : ℕ), μ.real {ω | (n : ℝ) ≤ Y i ω} ≤
      2 * Real.exp (-((n : ℝ) ^ 2) / 2))
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => Real.exp (r * Y i ω)) μ ∧
      (∫ ω, Real.exp (r * Y i ω) ∂μ) ≤ C := by
  let K : ℝ := 2 * Real.exp (r + (r + 1) ^ 2 / 2)
  let b : ℕ → ℝ := fun n => K * Real.exp (-(n : ℝ))
  have hb : Summable b := by
    have h := Real.summable_pow_mul_exp_neg_nat_mul 0 (by norm_num : (0 : ℝ) < 1)
    simp only [pow_zero, one_mul, neg_one_mul] at h
    exact h.mul_left K
  have hb0 n : 0 ≤ b n := by dsimp [b, K]; positivity
  let C : ℝ := ∑' n, b n
  have hC : 0 ≤ C := tsum_nonneg hb0
  refine ⟨C, hC, ?_⟩
  intro i
  let A : ℕ → Set Ω := fun n => {ω | (n : ℝ) ≤ Y i ω}
  let F : ℕ → Ω → ℝ≥0∞ := fun n => (A n).indicator
    (fun _ => ENNReal.ofReal (Real.exp (r * ((n : ℝ) + 1))))
  have hA n : MeasurableSet (A n) := measurableSet_le measurable_const (hYm i)
  have hF n : Measurable (F n) := measurable_const.indicator (hA n)
  have hpoint ω : ENNReal.ofReal (Real.exp (r * Y i ω)) ≤ ∑' n, F n ω := by
    let n := ⌊Y i ω⌋₊
    have hn : (n : ℝ) ≤ Y i ω := Nat.floor_le (hY0 i ω)
    have hlt : Y i ω < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hr)
    calc
      _ ≤ ENNReal.ofReal (Real.exp (r * ((n : ℝ) + 1))) := ENNReal.ofReal_le_ofReal hp
      _ = F n ω := by simp [F, A, hn]
      _ ≤ ∑' n, F n ω := ENNReal.le_tsum (f := fun n => F n ω) n
  have hbound (n : ℕ) : Real.exp (r * ((n : ℝ) + 1)) *
      (2 * Real.exp (-((n : ℝ) ^ 2) / 2)) ≤ b n := by
    dsimp only [b, K]
    rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ((n : ℝ) - (r + 1))]
  have hFn n : (∫⁻ ω, F n ω ∂μ) ≤ ENNReal.ofReal (b n) := by
    have hμ : μ (A n) ≤ ENNReal.ofReal (2 * Real.exp (-((n : ℝ) ^ 2) / 2)) := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (htail i n)
    calc
      _ = ENNReal.ofReal (Real.exp (r * ((n : ℝ) + 1))) * μ (A n) := by
        simp [F, lintegral_indicator (hA n)]
      _ ≤ ENNReal.ofReal (Real.exp (r * ((n : ℝ) + 1))) *
          ENNReal.ofReal (2 * Real.exp (-((n : ℝ) ^ 2) / 2)) := by
        simpa only [mul_comm] using mul_le_mul_left hμ
          (ENNReal.ofReal (Real.exp (r * ((n : ℝ) + 1))))
      _ = ENNReal.ofReal (Real.exp (r * ((n : ℝ) + 1)) *
          (2 * Real.exp (-((n : ℝ) ^ 2) / 2))) := by rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hbound n)
  have hlin : (∫⁻ ω, ENNReal.ofReal (Real.exp (r * Y i ω)) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ ω, ∑' n, F n ω ∂μ := lintegral_mono hpoint
      _ = ∑' n, ∫⁻ ω, F n ω ∂μ := lintegral_tsum (fun n => (hF n).aemeasurable)
      _ ≤ ∑' n, ENNReal.ofReal (b n) := ENNReal.tsum_le_tsum hFn
      _ = ENNReal.ofReal C := (ENNReal.ofReal_tsum_of_nonneg hb0 hb).symm
  have hm : Measurable (fun ω => Real.exp (r * Y i ω)) := (hYm i).const_mul r |>.exp
  have hi : Integrable (fun ω => Real.exp (r * Y i ω)) μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Real.exp_nonneg _)]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Real.exp_nonneg _)
    hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hC)

noncomputable def unitIntervalSup {Ω : Type*} (f : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  sSup ((fun t => f t ω) '' Icc (0 : ℝ) 1)

noncomputable def dyadicIntervalSup {Ω : Type*} (f : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨆ n : ℕ, ⨆ k : ℕ, f (dyadicTime n k) ω

private lemma jacobian_dyadic_approximation_tendsto {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => dyadicTime n ⌊t * (2 : ℝ) ^ n⌋₊) atTop (nhds t) := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have h := ((tendsto_nat_floor_mul_div_atTop ht.1).comp hpow).min
    (tendsto_const_nhds (x := (1 : ℝ)))
  simpa only [Function.comp_def, min_eq_left ht.2, dyadicTime] using h

/-- Continuity identifies the full compact-interval supremum with a countable
supremum of deterministic evaluations. -/
theorem unitIntervalSup_eq_dyadic
    {Ω : Type*} {f : ℝ → Ω → ℝ} {ω : Ω}
    (hc : ContinuousOn (fun t => f t ω) (Icc 0 1)) :
    unitIntervalSup f ω = dyadicIntervalSup f ω := by
  let S := (fun t => f t ω) '' Icc (0 : ℝ) 1
  have hs : IsCompact S := isCompact_Icc.image_of_continuousOn hc
  have hne : S.Nonempty := ⟨f 0 ω, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hgrid n k : f (dyadicTime n k) ω ≤ unitIntervalSup f ω :=
    le_csSup hs.bddAbove ⟨dyadicTime n k, dyadicTime_mem n k, rfl⟩
  have hbi n : BddAbove (range fun k : ℕ => f (dyadicTime n k) ω) :=
    ⟨unitIntervalSup f ω, by rintro _ ⟨k, rfl⟩; exact hgrid n k⟩
  have hinner n : (⨆ k : ℕ, f (dyadicTime n k) ω) ≤ unitIntervalSup f ω :=
    ciSup_le fun k => hgrid n k
  have hbo : BddAbove (range fun n : ℕ => ⨆ k : ℕ, f (dyadicTime n k) ω) :=
    ⟨unitIntervalSup f ω, by rintro _ ⟨n, rfl⟩; exact hinner n⟩
  have hle n k : f (dyadicTime n k) ω ≤ dyadicIntervalSup f ω :=
    (le_ciSup (hbi n) k).trans (le_ciSup hbo n)
  apply le_antisymm
  · apply csSup_le hne
    rintro _ ⟨t, ht, rfl⟩
    have htend : Tendsto (fun n : ℕ => dyadicTime n ⌊t * (2 : ℝ) ^ n⌋₊)
        atTop (nhdsWithin t (Icc 0 1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨jacobian_dyadic_approximation_tendsto ht,
        Eventually.of_forall fun n => dyadicTime_mem n _⟩
    exact le_of_tendsto ((hc t ht).tendsto.comp htend)
      (Eventually.of_forall fun n => hle n _)
  · exact ciSup_le fun n => hinner n

lemma dyadicIntervalSup_measurable
    {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → Ω → ℝ)
    (hm : ∀ t, Measurable (f t)) : Measurable (dyadicIntervalSup f) :=
  Measurable.iSup fun n => Measurable.iSup fun k => hm (dyadicTime n k)

lemma unitIntervalSup_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (f : ℝ → Ω → ℝ)
    (hm : ∀ t, Measurable (f t))
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => f t ω) (Icc 0 1)) :
    AEMeasurable (unitIntervalSup f) μ :=
  (dyadicIntervalSup_measurable f hm).aemeasurable.congr
    (hc.mono fun _ h => (unitIntervalSup_eq_dyadic h).symm)

/-- A measurable nonnegative version of the compact martingale maximum. -/
noncomputable def nonnegativeDyadicMaximum {Ω : Type*} (M : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  max 0 (dyadicIntervalSup (fun t ω => |M t ω|) ω)

lemma nonnegativeDyadicMaximum_eq
    {Ω : Type*} {M : ℝ → Ω → ℝ} {ω : Ω}
    (hc : ContinuousOn (fun t => M t ω) (Icc 0 1)) :
    nonnegativeDyadicMaximum M ω = unitIntervalMaximumAbs M ω := by
  have ha : ContinuousOn (fun t => |M t ω|) (Icc 0 1) := by
    simpa only [Real.norm_eq_abs] using hc.norm
  have he := unitIntervalSup_eq_dyadic (f := fun t ω => |M t ω|) (ω := ω) ha
  have h0 : 0 ≤ unitIntervalMaximumAbs M ω := by
    exact (abs_nonneg (M 0 ω)).trans (le_csSup
      (isCompact_Icc.image_of_continuousOn ha).bddAbove
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  change max 0 (dyadicIntervalSup (fun t ω => |M t ω|) ω) = _
  rw [← he]
  exact max_eq_right h0

/-- Bracket one and the checked maximal inequality give uniform exponential
moments of the continuous martingale maximum. -/
theorem uniform_martingale_maximum_exponential_moments
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M Q : ι → ℝ → Ω → ℝ)
    (hMm : ∀ i t, Measurable (M i t))
    (hMc : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun t => M i t ω) (Icc 0 1))
    (hQm : ∀ i, ∀ᵐ ω ∂μ, MonotoneOn (fun t => Q i t ω) (Icc 0 1))
    (hQ1 : ∀ i, Q i 1 =ᵐ[μ] fun _ => 1)
    (hExp : ∀ i, HasDyadicExponentialInput μ (M i) (Q i))
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => Real.exp (r * nonnegativeDyadicMaximum (M i) ω)) μ ∧
      (∫ ω, Real.exp (r * nonnegativeDyadicMaximum (M i) ω) ∂μ) ≤ C := by
  apply uniform_exponential_moments_of_gaussian_tail
    (fun i => nonnegativeDyadicMaximum (M i))
    (fun i => measurable_const.max (dyadicIntervalSup_measurable _
      (fun t => by simpa only [Real.norm_eq_abs] using (hMm i t).norm)))
    (fun _ _ => le_max_left _ _)
    ?_ r hr
  intro i n
  by_cases hn : n = 0
  · subst n
    simpa using measureReal_le_one.trans (by norm_num : (1 : ℝ) ≤ 2)
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsub : {ω | (n : ℝ) ≤ nonnegativeDyadicMaximum (M i) ω} ≤ᵐ[μ]
        {ω | (n : ℝ) ≤ unitIntervalMaximumAbs (M i) ω ∧ Q i 1 ω ≤ 1} := by
      filter_upwards [hMc i, hQ1 i] with ω hc hq
      intro hω
      exact ⟨by simpa only [nonnegativeDyadicMaximum_eq hc] using hω, hq.le⟩
    have hmono : μ.real {ω | (n : ℝ) ≤ nonnegativeDyadicMaximum (M i) ω} ≤
        μ.real {ω | (n : ℝ) ≤ unitIntervalMaximumAbs (M i) ω ∧ Q i 1 ω ≤ 1} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    exact hmono.trans (by
      simpa using exponential_continuous_supremum hnpos (by norm_num : (0 : ℝ) < 1)
        (hMc i) (hQm i) (hExp i))

/-- The actual positive Jacobian bound on the compact source time interval. -/
noncomputable def unitIntervalJacobianBound {Ω : Type*} (J : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  max 0 (unitIntervalSup (fun t ω => max (J t ω) (J t ω)⁻¹) ω)

lemma unitIntervalJacobianBound_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (J : ℝ → Ω → ℝ)
    (hm : ∀ t, Measurable (J t))
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => J t ω) (Icc 0 1))
    (hp : ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, 0 < J t ω) :
    AEMeasurable (unitIntervalJacobianBound J) μ := by
  apply aemeasurable_const.max
  apply unitIntervalSup_aemeasurable
  · intro t
    exact (hm t).max (hm t).inv
  · filter_upwards [hc, hp] with ω hω hpω
    exact hω.sup (hω.inv₀ fun t ht => ne_of_gt (hpω t ht))

/-- The named log-Jacobian formula gives an exponential envelope for the
supremum of both J and its reciprocal. -/
theorem unitIntervalJacobianBound_le_of_log_formula
    {Ω : Type*} {J M A : ℝ → Ω → ℝ} {ω : Ω} {D : ℝ}
    (hMc : ContinuousOn (fun t => M t ω) (Icc 0 1))
    (hJpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < J t ω)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, |A t ω| ≤ D)
    (hlog : ∀ t ∈ Icc (0 : ℝ) 1, Real.log (J t ω) = A t ω + M t ω) :
    unitIntervalJacobianBound J ω ≤ Real.exp (D + nonnegativeDyadicMaximum M ω) := by
  have ha : ContinuousOn (fun t => |M t ω|) (Icc 0 1) := by
    simpa only [Real.norm_eq_abs] using hMc.norm
  have hM t (ht : t ∈ Icc (0 : ℝ) 1) : |M t ω| ≤ nonnegativeDyadicMaximum M ω := by
    rw [nonnegativeDyadicMaximum_eq hMc]
    exact le_csSup (isCompact_Icc.image_of_continuousOn ha).bddAbove ⟨t, ht, rfl⟩
  have hl t (ht : t ∈ Icc (0 : ℝ) 1) : |Real.log (J t ω)| ≤ D + nonnegativeDyadicMaximum M ω := by
    rw [hlog t ht]
    exact (abs_add_le _ _).trans (add_le_add (hA t ht) (hM t ht))
  apply max_le (Real.exp_nonneg _)
  apply csSup_le (show ((fun t => max (J t ω) (J t ω)⁻¹) '' Icc (0 : ℝ) 1).Nonempty from
    ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  apply max_le
  · calc
      J t ω = Real.exp (Real.log (J t ω)) := (Real.exp_log (hJpos t ht)).symm
      _ ≤ _ := Real.exp_le_exp.mpr ((le_abs_self _).trans (hl t ht))
  · calc
      (J t ω)⁻¹ = Real.exp (-Real.log (J t ω)) := by
        rw [Real.exp_neg, Real.exp_log (hJpos t ht)]
      _ ≤ _ := Real.exp_le_exp.mpr ((neg_le_abs _).trans (hl t ht))

/-- All positive Jacobian-bound moments are uniform once the first-variation
logarithmic formula has bounded drift and a unit-bracket martingale. -/
theorem uniform_jacobian_moments_of_log_formula
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (J M Q A : ι → ℝ → Ω → ℝ) (D : ℝ)
    (hJm : ∀ i t, Measurable (J i t))
    (hJc : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun t => J i t ω) (Icc 0 1))
    (hJpos : ∀ i, ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, 0 < J i t ω)
    (hMm : ∀ i t, Measurable (M i t))
    (hMc : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun t => M i t ω) (Icc 0 1))
    (hQm : ∀ i, ∀ᵐ ω ∂μ, MonotoneOn (fun t => Q i t ω) (Icc 0 1))
    (hQ1 : ∀ i, Q i 1 =ᵐ[μ] fun _ => 1)
    (hExp : ∀ i, HasDyadicExponentialInput μ (M i) (Q i))
    (hA : ∀ i, ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, |A i t ω| ≤ D)
    (hlog : ∀ i, ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1,
      Real.log (J i t ω) = A i t ω + M i t ω) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => unitIntervalJacobianBound (J i) ω ^ m) μ ∧
      (∫ ω, unitIntervalJacobianBound (J i) ω ^ m ∂μ) ≤ C := by
  intro m
  obtain ⟨C, hC, hMom⟩ := uniform_martingale_maximum_exponential_moments M Q hMm hMc hQm hQ1 hExp
    (m : ℝ) (Nat.cast_nonneg m)
  refine ⟨Real.exp ((m : ℝ) * D) * C, by positivity, ?_⟩
  intro i
  have hm := (unitIntervalJacobianBound_aemeasurable (J i) (hJm i) (hJc i) (hJpos i)).aestronglyMeasurable.pow m
  have hG := (hMom i).1.const_mul (Real.exp ((m : ℝ) * D))
  have hdom : ∀ᵐ ω ∂μ, unitIntervalJacobianBound (J i) ω ^ m ≤
      Real.exp ((m : ℝ) * D) * Real.exp ((m : ℝ) * nonnegativeDyadicMaximum (M i) ω) := by
    filter_upwards [hMc i, hJpos i, hA i, hlog i] with ω hmc hj ha hl
    have h := pow_le_pow_left₀ (le_max_left 0 _) (unitIntervalJacobianBound_le_of_log_formula hmc hj ha hl) m
    rwa [← Real.exp_nat_mul, mul_add, Real.exp_add] at h
  have hi := hG.mono' hm (hdom.mono fun ω h => by
    change ‖unitIntervalJacobianBound (J i) ω ^ m‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg
      (show 0 ≤ unitIntervalJacobianBound (J i) ω from le_max_left 0 _) m)]
    exact h)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, Real.exp ((m : ℝ) * D) * Real.exp ((m : ℝ) * nonnegativeDyadicMaximum (M i) ω) ∂μ :=
      integral_mono_ae hi hG hdom
    _ = Real.exp ((m : ℝ) * D) * ∫ ω, Real.exp ((m : ℝ) * nonnegativeDyadicMaximum (M i) ω) ∂μ :=
      integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hMom i).2 (Real.exp_nonneg _)

/-- For a positive continuous Jacobian the actual supremum is at least one,
and the nonnegative convention in the measurable definition is redundant. -/
theorem unitIntervalJacobianBound_eq_sup_and_one_le
    {Ω : Type*} {J : ℝ → Ω → ℝ} {ω : Ω}
    (hc : ContinuousOn (fun t => J t ω) (Icc 0 1))
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < J t ω) :
    unitIntervalJacobianBound J ω = unitIntervalSup (fun t ω => max (J t ω) (J t ω)⁻¹) ω ∧
      1 ≤ unitIntervalJacobianBound J ω := by
  have hcont := hc.sup (hc.inv₀ fun t ht => ne_of_gt (hp t ht))
  have h0 := hp 0 ⟨le_rfl, zero_le_one⟩
  have hmax : 1 ≤ max (J 0 ω) (J 0 ω)⁻¹ := by
    by_cases h : 1 ≤ J 0 ω
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ h0).mpr (le_of_not_ge h)).trans (le_max_right _ _)
  have hsup : max (J 0 ω) (J 0 ω)⁻¹ ≤
      unitIntervalSup (fun t ω => max (J t ω) (J t ω)⁻¹) ω :=
    le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hsup1 := hmax.trans hsup
  have he : unitIntervalJacobianBound J ω =
      unitIntervalSup (fun t ω => max (J t ω) (J t ω)⁻¹) ω :=
    max_eq_right (zero_le_one.trans hsup1)
  exact ⟨he, he ▸ hsup1⟩

end SineBetaBKT
