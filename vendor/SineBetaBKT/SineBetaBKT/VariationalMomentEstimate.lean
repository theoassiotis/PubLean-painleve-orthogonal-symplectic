module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MatrixBougerol.ContinuousPredictableL2
public import MatrixBougerol.L2PicardMomentProfile
public import LaguerreEvolution.Internal.CountableMartingaleMaximal
import Mathlib.Tactic

/-! Finite-horizon maximal moment estimates for actual scalar canonical
stochastic equations. Weighted Doob tails are integrated before application to
canonical Itô processes; no maximal-moment conclusion is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal

namespace SineBetaBKT.VariationalMomentEstimate

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrating the weighted weak maximal inequality gives the genuine L²
Doob estimate. The change of measure avoids an extra Hölder/Fubini premise. -/
theorem square_moment_le_of_weighted_tail (F Y : Ω → ℝ)
    (hFm : Measurable F) (hYm : Measurable Y)
    (hF0 : ∀ ω, 0 ≤ F ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hF2 : MemLp F 2 P) (hY2 : MemLp Y 2 P)
    (hweak : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r * P {ω | r ≤ F ω} ≤
        ENNReal.ofReal (∫ ω in {ω | r ≤ F ω}, Y ω ∂P)) :
    (∫ ω, F ω ^ 2 ∂P) ≤ 4 * ∫ ω, Y ω ^ 2 ∂P := by
  let ν := P.withDensity (fun ω => ENNReal.ofReal (Y ω))
  have hν (r : ℝ) : ν {ω | r ≤ F ω} =
      ENNReal.ofReal (∫ ω in {ω | r ≤ F ω}, Y ω ∂P) := by
    rw [withDensity_apply _ (measurableSet_le measurable_const hFm)]
    exact (ofReal_integral_eq_lintegral_ofReal
      (hY2.integrable (by norm_num)).integrableOn
      (Eventually.of_forall hY0)).symm
  have hp := lintegral_rpow_eq_lintegral_meas_le_mul
    (μ := P) (Eventually.of_forall hF0) hFm.aemeasurable (p := (2 : ℝ)) (by norm_num)
  norm_num only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    ENNReal.ofReal_ofNat] at hp
  have hlin : (∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂P) ≤
      (2 : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (Y ω * F ω) ∂P := by
    rw [hp]
    have htail : (∫⁻ r in Ioi (0 : ℝ), P {ω | r ≤ F ω} * ENNReal.ofReal r) ≤
        ∫⁻ r in Ioi (0 : ℝ), ν {ω | r ≤ F ω} := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [hν]
      simpa only [mul_comm] using hweak r hr
    calc
      _ ≤ 2 * ∫⁻ r in Ioi (0 : ℝ), ν {ω | r ≤ F ω} := by gcongr
      _ = 2 * ∫⁻ ω, ENNReal.ofReal (Y ω * F ω) ∂P := by
        rw [← lintegral_eq_lintegral_meas_le ν (Eventually.of_forall hF0) hFm.aemeasurable,
          lintegral_withDensity_eq_lintegral_mul P hYm.ennreal_ofReal hFm.ennreal_ofReal]
        congr 1
        apply lintegral_congr
        intro ω
        exact (ENNReal.ofReal_mul (hY0 ω)).symm
  have hprod : Integrable (fun ω => Y ω * F ω) P := hY2.integrable_mul hF2
  rw [← ofReal_integral_eq_lintegral_ofReal hF2.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hprod
      (Eventually.of_forall fun ω => mul_nonneg (hY0 ω) (hF0 ω)),
] at hlin
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num] at hlin
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hlin
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (integral_nonneg fun ω => mul_nonneg (hY0 ω) (hF0 ω)))] at hreal
  have hyoung := integral_mono (hprod.const_mul 2)
    ((hF2.integrable_sq.const_mul (1/2 : ℝ)).add (hY2.integrable_sq.const_mul 2))
    (fun ω => show 2*(Y ω*F ω) ≤ (1/2 : ℝ)*F ω^2 + 2*Y ω^2 by
      nlinarith only [sq_nonneg (F ω - 2*Y ω)])
  have hs := integral_add (hF2.integrable_sq.const_mul (1/2 : ℝ))
    (hY2.integrable_sq.const_mul 2)
  simp only [Pi.add_apply] at hs hyoung
  rw [hs, integral_const_mul, integral_const_mul, integral_const_mul] at hyoung
  linarith

/-- Maximum of the absolute martingale on an ordered finite deterministic grid. -/
def finiteSampleMaximum (M : ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => ‖M (u k) ω‖)

/-- Doob's L² inequality on a finite ordered grid, derived from the actual
weighted weak inequality in Mathlib. -/
theorem finite_martingale_maximum_sq_le
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hM2 : ∀ t, MemLp (M t) 2 P)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (n : ℕ) :
    (∫ ω, finiteSampleMaximum M u n ω ^ 2 ∂P) ≤ 4 * ∫ ω, M (u n) ω ^ 2 ∂P := by
  classical
  let F := finiteSampleMaximum M u n
  let Y := fun ω => ‖M (u n) ω‖
  have hm (k : ℕ) : Measurable (fun ω => ‖M (u k) ω‖) :=
    (((hM.stronglyAdapted (u k)).mono (ℱ.le _)).norm).measurable
  have hFm : Measurable F := Finset.measurable_range_sup'' (fun k _ => hm k)
  have hF0 (ω) : 0 ≤ F ω :=
    (norm_nonneg (M (u 0) ω)).trans
      (Finset.le_sup' (fun k => ‖M (u k) ω‖) (by simp))
  have hF2 : MemLp F 2 P := by
    have hsum : MemLp (fun ω => ∑ k ∈ Finset.range (n+1), ‖M (u k) ω‖) 2 P :=
      memLp_finsetSum _ fun k _ => (hM2 (u k)).norm
    apply hsum.of_le hFm.aestronglyMeasurable
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_of_nonneg (hF0 ω), Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact Finset.sup'_le _ _ fun k hk =>
      Finset.single_le_sum (fun j _ => norm_nonneg (M (u j) ω)) hk
  have hnorm := realMartingale_norm_submartingale ℱ M hM
  let 𝒢 := sampledItoFiltration ℱ u hu
  have hsub : Submartingale (fun k ω => ‖M (u k) ω‖) 𝒢 P :=
    ⟨fun k => hnorm.stronglyMeasurable (u k),
      fun i j hij => hnorm.2.1 _ _ (hu hij), fun k => hnorm.integrable (u k)⟩
  have h := square_moment_le_of_weighted_tail F Y hFm (hm n)
    hF0 (fun _ => norm_nonneg _) hF2 (hM2 (u n)).norm ?_
  · simpa only [Y, Real.norm_eq_abs, sq_abs] using h
  · intro r hr
    let ε : ℝ≥0 := ⟨r, hr.le⟩
    have hmax := maximal_ineq hsub (fun _ _ => norm_nonneg _) (ε := ε) n
    have heps : (ε : ℝ≥0∞) = ENNReal.ofReal r := by rw [ENNReal.coe_nnreal_eq]; rfl
    have hrcoe : (ε : ℝ) = r := rfl
    rw [heps, hrcoe] at hmax
    exact hmax

lemma finiteSampleMaximum_measurable (M : ℝ≥0 → Ω → ℝ)
    (hMm : ∀ t, Measurable (M t)) (u : ℕ → ℝ≥0) (n : ℕ) :
    Measurable (finiteSampleMaximum M u n) :=
  Finset.measurable_range_sup'' (fun k _ => (hMm (u k)).norm)

lemma finiteSampleMaximum_nonneg (M : ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0)
    (n : ℕ) (ω : Ω) : 0 ≤ finiteSampleMaximum M u n ω := by
  unfold finiteSampleMaximum
  exact (norm_nonneg (M (u 0) ω)).trans
    (Finset.le_sup' (fun k => ‖M (u k) ω‖) (by simp))

omit [IsProbabilityMeasure P] in
lemma finiteSampleMaximum_memLp (M : ℝ≥0 → Ω → ℝ)
    (hMm : ∀ t, Measurable (M t)) (hM2 : ∀ t, MemLp (M t) 2 P)
    (u : ℕ → ℝ≥0) (n : ℕ) : MemLp (finiteSampleMaximum M u n) 2 P := by
  have hsum : MemLp (fun ω => ∑ k ∈ Finset.range (n+1), ‖M (u k) ω‖) 2 P :=
    memLp_finsetSum _ fun k _ => (hM2 (u k)).norm
  apply hsum.of_le (finiteSampleMaximum_measurable M hMm u n).aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  rw [Real.norm_of_nonneg (finiteSampleMaximum_nonneg M u n ω),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  unfold finiteSampleMaximum
  exact Finset.sup'_le _ _ fun k hk =>
    Finset.single_le_sum (fun j _ => norm_nonneg (M (u j) ω)) hk

/-- The terminal-time L² maximal bound holds for unordered finite samples too;
we insert the endpoint and sort the actual time set. -/
theorem finite_samples_maximum_sq_le_terminal
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hM2 : ∀ t, MemLp (M t) 2 P)
    (T : ℝ≥0) (u : ℕ → ℝ≥0) (hu : ∀ k, u k ≤ T) (n : ℕ) :
    (∫ ω, finiteSampleMaximum M u n ω ^ 2 ∂P) ≤ 4 * ∫ ω, M T ω ^ 2 ∂P := by
  classical
  let s := insert T ((Finset.range (n+1)).image u)
  have hsup : s.sup id = T := by
    apply le_antisymm
    · apply Finset.sup_le
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact le_rfl
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
        exact hu k
    · exact Finset.le_sup (f := id) (by simp [s])
  have hbound := finite_martingale_maximum_sq_le ℱ M hM hM2
    (sortedItoTime s) (sortedItoTime_mono s) s.card
  have hend : sortedItoTime s s.card = T := by simp [sortedItoTime, hsup]
  rw [hend] at hbound
  apply le_trans _ hbound
  have hmm (t) : Measurable (M t) := ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable
  apply integral_mono (finiteSampleMaximum_memLp M hmm hM2 u n).integrable_sq
    (finiteSampleMaximum_memLp M hmm hM2 (sortedItoTime s) s.card).integrable_sq
  intro ω
  apply pow_le_pow_left₀ (finiteSampleMaximum_nonneg M u n ω)
  unfold finiteSampleMaximum
  apply Finset.sup'_le
  intro k hk
  obtain ⟨j, hj, he⟩ := sortedItoTime_mem s (show u k ∈ s by
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
  rw [← he]
  exact Finset.le_sup' (fun k => ‖M (sortedItoTime s k) ω‖)
    (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))

omit [IsProbabilityMeasure P] in
/-- A nonnegative almost-sure limit inherits a uniform first moment bound.
This is Fatou, with measurability derived from the approximants. -/
lemma nonnegative_integral_limit (F : ℕ → Ω → ℝ) (f : Ω → ℝ)
    (hF : ∀ n, Integrable (F n) P) (hF0 : ∀ n ω, 0 ≤ F n ω)
    (hf0 : ∀ ω, 0 ≤ f ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, (∫ ω, F n ω ∂P) ≤ C) :
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ C := by
  have hfm : AEStronglyMeasurable f P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hF n).aestronglyMeasurable) hlim
  have hnorm (n) : eLpNorm (F n) 1 P = ENNReal.ofReal (∫ ω, F n ω ∂P) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hF n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hF n)]
    simp only [Real.norm_of_nonneg (hF0 n _)]
  have hLp : eLpNorm f 1 P ≤ ENNReal.ofReal C := Lp.eLpNorm_le_of_ae_tendsto
    (Eventually.of_forall fun n => (hnorm n).trans_le (ENNReal.ofReal_le_ofReal (hbound n)))
    (fun n => (hF n).aestronglyMeasurable) hfm hlim
  have hi : Integrable f P :=
    memLp_one_iff_integrable.mp (lt_of_le_of_lt hLp ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hfm, ← ofReal_integral_norm_eq_lintegral_enorm hi] at hLp
  simp only [Real.norm_of_nonneg (hf0 _)] at hLp
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLp
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hf0), ENNReal.toReal_ofReal hC] using h

/-- A countable measurable version of the compact-interval martingale maximum. -/
def countableSampleMaximum (M : ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0) (ω : Ω) : ℝ :=
  ⨆ n, finiteSampleMaximum M u n ω

/-- Countable deterministic samples inherit the genuine Doob L² bound; path
continuity is used only to ensure compact-prefix boundedness. -/
theorem countable_martingale_maximum_sq_le
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hM2 : ∀ t, MemLp (M t) 2 P)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T : ℝ≥0) (u : ℕ → ℝ≥0) (hu : ∀ k, u k ≤ T) :
    Integrable (fun ω => countableSampleMaximum M u ω ^ 2) P ∧
      (∫ ω, countableSampleMaximum M u ω ^ 2 ∂P) ≤ 4 * ∫ ω, M T ω ^ 2 ∂P := by
  have hmm (t) : Measurable (M t) := ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => finiteSampleMaximum M u n ω) atTop
      (𝓝 (countableSampleMaximum M u ω)) := by
    filter_upwards [hMc] with ω hc
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hc.continuousOn
    apply tendsto_atTop_ciSup
    · intro n m hnm
      unfold finiteSampleMaximum
      exact Finset.sup'_le _ _ fun k hk => Finset.le_sup' (fun k => ‖M (u k) ω‖)
        ((Finset.range_mono (Nat.add_le_add_right hnm 1)) hk)
    · refine ⟨C, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact Finset.sup'_le _ _ fun k _ => hC (u k) ⟨bot_le, hu k⟩
  exact nonnegative_integral_limit _ _
    (fun n => (finiteSampleMaximum_memLp M hmm hM2 u n).integrable_sq)
    (fun _ _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (hlim.mono fun _ h => h.pow 2) _
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
    (finite_samples_maximum_sq_le_terminal ℱ M hM hM2 T u hu)

/-- Genuine continuous-time Doob L² estimate, with a measurable nonnegative
maximum version controlling the entire real-time compact prefix. -/
theorem exists_continuous_martingale_maximum_L2
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hM2 : ∀ t, MemLp (M t) 2 P)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
      Integrable (fun ω => S ω^2) P ∧
      (∫ ω, S ω^2 ∂P) ≤ 4 * ∫ ω, M T ω^2 ∂P ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖M t ω‖ ≤ S ω) := by
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  let q := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) T)
  let u : ℕ → ℝ≥0 := fun n => (q n).val
  have hu (n) : u n ≤ T := (q n).property.2
  let S : Ω → ℝ := fun ω => max 0 (countableSampleMaximum M u ω)
  have hmm (t) : Measurable (M t) := ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hSm : Measurable S := measurable_const.max
    (Measurable.iSup fun n => finiteSampleMaximum_measurable M hmm u n)
  have hbo (ω) (hc : Continuous (fun t => M t ω)) :
      BddAbove (range fun n => finiteSampleMaximum M u n ω) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Finset.sup'_le _ _ fun k _ => hC (u k) ⟨bot_le, hu k⟩
  have heq : S =ᵐ[P] countableSampleMaximum M u := by
    filter_upwards [hMc] with ω hc
    exact max_eq_right ((finiteSampleMaximum_nonneg M u 0 ω).trans (le_ciSup (hbo ω hc) 0))
  have hbound := countable_martingale_maximum_sq_le ℱ M hM hM2 hMc T u hu
  have hsqeq : (fun ω => S ω^2) =ᵐ[P] (fun ω => countableSampleMaximum M u ω^2) :=
    heq.mono fun _ h => congrArg (fun x : ℝ => x^2) h
  refine ⟨S, hSm, fun _ => le_max_left _ _, hbound.1.congr hsqeq.symm,
    (integral_congr_ae hsqeq).trans_le hbound.2, ?_⟩
  filter_upwards [hMc] with ω hc
  intro t ht
  have hsamp (n : ℕ) : ‖M (u n) ω‖ ≤ S ω :=
    (Finset.le_sup' (fun k => ‖M (u k) ω‖) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      ((le_ciSup (hbo ω hc) n).trans (le_max_right _ _))
  exact (TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) T)).induction_on
    (p := fun s : Icc (0 : ℝ≥0) T => ‖M s.val ω‖ ≤ S ω) ⟨t, bot_le, ht⟩ (isClosed_le ((hc.comp continuous_subtype_val).norm) continuous_const) hsamp

/-- Expected quadratic energy of the actual finite-horizon integrand. -/
def horizonEnergy (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ℝ :=
  ∫ z, horizonIntegrand K T z ^ 2 ∂volume.prod P

omit [IsProbabilityMeasure P] in
lemma horizonEnergy_nonneg (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : 0 ≤ horizonEnergy (P := P) K T :=
  integral_nonneg fun _ => sq_nonneg _

/-- The actual canonical local Itô process has a continuous-time L² maximum
controlled by four times its expected quadratic energy. -/
theorem exists_canonicalIto_maximum_L2
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hK : ∀ T, MemLp (horizonIntegrand K T) 2 (volume.prod P)) (T : ℝ≥0) :
    ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
      Integrable (fun ω => S ω^2) P ∧
      (∫ ω, S ω^2 ∂P) ≤ 4 * horizonEnergy (P := P) K T ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T →
        ‖continuousLocalIto hB ℱ hBa hind K hKa hKc t ω‖ ≤ S ω) := by
  have hm := MatrixBougerol.ContinuousPredictableL2.continuousLocalIto_martingale_of_memLp
    hB ℱ hBa hind K hKa hKc hK
  have h2 t := MatrixBougerol.ContinuousPredictableL2.continuousLocalIto_memLp_of_memLp
    hB ℱ hBa hind K hKa hKc t (hK t)
  obtain ⟨S, hSm, hS0, hSi, hSE, hmax⟩ := exists_continuous_martingale_maximum_L2
    ℱ _ hm h2 (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1 T
  refine ⟨S, hSm, hS0, hSi, ?_, hmax⟩
  exact hSE.trans_eq (congrArg (fun x : ℝ => 4*x)
    (MatrixBougerol.ContinuousPredictableL2.continuousLocalIto_energy_of_memLp
      hB ℱ hBa hind K hKa hKc T (hK T)))

omit [IsProbabilityMeasure P] in
/-- Four-term Cauchy bound, with all integrability supplied explicitly. -/
lemma integral_four_sum_sq_le (f₀ f₁ f₂ f₃ : Ω → ℝ)
    (h₀ : MemLp f₀ 2 P) (h₁ : MemLp f₁ 2 P) (h₂ : MemLp f₂ 2 P) (h₃ : MemLp f₃ 2 P) :
    (∫ ω, (f₀ ω+f₁ ω+f₂ ω+f₃ ω)^2 ∂P) ≤
      4*((∫ ω, f₀ ω^2 ∂P)+(∫ ω, f₁ ω^2 ∂P)+
        (∫ ω, f₂ ω^2 ∂P)+(∫ ω, f₃ ω^2 ∂P)) := by
  have hp (ω) : (f₀ ω+f₁ ω+f₂ ω+f₃ ω)^2 ≤
      4*(f₀ ω^2+f₁ ω^2+f₂ ω^2+f₃ ω^2) := by
    nlinarith only [sq_nonneg (f₀ ω-f₁ ω), sq_nonneg (f₂ ω-f₃ ω),
      sq_nonneg (f₀ ω+f₁ ω-f₂ ω-f₃ ω)]
  have h := integral_mono (((h₀.add h₁).add h₂).add h₃).integrable_sq
    ((((h₀.integrable_sq.add h₁.integrable_sq).add h₂.integrable_sq).add h₃.integrable_sq).const_mul 4) hp
  have hs1 := integral_add ((h₀.integrable_sq.add h₁.integrable_sq).add h₂.integrable_sq) h₃.integrable_sq
  have hs2 := integral_add (h₀.integrable_sq.add h₁.integrable_sq) h₂.integrable_sq
  have hs3 := integral_add h₀.integrable_sq h₁.integrable_sq
  simp only [Pi.add_apply] at h hs1 hs2 hs3
  rw [integral_const_mul, hs1, hs2, hs3] at h
  exact h

omit [IsProbabilityMeasure P] in
/-- Integral Grönwall from a finite (possibly nonuniform) a priori cap. No
continuity of the mean-square profile is required, and the cap disappears
from the resulting estimate. -/
theorem bounded_integral_gronwall (y : ℝ≥0 → ℝ) (T : ℝ≥0)
    (D C A : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C) (_hA : 0 ≤ A)
    (hy0 : ∀ t, t ≤ T → 0 ≤ y t) (hcap : ∀ t, t ≤ T → y t ≤ A)
    (hyi : ∀ t, t ≤ T → IntegrableOn (fun r : ℝ => y r.toNNReal) (Ioc 0 (t : ℝ)))
    (hineq : ∀ t, t ≤ T → y t ≤ D+C*(∫ r in Ioc (0 : ℝ) (t : ℝ), y r.toNNReal)) :
    ∀ t, t ≤ T → y t ≤ 2*D*Real.exp ((2*C+1)*(t : ℝ)) := by
  let rate := 2*C+1
  have hr : 0 < rate := by dsimp only [rate]; linarith
  let f := fun t : ℝ≥0 => y t * Real.exp (-rate*(t : ℝ))
  let S := sSup (f '' Icc (0 : ℝ≥0) T)
  have hne : (f '' Icc (0 : ℝ≥0) T).Nonempty :=
    ⟨f 0, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  have hb : BddAbove (f '' Icc (0 : ℝ≥0) T) := by
    refine ⟨A, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have he : Real.exp (-rate*(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    exact (mul_le_mul_of_nonneg_left he (hy0 t ht.2)).trans (by simpa only [mul_one] using hcap t ht.2)
  have hS0 : 0 ≤ S := (show 0 ≤ f 0 by simp [f, hy0 0 (bot_le : (0 : ℝ≥0) ≤ T)]).trans
    (le_csSup hb ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩)
  have hpoint (t : ℝ≥0) (ht : t ≤ T) : y t ≤ S*Real.exp (rate*t) := by
    have hh : f t ≤ S := le_csSup hb ⟨t, ⟨bot_le, ht⟩, rfl⟩
    have he := mul_le_mul_of_nonneg_right hh (Real.exp_pos (rate*t)).le
    have hid : f t * Real.exp (rate*t) = y t := by
      dsimp only [f]
      rw [mul_assoc, ← Real.exp_add]
      simp
    simpa only [hid] using he
  have hweighted (t : ℝ≥0) (ht : t ≤ T) : f t ≤ D+(C/rate)*S := by
    have hupper : y t ≤ D+C*(S*((Real.exp (rate*t)-1)/rate)) := by
      apply (hineq t ht).trans
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        _ ≤ ∫ r in Ioc (0 : ℝ) (t : ℝ), S*Real.exp (rate*r) := by
          apply integral_mono_ae (hyi t ht)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
              ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t))
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hrmem
          have hh := hpoint r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hrmem.2).trans ht)
          convert hh using 1; simp only [Function.comp_apply, Pi.mul_apply, id_eq, S, rate,
            Real.coe_toNNReal _ hrmem.1.le]
        _ = _ := by rw [integral_const_mul, integral_exponential_profile rate hr t]
    have hupper' : y t ≤ D+(C/rate)*S*Real.exp (rate*t) := by
      have hident : C*(S*((Real.exp (rate*t)-1)/rate)) =
          (C/rate)*S*Real.exp (rate*t)-(C/rate)*S := by ring
      rw [hident] at hupper
      exact hupper.trans (by nlinarith [mul_nonneg (div_nonneg hC hr.le) hS0])
    have he : Real.exp (-rate*(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    calc
      f t ≤ (D+(C/rate)*S*Real.exp (rate*t))*Real.exp (-rate*t) :=
        mul_le_mul_of_nonneg_right hupper' (Real.exp_pos _).le
      _ = D*Real.exp (-rate*t)+(C/rate)*S := by
        rw [add_mul, mul_assoc, ← Real.exp_add]
        simp
      _ ≤ D+(C/rate)*S := by nlinarith [mul_le_mul_of_nonneg_left he hD]
  have hS : S ≤ D+(C/rate)*S := csSup_le hne (by
    rintro _ ⟨t, ht, rfl⟩
    exact hweighted t ht.2)
  have hsmall : C/rate ≤ (1/2 : ℝ) := (div_le_iff₀ hr).mpr (by dsimp only [rate]; linarith)
  have hSbound : S ≤ 2*D := by nlinarith [mul_le_mul_of_nonneg_right hsmall hS0]
  intro t ht
  exact (hpoint t ht).trans (mul_le_mul_of_nonneg_right hSbound (Real.exp_pos _).le)

section ScalarResidual
variable (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
variable (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
variable (hind : ∀ j s t, s ≤ t → Indep
  (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
variable (Z D : ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted ℱ Z) (hDa : StronglyAdapted ℱ D)
variable (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
variable (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
variable (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
variable (hD : ∀ T, MemLp (horizonIntegrand D T) 2 (volume.prod P))
variable (hK : ∀ j T, MemLp (horizonIntegrand (K j) T) 2 (volume.prod P))
variable (hZ0 : MemLp (Z 0) 2 P)
variable (heq : ∀ᵐ ω ∂P, ∀ t, Z t ω-Z 0 ω-
  (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) =
  ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t ω)

include hDa hDc hKa hKc hD hK hZ0 heq in
/-- Actual canonical residuals produce the finite-time second moment estimate. -/
theorem scalar_residual_second_moment (t : ℝ≥0) :
    MemLp (Z t) 2 P ∧
    (∫ ω, Z t ω^2 ∂P) ≤ 4*(∫ ω, Z 0 ω^2 ∂P) +
      4*(t : ℝ)*horizonEnergy (P := P) D t +
      4*∑ j, horizonEnergy (P := P) (K j) t := by
  let A := adaptedTimePrimitive D
  have ha := MatrixBougerol.L2FiniteDriverPicardStep.adaptedTimePrimitive_memLp_of_horizon_memLp
    ℱ D hDa hDc t (hD t)
  have hAI := (adaptedTimePrimitive_spec P D hDc).1
  let I := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t
  have hi j := MatrixBougerol.ContinuousPredictableL2.continuousLocalIto_memLp_of_memLp
    (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t (hK j t)
  have he : Z t =ᵐ[P] fun ω => Z 0 ω+A t ω+I 0 ω+I 1 ω := by
    filter_upwards [heq, hAI] with ω hz hai
    have hh := hz t
    rw [Fin.sum_univ_two] at hh
    change Z t ω = Z 0 ω+adaptedTimePrimitive D t ω+I 0 ω+I 1 ω
    rw [hai t]
    linarith
  have hZt : MemLp (Z t) 2 P := (((hZ0.add ha.1).add (hi 0)).add (hi 1)).ae_eq he.symm
  refine ⟨hZt, ?_⟩
  have hsum := integral_four_sum_sq_le (Z 0) (A t) (I 0) (I 1) hZ0 ha.1 (hi 0) (hi 1)
  have henergy j : (∫ ω, I j ω^2 ∂P) = horizonEnergy (P := P) (K j) t :=
    MatrixBougerol.ContinuousPredictableL2.continuousLocalIto_energy_of_memLp
      (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t (hK j t)
  rw [← integral_congr_ae (he.mono fun _ h => congrArg (fun x : ℝ => x^2) h),
    henergy 0, henergy 1] at hsum
  rw [Fin.sum_univ_two]
  have hAbound : (∫ ω, A t ω^2 ∂P) ≤ (t : ℝ)*horizonEnergy (P := P) D t := ha.2
  linarith only [hsum, hAbound]

include hZa hDa hDc hKa hKc hD hK hZ0 heq in
/-- A priori continuous-time L² maximum bound for the actual scalar canonical
residual, retaining the true drift/noise energies. No state supremum bound is
an input and the two driver martingales need not be mutually independent. -/
theorem scalar_residual_maximum_L2 (T : ℝ≥0) :
    ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
      Integrable (fun ω => S ω^2) P ∧
      (∫ ω, S ω^2 ∂P) ≤ 4*(∫ ω, Z 0 ω^2 ∂P) +
        4*(T : ℝ)*horizonEnergy (P := P) D T +
        16*∑ j, horizonEnergy (P := P) (K j) T ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖Z t ω‖ ≤ S ω) := by
  let N := fun t ω => ‖D t ω‖
  have hNa : StronglyAdapted ℱ N := fun t => (hDa t).norm
  have hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := hDc.mono fun _ h => h.norm
  have hNh (t : ℝ≥0) : MemLp (horizonIntegrand N t) 2 (volume.prod P) := by
    apply (hD t).norm.ae_eq
    apply Eventually.of_forall
    intro z
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (t : ℝ) <;>
      simp [horizonIntegrand, itoTimeWindow, hz, N]
  have hNE (t : ℝ≥0) : horizonEnergy (P := P) N t = horizonEnergy (P := P) D t := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (t : ℝ) <;>
      simp [horizonIntegrand, itoTimeWindow, hz, N, Real.norm_eq_abs, sq_abs]
  let A := adaptedTimePrimitive N
  have ha := MatrixBougerol.L2FiniteDriverPicardStep.adaptedTimePrimitive_memLp_of_horizon_memLp
    ℱ N hNa hNc T (hNh T)
  have hAbound : (∫ ω, A T ω^2 ∂P) ≤ (T : ℝ)*horizonEnergy (P := P) D T := by
    have hh : (∫ ω, A T ω^2 ∂P) ≤ (T : ℝ)*horizonEnergy (P := P) N T := ha.2
    rw [hNE] at hh
    exact hh
  have hAI := (adaptedTimePrimitive_spec P N hNc).1
  obtain ⟨S₀, hm₀, hn₀, hi₀, he₀, hmax₀⟩ := exists_canonicalIto_maximum_L2
    (hB 0) ℱ (hBa 0) (hind 0) (K 0) (hKa 0) (hKc 0) (hK 0) T
  obtain ⟨S₁, hm₁, hn₁, hi₁, he₁, hmax₁⟩ := exists_canonicalIto_maximum_L2
    (hB 1) ℱ (hBa 1) (hind 1) (K 1) (hKa 1) (hKc 1) (hK 1) T
  have h₂₀ : MemLp S₀ 2 P := (memLp_two_iff_integrable_sq hm₀.aestronglyMeasurable).mpr hi₀
  have h₂₁ : MemLp S₁ 2 P := (memLp_two_iff_integrable_sq hm₁.aestronglyMeasurable).mpr hi₁
  let S := fun ω => ‖Z 0 ω‖+‖A T ω‖+S₀ ω+S₁ ω
  have hAm : Measurable (A T) :=
    ((adaptedTimePrimitive_stronglyAdapted ℱ N hNa T).mono (ℱ.le T)).measurable
  have hSm : Measurable S :=
    (((((hZa 0).mono (ℱ.le 0)).measurable.norm).add hAm.norm).add hm₀).add hm₁
  have hS2 : MemLp S 2 P := (((hZ0.norm.add ha.1.norm).add h₂₀).add h₂₁)
  refine ⟨S, hSm, fun ω => by
    have h0 := hn₀ ω
    have h1 := hn₁ ω
    dsimp only [S]
    positivity, hS2.integrable_sq, ?_, ?_⟩
  · have h := integral_four_sum_sq_le (fun ω => ‖Z 0 ω‖) (fun ω => ‖A T ω‖)
      S₀ S₁ hZ0.norm ha.1.norm h₂₀ h₂₁
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [Fin.sum_univ_two]
    change (∫ ω, (‖Z 0 ω‖+‖A T ω‖+S₀ ω+S₁ ω)^2 ∂P) ≤ _
    simp only [Real.norm_eq_abs]
    linarith only [h, hAbound, he₀, he₁]
  · filter_upwards [heq, hDc, hAI, hmax₀, hmax₁] with ω hz hd hai hm0 hm1
    intro t ht
    have hnorm : ‖∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω‖ ≤ ‖A T ω‖ := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun r => D r.toNNReal ω) t.coe_nonneg
      have h2 := intervalIntegral.integral_mono_interval (μ := volume)
        (f := fun r => ‖D r.toNNReal ω‖) (show (0 : ℝ) ≤ 0 from le_rfl)
        t.coe_nonneg (show (t : ℝ) ≤ T from ht)
        (Eventually.of_forall fun _ => norm_nonneg _) ((hd.comp continuous_real_toNNReal).norm.intervalIntegrable 0 T)
      simp only [intervalIntegral.integral_of_le t.coe_nonneg] at h1
      rw [intervalIntegral.integral_of_le t.coe_nonneg,
        intervalIntegral.integral_of_le T.coe_nonneg] at h2
      have hAeq : A T ω = ∫ r in Ioc (0 : ℝ) (T : ℝ), ‖D r.toNNReal ω‖ := hai T
      exact (h1.trans h2).trans (hAeq.symm.le.trans (Real.le_norm_self _))
    have he : Z t ω = Z 0 ω+(∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) +
        continuousLocalIto (hB 0) ℱ (hBa 0) (hind 0) (K 0) (hKa 0) (hKc 0) t ω +
        continuousLocalIto (hB 1) ℱ (hBa 1) (hind 1) (K 1) (hKa 1) (hKc 1) t ω := by
      have hh := hz t
      rw [Fin.sum_univ_two] at hh
      linarith
    rw [he]
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hnorm)) (hm0 t ht)))
        (hm1 t ht)))

include hZa hDa hDc hKa hKc hD hK hZ0 heq in
/-- Bounded linear energy growth gives a pointwise mean-square estimate whose
constant is independent of the candidate's a priori finite moment cap. -/
theorem scalar_linear_energy_second_moment_bound
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) (T : ℝ≥0)
    (L F G A : ℝ) (hL : 0 ≤ L) (hF : 0 ≤ F) (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hcap : ∀ t, t ≤ T → (∫ ω, Z t ω^2 ∂P) ≤ A)
    (hED : ∀ t, t ≤ T → horizonEnergy (P := P) D t ≤
      L*horizonEnergy (P := P) Z t+F)
    (hEK : ∀ t, t ≤ T → (∑ j, horizonEnergy (P := P) (K j) t) ≤
      L*horizonEnergy (P := P) Z t+G) :
    ∀ t, t ≤ T → (∫ ω, Z t ω^2 ∂P) ≤
      8*((∫ ω, Z 0 ω^2 ∂P)+(T : ℝ)*F+G)*
        Real.exp ((8*((T : ℝ)+1)*L+1)*(t : ℝ)) := by
  let y := fun t => ∫ ω, Z t ω^2 ∂P
  let J := (∫ ω, Z 0 ω^2 ∂P)+(T : ℝ)*F+G
  let C := 4*((T : ℝ)+1)*L
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hm t := scalar_residual_second_moment B hB ℱ hBa hind Z D hDa hDc
    K hKa hKc hD hK hZ0 heq t
  have hZ2 (t) : MemLp (Z t) 2 P := (hm t).1
  have hp (s : ℝ≥0) (hs : s ≤ T) : MemLp (horizonIntegrand Z s) 2 (volume.prod P) :=
    (MatrixBougerol.L2FiniteDriverPicardStep.horizon_memLp_and_energy ℱ Z hZa hZc hZ2 s
      ⟨A, hA⟩ (fun t ht => hcap t (ht.trans hs))).1
  have hyi (s : ℝ≥0) (hs : s ≤ T) :
      IntegrableOn (fun r : ℝ => y r.toNNReal) (Ioc 0 (s : ℝ)) := by
    apply (hp s hs).integrable_sq.integral_prod_left.integrableOn.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp [y, horizonIntegrand, itoTimeWindow, hr]
  have hE (s : ℝ≥0) (hs : s ≤ T) : horizonEnergy (P := P) Z s =
      ∫ r in Ioc (0 : ℝ) (s : ℝ), y r.toNNReal :=
    MatrixBougerol.L2PicardMomentProfile.horizon_energy_eq_timeIntegral Z s (hp s hs)
  have hineq (s : ℝ≥0) (hs : s ≤ T) : y s ≤ 4*J+C*
      (∫ r in Ioc (0 : ℝ) (s : ℝ), y r.toNNReal) := by
    rw [← hE s hs]
    have hb := (hm s).2
    have hsT : (s : ℝ) ≤ T := hs
    have hnonneg := horizonEnergy_nonneg (P := P) D s
    have htime : 4*(s : ℝ)*horizonEnergy (P := P) D s ≤
        4*(T : ℝ)*horizonEnergy (P := P) D s := by gcongr
    have hd := hED s hs
    have hk := hEK s hs
    have htd := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*(T : ℝ) by positivity)
    dsimp only [y, J, C]
    nlinarith only [hb, htime, htd, hk]
  have hgr := bounded_integral_gronwall y T (4*J) C A (by positivity) hC hA
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hcap hyi hineq
  have hr : 2*C+1 = 8*((T : ℝ)+1)*L+1 := by dsimp only [C]; ring
  intro t ht
  have hh := hgr t ht
  rw [hr] at hh
  convert hh using 1; dsimp only [y, J]; ring

include hZa hDa hDc hKa hKc hD hK hZ0 heq in
/-- Continuous-time L² stability for bounded linear scalar equations with
integrated drift/noise remainders. The finite per-candidate moment cap drops
out; hence bounds on the remainders give uniform difference-quotient stability. -/
theorem scalar_linear_energy_maximum_L2
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) (T : ℝ≥0)
    (L F G A : ℝ) (hL : 0 ≤ L) (hF : 0 ≤ F) (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hcap : ∀ t, t ≤ T → (∫ ω, Z t ω^2 ∂P) ≤ A)
    (hED : ∀ t, t ≤ T → horizonEnergy (P := P) D t ≤
      L*horizonEnergy (P := P) Z t+F)
    (hEK : ∀ t, t ≤ T → (∑ j, horizonEnergy (P := P) (K j) t) ≤
      L*horizonEnergy (P := P) Z t+G) :
    ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
      Integrable (fun ω => S ω^2) P ∧
      (∫ ω, S ω^2 ∂P) ≤
        (16+32*((T : ℝ)+4)*L*(T : ℝ))*
          ((∫ ω, Z 0 ω^2 ∂P)+(T : ℝ)*F+G)*
          Real.exp ((8*((T : ℝ)+1)*L+1)*(T : ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖Z t ω‖ ≤ S ω) := by
  let J := (∫ ω, Z 0 ω^2 ∂P)+(T : ℝ)*F+G
  let rate := 8*((T : ℝ)+1)*L+1
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hr : 0 < rate := by dsimp only [rate]; positivity
  have hy := scalar_linear_energy_second_moment_bound B hB ℱ hBa hind Z D hZa hDa hDc
    K hKa hKc hD hK hZ0 heq hZc T L F G A hL hF hG hA hcap hED hEK
  have hm t := scalar_residual_second_moment B hB ℱ hBa hind Z D hDa hDc
    K hKa hKc hD hK hZ0 heq t
  have hp : MemLp (horizonIntegrand Z T) 2 (volume.prod P) :=
    (MatrixBougerol.L2FiniteDriverPicardStep.horizon_memLp_and_energy ℱ Z hZa hZc
      (fun t => (hm t).1) T ⟨A,hA⟩ hcap).1
  have hEt : horizonEnergy (P := P) Z T ≤ 8*J*(T : ℝ)*Real.exp (rate*T) := by
    rw [horizonEnergy, MatrixBougerol.L2PicardMomentProfile.horizon_energy_eq_timeIntegral Z T hp]
    have hprof : IntegrableOn (fun r : ℝ => ∫ ω, Z r.toNNReal ω^2 ∂P) (Ioc 0 (T : ℝ)) := by
      apply hp.integrable_sq.integral_prod_left.integrableOn.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hrmem
      simp [horizonIntegrand, itoTimeWindow, hrmem]
    calc
      _ ≤ ∫ _r in Ioc (0 : ℝ) (T : ℝ), 8*J*Real.exp (rate*T) := by
        apply integral_mono_ae hprof (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hrmem
        have hle : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hrmem.2
        have hh : (∫ ω, Z r.toNNReal ω^2 ∂P) ≤ 8*J*Real.exp (rate*r.toNNReal) := hy _ hle
        exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (show (r.toNNReal : ℝ) ≤ T from hle) hr.le)) (by positivity))
      _ = _ := by simp [Real.volume_real_Ioc_of_le T.coe_nonneg]; ring
  obtain ⟨S, hSm, hS0, hSi, hSE, hmax⟩ := scalar_residual_maximum_L2
    B hB ℱ hBa hind Z D hZa hDa hDc K hKa hKc hD hK hZ0 heq T
  refine ⟨S, hSm, hS0, hSi, ?_, hmax⟩
  have hd := hED T le_rfl
  have hk := hEK T le_rfl
  have htime := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*(T : ℝ) by positivity)
  have hbound : (∫ ω, S ω^2 ∂P) ≤ 4*(∫ ω, Z 0 ω^2 ∂P)+4*(T : ℝ)*F+16*G+
      (4*(T : ℝ)+16)*L*horizonEnergy (P := P) Z T := by nlinarith only [hSE, htime, hk]
  have hinput : 4*(∫ ω, Z 0 ω^2 ∂P)+4*(T : ℝ)*F+16*G ≤ 16*J := by
    dsimp only [J]
    nlinarith [integral_nonneg (μ := P) fun ω => sq_nonneg (Z 0 ω)]
  have hexp : 1 ≤ Real.exp (rate*T) := Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ 16*J+(4*(T : ℝ)+16)*L*(8*J*(T : ℝ)*Real.exp (rate*T)) := by
      exact hbound.trans (add_le_add hinput (mul_le_mul_of_nonneg_left hEt (by positivity)))
    _ ≤ 16*J*Real.exp (rate*T)+(4*(T : ℝ)+16)*L*(8*J*(T : ℝ)*Real.exp (rate*T)) := by
      exact add_le_add (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp
          (show 0 ≤ 16*J by positivity)) le_rfl
    _ = _ := by dsimp only [J, rate]; ring

end ScalarResidual

end SineBetaBKT.VariationalMomentEstimate
