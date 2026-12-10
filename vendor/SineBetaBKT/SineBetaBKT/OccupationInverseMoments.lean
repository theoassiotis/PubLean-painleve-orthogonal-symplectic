module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Consequences of the small-occupation estimate (11) in Lemma 3.1.
The stochastic martingale inequality remains an explicit small-ball hypothesis. -/

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

/-- The uniform exponential small-ball estimate supplied by the martingale argument. -/
def HasUniformOccupationSmallBall {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : ι → Ω → ℝ) (c ε0 : ℝ) : Prop :=
  ∀ i ε, 0 < ε → ε ≤ ε0 → μ.real {ω | I i ω ≤ ε} ≤ 2 * Real.exp (-c / ε)

/-- The small-ball bound excludes zero occupation almost surely. -/
theorem occupation_pos_ae_of_smallBall
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : ι → Ω → ℝ} {c ε0 : ℝ} (hc : 0 < c) (hε0 : 0 < ε0)
    (hsmall : HasUniformOccupationSmallBall μ I c ε0) (i : ι) :
    ∀ᵐ ω ∂μ, 0 < I i ω := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-c / (ε0 / ((n : ℝ) + 1)))) atTop (nhds 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.const_mul_atTop (div_pos hc hε0))).const_mul 2
    dsimp only [Function.comp_def] at h
    convert h using 1
    · ext n
      congr 1
      field_simp
    · norm_num
  have hb (n : ℕ) : μ.real {ω | I i ω ≤ 0} ≤ 2 * Real.exp (-c / (ε0 / ((n : ℝ) + 1))) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hε : 0 < ε0 / ((n : ℝ) + 1) := div_pos hε0 hn
    have hεle : ε0 / ((n : ℝ) + 1) ≤ ε0 := by
      apply (div_le_iff₀ hn).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact (measureReal_mono (fun ω hω => hω.trans hε.le)).trans (hsmall i _ hε hεle)
  have hzero : μ.real {ω | I i ω ≤ 0} = 0 := by
    have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hb)
    exact le_antisymm hle measureReal_nonneg
  apply ae_iff.mpr
  have hmeasure : μ {ω | I i ω ≤ 0} = 0 := by
    rw [← ofReal_measureReal, hzero, ENNReal.ofReal_zero]
  simpa only [not_lt] using hmeasure

private theorem summable_shifted_pow_exp (m : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ m * B * Real.exp (-c * n)) := by
  have hs := (summable_nat_add_iff
    (f := fun n : ℕ => (n : ℝ) ^ m * Real.exp (-c * n)) 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul m hc)
  convert hs.mul_left (B * Real.exp c) using 1
  ext n
  have he : Real.exp (-c * n) = Real.exp c * Real.exp (-c * ((n : ℝ) + 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [Nat.cast_add, Nat.cast_one]
  rw [he]
  ring

/-- Integer exponential upper tails give uniform moments of any natural order. -/
theorem uniform_moments_of_exponential_nat_tail
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hYm : ∀ i, Measurable (Y i)) (hY0 : ∀ i ω, 0 ≤ Y i ω)
    (htail : ∀ (i : ι) (n : ℕ), μ.real {ω | (n : ℝ) ≤ Y i ω} ≤ B * Real.exp (-c * n)) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => Y i ω ^ m) μ ∧ (∫ ω, Y i ω ^ m ∂μ) ≤ C := by
  intro m
  let b : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ m * B * Real.exp (-c * n)
  have hb : Summable b := summable_shifted_pow_exp m hc B
  have hb0 (n : ℕ) : 0 ≤ b n := by unfold b; positivity
  let C : ℝ := ∑' n, b n
  have hC : 0 ≤ C := tsum_nonneg hb0
  refine ⟨C, hC, ?_⟩
  intro i
  let A : ℕ → Set Ω := fun n => {ω | (n : ℝ) ≤ Y i ω}
  let F : ℕ → Ω → ℝ≥0∞ := fun n => (A n).indicator (fun _ => ENNReal.ofReal (((n : ℝ) + 1) ^ m))
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const (hYm i)
  have hF (n : ℕ) : Measurable (F n) := measurable_const.indicator (hA n)
  have hpoint (ω : Ω) : ENNReal.ofReal (Y i ω ^ m) ≤ ∑' n, F n ω := by
    let n : ℕ := ⌊Y i ω⌋₊
    have hn : (n : ℝ) ≤ Y i ω := Nat.floor_le (hY0 i ω)
    have hlt : Y i ω < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hp := pow_le_pow_left₀ (hY0 i ω) hlt.le m
    calc
      ENNReal.ofReal (Y i ω ^ m) ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ m) := ENNReal.ofReal_le_ofReal hp
      _ = F n ω := by simp [F, A, hn]
      _ ≤ ∑' n, F n ω := ENNReal.le_tsum (f := fun n => F n ω) n
  have hFn (n : ℕ) : (∫⁻ ω, F n ω ∂μ) ≤ ENNReal.ofReal (b n) := by
    have hμ : μ (A n) ≤ ENNReal.ofReal (B * Real.exp (-c * n)) := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (htail i n)
    calc
      (∫⁻ ω, F n ω ∂μ) = ENNReal.ofReal (((n : ℝ) + 1) ^ m) * μ (A n) := by
        simp [F, lintegral_indicator (hA n)]
      _ ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ m) * ENNReal.ofReal (B * Real.exp (-c * n)) :=
        by simpa only [mul_comm] using mul_le_mul_left hμ (ENNReal.ofReal (((n : ℝ) + 1) ^ m))
      _ = ENNReal.ofReal (b n) := by rw [← ENNReal.ofReal_mul (by positivity)]; simp only [b, mul_assoc]
  have hlin : (∫⁻ ω, ENNReal.ofReal (Y i ω ^ m) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ ω, ∑' n, F n ω ∂μ := lintegral_mono hpoint
      _ = ∑' n, ∫⁻ ω, F n ω ∂μ := lintegral_tsum (fun n => (hF n).aemeasurable)
      _ ≤ ∑' n, ENNReal.ofReal (b n) := ENNReal.tsum_le_tsum hFn
      _ = ENNReal.ofReal C := (ENNReal.ofReal_tsum_of_nonneg hb0 hb).symm
  have hmeas : Measurable (fun ω => Y i ω ^ m) := (hYm i).pow_const m
  have hnonneg (ω : Ω) : 0 ≤ Y i ω ^ m := pow_nonneg (hY0 i ω) m
  have hint : Integrable (fun ω => Y i ω ^ m) μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg) hmeas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hC)

/-- Small-ball decay becomes an exponential upper tail for the reciprocal.
The prefactor absorbs the finite range below ε₀⁻¹. -/
theorem inverse_nat_tail_of_smallBall
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : ι → Ω → ℝ} {c ε0 : ℝ} (hc : 0 < c) (hε0 : 0 < ε0)
    (hI0 : ∀ i ω, 0 ≤ I i ω) (hsmall : HasUniformOccupationSmallBall μ I c ε0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i : ι) (n : ℕ),
      μ.real {ω | (n : ℝ) ≤ (I i ω)⁻¹} ≤ B * Real.exp (-c * n) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (max 1 (1 / ε0))
  have hK1 : (1 : ℝ) ≤ K := (le_max_left _ _).trans hK
  have hKε : 1 / ε0 ≤ (K : ℝ) := (le_max_right _ _).trans hK
  let B : ℝ := 2 * Real.exp (c * K)
  have hB2 : 2 ≤ B := by
    have h := Real.one_le_exp_iff.mpr (mul_nonneg hc.le (Nat.cast_nonneg K))
    dsimp [B]
    linarith
  refine ⟨B, by linarith, ?_⟩
  intro i n
  by_cases hn : K ≤ n
  · have hnreal : (K : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one (hK1.trans hnreal)
    have hεpos : 0 < 1 / (n : ℝ) := div_pos zero_lt_one hn0
    have hεle : 1 / (n : ℝ) ≤ ε0 := by
      have h := (div_le_iff₀ hε0).mp (hKε.trans hnreal)
      apply (div_le_iff₀ hn0).mpr
      nlinarith
    have hsub : {ω | (n : ℝ) ≤ (I i ω)⁻¹} ⊆ {ω | I i ω ≤ 1 / (n : ℝ)} := by
      intro ω hω
      change (n : ℝ) ≤ (I i ω)⁻¹ at hω
      change I i ω ≤ 1 / (n : ℝ)
      by_cases hz : I i ω = 0
      · simp only [hz, inv_zero] at hω
        linarith
      · have hpos : 0 < I i ω := lt_of_le_of_ne (hI0 i ω) (Ne.symm hz)
        have hω' : (n : ℝ) ≤ 1 / I i ω := by simpa only [one_div] using hω
        have h := (le_div_iff₀ hpos).mp hω'
        apply (le_div_iff₀ hn0).mpr
        nlinarith
    have h := (measureReal_mono hsub).trans (hsmall i _ hεpos hεle)
    have he : -c / (1 / (n : ℝ)) = -c * n := by simp
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right hB2 (Real.exp_pos _).le)
  · have hnreal : (n : ℝ) ≤ K := by exact_mod_cast (show n ≤ K by omega)
    have hdiff : 0 ≤ c * K - c * n := by
      have h := mul_le_mul_of_nonneg_left hnreal hc.le
      linarith
    have he : B * Real.exp (-c * n) = 2 * Real.exp (c * K - c * n) := by
      dsimp [B]
      rw [mul_assoc, ← Real.exp_add]
      simp only [sub_eq_add_neg, neg_mul]
    have h := Real.one_le_exp_iff.mpr hdiff
    have hb : 1 ≤ B * Real.exp (-c * n) := by rw [he]; linarith
    exact measureReal_le_one.trans hb

/-- The measure-theoretic conclusion following equation (11): all natural
inverse moments are integrable and uniformly bounded over the indexed family. -/
theorem uniform_inverse_moments_of_smallBall
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : ι → Ω → ℝ} {c ε0 : ℝ} (hc : 0 < c) (hε0 : 0 < ε0)
    (hIm : ∀ i, Measurable (I i)) (hI0 : ∀ i ω, 0 ≤ I i ω)
    (hsmall : HasUniformOccupationSmallBall μ I c ε0) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => ((I i ω)⁻¹) ^ m) μ ∧
        (∫ ω, ((I i ω)⁻¹) ^ m ∂μ) ≤ C := by
  obtain ⟨B, hB, htail⟩ := inverse_nat_tail_of_smallBall hc hε0 hI0 hsmall
  exact uniform_moments_of_exponential_nat_tail hc hB
    (fun i => (hIm i).inv) (fun i ω => inv_nonneg.mpr (hI0 i ω)) htail

/-- Uniform inverse occupation moments and positive Jacobian moments control
the terminal phase derivative. Young's form of Cauchy–Schwarz suffices. -/
theorem uniform_terminal_inverse_moments
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I J L : ι → Ω → ℝ}
    (hLm : ∀ i, Measurable (L i))
    (hIpos : ∀ i, ∀ᵐ ω ∂μ, 0 < I i ω)
    (hJpos : ∀ i, ∀ᵐ ω ∂μ, 0 < J i ω)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, I i ω / J i ω ^ 2 ≤ |L i ω|)
    (hImom : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => ((I i ω)⁻¹) ^ m) μ ∧ (∫ ω, ((I i ω)⁻¹) ^ m ∂μ) ≤ C)
    (hJmom : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => J i ω ^ m) μ ∧ (∫ ω, J i ω ^ m ∂μ) ≤ C) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => ((|L i ω|)⁻¹) ^ m) μ ∧
        (∫ ω, ((|L i ω|)⁻¹) ^ m ∂μ) ≤ C := by
  intro m
  obtain ⟨CI, hCI, hI⟩ := hImom (2 * m)
  obtain ⟨CJ, hCJ, hJ⟩ := hJmom (4 * m)
  refine ⟨(CI + CJ) / 2, by positivity, ?_⟩
  intro i
  let G : Ω → ℝ := fun ω => (J i ω ^ (4 * m) + ((I i ω)⁻¹) ^ (2 * m)) / 2
  have hG : Integrable G μ := ((hJ i).1.add (hI i).1).div_const 2
  have hp : ∀ᵐ ω ∂μ, ((|L i ω|)⁻¹) ^ m ≤ G ω := by
    filter_upwards [hIpos i, hJpos i, hbound i] with ω hIp hJp hb
    have hratio : 0 < I i ω / J i ω ^ 2 := div_pos hIp (pow_pos hJp 2)
    have hLp : 0 < |L i ω| := hratio.trans_le hb
    have hinv : (|L i ω|)⁻¹ ≤ J i ω ^ 2 / I i ω := by
      have h := one_div_le_one_div_of_le hratio hb
      simpa only [one_div, inv_div] using h
    have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hLp.le) hinv m
    have heq : (J i ω ^ 2 / I i ω) ^ m = J i ω ^ (2 * m) * ((I i ω)⁻¹) ^ m := by
      rw [div_eq_mul_inv, mul_pow, ← pow_mul]
    rw [heq] at hpow
    have hA : (J i ω ^ (2 * m)) ^ 2 = J i ω ^ (4 * m) := by
      rw [← pow_mul]
      congr 1
      omega
    have hB : (((I i ω)⁻¹) ^ m) ^ 2 = ((I i ω)⁻¹) ^ (2 * m) := by
      rw [← pow_mul]
      congr 1
      omega
    have hyoung : J i ω ^ (2 * m) * ((I i ω)⁻¹) ^ m ≤ G ω := by
      dsimp [G]
      rw [← hA, ← hB]
      nlinarith [sq_nonneg (J i ω ^ (2 * m) - ((I i ω)⁻¹) ^ m)]
    exact hpow.trans hyoung
  have hmeas : Measurable (fun ω => ((|L i ω|)⁻¹) ^ m) := by
    simpa only [Real.norm_eq_abs, Pi.inv_apply] using ((hLm i).norm.inv).pow_const m
  have hnonneg (ω : Ω) : 0 ≤ ((|L i ω|)⁻¹) ^ m := by positivity
  have hL : Integrable (fun ω => ((|L i ω|)⁻¹) ^ m) μ := by
    apply hG.mono' hmeas.aestronglyMeasurable
    filter_upwards [hp] with ω hω
    rwa [Real.norm_eq_abs, abs_of_nonneg (hnonneg ω)]
  refine ⟨hL, ?_⟩
  calc
    (∫ ω, ((|L i ω|)⁻¹) ^ m ∂μ) ≤ ∫ ω, G ω ∂μ := integral_mono_ae hL hG hp
    _ = ((∫ ω, J i ω ^ (4 * m) ∂μ) + (∫ ω, ((I i ω)⁻¹) ^ (2 * m) ∂μ)) / 2 := by
      change (∫ ω, (J i ω ^ (4 * m) + ((I i ω)⁻¹) ^ (2 * m)) / 2 ∂μ) = _
      rw [integral_div, integral_add (hJ i).1 (hI i).1]
    _ ≤ (CI + CJ) / 2 := by linarith [(hI i).2, (hJ i).2]

/-- Combining the small-ball estimate with the Jacobian comparison gives
uniform inverse moments of the terminal derivative directly. -/
theorem uniform_terminal_inverse_moments_of_smallBall
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I J L : ι → Ω → ℝ} {c ε0 : ℝ} (hc : 0 < c) (hε0 : 0 < ε0)
    (hIm : ∀ i, Measurable (I i)) (hI0 : ∀ i ω, 0 ≤ I i ω)
    (hLm : ∀ i, Measurable (L i))
    (hsmall : HasUniformOccupationSmallBall μ I c ε0)
    (hJpos : ∀ i, ∀ᵐ ω ∂μ, 0 < J i ω)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, I i ω / J i ω ^ 2 ≤ |L i ω|)
    (hJmom : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => J i ω ^ m) μ ∧ (∫ ω, J i ω ^ m ∂μ) ≤ C) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => ((|L i ω|)⁻¹) ^ m) μ ∧
        (∫ ω, ((|L i ω|)⁻¹) ^ m ∂μ) ≤ C :=
  uniform_terminal_inverse_moments hLm
    (occupation_pos_ae_of_smallBall hc hε0 hsmall) hJpos hbound
    (uniform_inverse_moments_of_smallBall hc hε0 hIm hI0 hsmall) hJmom

end SineBetaBKT
