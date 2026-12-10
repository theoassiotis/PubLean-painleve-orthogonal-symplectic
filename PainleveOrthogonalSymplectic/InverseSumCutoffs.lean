module

public import PainleveOrthogonalSymplectic.OrderedHardEdge
import SymplecticOrthogonal.LaplaceJets
import SymplecticOrthogonal.BesselSummability

/-! The cutoff and tail comparison for the Laplace transforms in (147)–(150).
All point coordinates in this module are at quarter Bessel scale. -/

open Filter MeasureTheory Set SymplecticOrthogonal InverseWishart
open scoped BigOperators ENNReal Topology

namespace PainleveOrthogonalSymplectic

@[expose] public noncomputable section

/-- The inverse-particle weight restricted to the middle window in (151). -/
def inverseWindowWeight (ε c : ℝ) : ℝ → ℝ := (Ico ε c).indicator fun u => u⁻¹

/-- The weight of particles beyond the upper cutoff in (147). -/
def inverseTailWeight (c : ℝ) : ℝ → ℝ := (Ici c).indicator fun u => u⁻¹

def jacobiInverseWindow {N : ℕ} (ε c : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ j, inverseWindowWeight ε c ((N : ℝ) ^ 2 * x j)

def besselInverseWindow (ε c : ℝ) (ω : Omega) : ℝ :=
  ∑' j, inverseWindowWeight ε c (besselPoint ω j)

def jacobiInverseTail {N : ℕ} (c : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ j, inverseTailWeight c ((N : ℝ) ^ 2 * x j)

def besselInverseTail (c : ℝ) (ω : Omega) : ℝ :=
  ∑' j, inverseTailWeight c (besselPoint ω j)

theorem measurable_inverseWindowWeight (ε c : ℝ) : Measurable (inverseWindowWeight ε c) :=
  measurable_inv.indicator measurableSet_Ico

theorem measurable_inverseTailWeight (c : ℝ) : Measurable (inverseTailWeight c) :=
  measurable_inv.indicator measurableSet_Ici

theorem inverseWindowWeight_nonneg {ε c : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    0 ≤ inverseWindowWeight ε c u :=
  indicator_nonneg (s := Ico ε c) (fun _ hu => inv_nonneg.mpr (hε.trans hu.1)) u

theorem inverseTailWeight_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    0 ≤ inverseTailWeight c u :=
  indicator_nonneg (s := Ici c) (fun _ hu => inv_nonneg.mpr (hc.trans hu)) u

theorem continuousAt_inverseWindowWeight {ε c u : ℝ} (hε : 0 < ε)
    (huε : u ≠ ε) (huc : u ≠ c) : ContinuousAt (inverseWindowWeight ε c) u := by
  by_cases hI : u ∈ Ico ε c
  · have hopen : u ∈ Ioo ε c := ⟨lt_of_le_of_ne hI.1 huε.symm, hI.2⟩
    apply (continuousAt_inv₀ ((hε.trans hopen.1).ne')).congr
    filter_upwards [Ioo_mem_nhds hopen.1 hopen.2] with v hv
    exact (indicator_of_mem (Ioo_subset_Ico_self hv) _).symm
  · have hnot : u < ε ∨ c < u := by
      rcases lt_or_gt_of_ne huε with h | h
      · exact Or.inl h
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt (fun hc => hI ⟨h.le, hc⟩)) huc.symm)
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) u).congr
    rcases hnot with h | h
    · filter_upwards [Iio_mem_nhds h] with v hv
      exact (indicator_of_notMem (fun hv' : v ∈ Ico ε c => hv.not_ge hv'.1) _).symm
    · filter_upwards [Ioi_mem_nhds h] with v hv
      exact (indicator_of_notMem (fun hv' : v ∈ Ico ε c => hv.not_ge hv'.2.le) _).symm

private theorem inverseWeight_split {ε c u : ℝ} (hε : ε ≤ u) :
    u⁻¹ = inverseWindowWeight ε c u + inverseTailWeight c u := by
  by_cases hu : u < c
  · rw [inverseWindowWeight, indicator_of_mem (show u ∈ Ico ε c from ⟨hε, hu⟩),
      inverseTailWeight, indicator_of_notMem (show u ∉ Ici c from hu.not_ge), add_zero]
  · rw [inverseWindowWeight, indicator_of_notMem (fun h : u ∈ Ico ε c => hu h.2),
      inverseTailWeight, indicator_of_mem (show u ∈ Ici c from le_of_not_gt hu), zero_add]

private theorem jacobiInverseSum_eq_window_add_tail {N : ℕ} {ε c : ℝ} {x : Fin N → ℝ}
    (hx : ∀ j, ε ≤ (N : ℝ) ^ 2 * x j) :
    jacobiInverseSum x = jacobiInverseWindow ε c x + jacobiInverseTail c x := by
  simp only [jacobiInverseSum, scaledJacobiPowerSum, finitePowerSum, pow_one,
    jacobiInverseWindow, jacobiInverseTail, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => inverseWeight_split (hx j)

private theorem besselInverseSum_eq_window_add_tail {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c)
    {ω : Omega} (hω : Summable (alphaPlus ω)) (hx : ∀ j, ε ≤ besselPoint ω j) :
    besselPowerSum 1 ω = besselInverseWindow ε c ω + besselInverseTail c ω := by
  have hterm (j : ℕ) : (besselPoint ω j)⁻¹ = alphaPlus ω j / 2 :=
    inv_div _ _
  have hS : Summable (fun j => (besselPoint ω j)⁻¹) := by
    simpa only [hterm] using hω.div_const (2 : ℝ)
  have heq : (fun j => (besselPoint ω j)⁻¹) =
      fun j => inverseWindowWeight ε c (besselPoint ω j) + inverseTailWeight c (besselPoint ω j) :=
    funext fun j => inverseWeight_split (hx j)
  rw [heq] at hS
  have hW : Summable (fun j => inverseWindowWeight ε c (besselPoint ω j)) := by
    apply hS.of_nonneg_of_le (fun j => inverseWindowWeight_nonneg hε _)
    intro j
    exact le_add_of_nonneg_right (inverseTailWeight_nonneg hc _)
  have hT : Summable (fun j => inverseTailWeight c (besselPoint ω j)) := by
    apply hS.of_nonneg_of_le (fun j => inverseTailWeight_nonneg hc _)
    intro j
    exact le_add_of_nonneg_left (inverseWindowWeight_nonneg hε _)
  unfold besselInverseWindow besselInverseTail
  rw [← hW.tsum_add hT, ← heq, bessel_firstPowerSum_eq hω]
  simp_rw [hterm, tsum_div_const]

private theorem exp_neg_mul_le_one {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) :
    Real.exp (-z * x) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hx)

private theorem integrable_laplaceIntegrand {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : 0 ≤ᵐ[μ] X) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun ω => Real.exp (-z * X ω)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (hX.const_mul (-z)).exp.aestronglyMeasurable ?_
  filter_upwards [hX₀] with ω hω
  simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using exp_neg_mul_le_one hz hω

private theorem exp_neg_mul_sub_le {z y t : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    ‖Real.exp (-z * (y + t)) - Real.exp (-z * y)‖ ≤ z * t := by
  have hmul : -z * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht
  have h₁ : 0 ≤ 1 - Real.exp (-z * t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr hmul)
  have h₂ : 1 - Real.exp (-z * t) ≤ z * t := by
    linarith only [Real.add_one_le_exp (-z * t), neg_mul z t]
  rw [mul_add, Real.exp_add, ← mul_sub_one, norm_mul,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonpos (by linarith : Real.exp (-z * t) - 1 ≤ 0),
    neg_sub]
  exact (mul_le_of_le_one_left h₁ (exp_neg_mul_le_one hz hy)).trans h₂

/-- Error in a Laplace integral when a cutoff discards an exceptional event and
a nonnegative tail with finite first mean. Neither full first mean is needed. -/
theorem laplace_dist_le_measure_add_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y T : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T)
    (hX₀ : 0 ≤ᵐ[μ] X) (hY₀ : 0 ≤ᵐ[μ] Y) (hT₀ : 0 ≤ᵐ[μ] T)
    {E : Set Ω} (hE : MeasurableSet E) (hcut : ∀ᵐ ω ∂μ, ω ∉ E → X ω = Y ω + T ω)
    {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) (hTail : (∫⁻ ω, ENNReal.ofReal (T ω) ∂μ) ≤ ENNReal.ofReal C) :
    dist (laplace μ X z) (laplace μ Y z) ≤ μ.real E + z * C := by
  have hTi : Integrable T μ := ⟨hT.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hT₀).2 (hTail.trans_lt ENNReal.ofReal_lt_top)⟩
  have hmean : (∫ ω, T ω ∂μ) ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae hT₀ hT.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail).trans_eq (ENNReal.toReal_ofReal hC)
  have hI : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  rw [Real.dist_eq, laplace, laplace, ← integral_sub (integrable_laplaceIntegrand hX hX₀ hz)
    (integrable_laplaceIntegrand hY hY₀ hz), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω + z * T ω ∂μ := by
      apply norm_integral_le_of_norm_le (hI.add (hTi.const_mul z))
      filter_upwards [hcut, hX₀, hY₀, hT₀] with ω hcut hXω hYω hTω
      change _ ≤ E.indicator (fun _ => (1 : ℝ)) ω + z * T ω
      by_cases h : ω ∈ E
      · rw [indicator_of_mem h, Real.norm_eq_abs, abs_le]
        have hTx : 0 ≤ z * T ω := mul_nonneg hz hTω
        constructor <;> linarith [Real.exp_nonneg (-z * X ω), Real.exp_nonneg (-z * Y ω),
          exp_neg_mul_le_one hz hXω, exp_neg_mul_le_one hz hYω]
      · rw [indicator_of_notMem h, zero_add, hcut h]
        exact exp_neg_mul_sub_le hz hYω hTω
    _ = μ.real E + z * ∫ ω, T ω ∂μ := by
      rw [integral_add hI (hTi.const_mul z), integral_indicator_const _ hE,
        smul_eq_mul, mul_one, integral_const_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hmean hz) _

theorem measurable_jacobiInverseWindow (N : ℕ) (ε c : ℝ) :
    Measurable (@jacobiInverseWindow N ε c) :=
  Finset.measurable_sum _ fun j _ =>
    (measurable_inverseWindowWeight ε c).comp ((measurable_pi_apply j).const_mul _)

private theorem measurable_jacobiInverseTail (N : ℕ) (c : ℝ) :
    Measurable (@jacobiInverseTail N c) :=
  Finset.measurable_sum _ fun j _ =>
    (measurable_inverseTailWeight c).comp ((measurable_pi_apply j).const_mul _)

theorem measurable_besselInverseWindow (ε c : ℝ) : Measurable (besselInverseWindow ε c) :=
  Measurable.tsum fun j =>
    (measurable_inverseWindowWeight ε c).comp ((measurable_pi_apply j).comp measurable_besselPoint)

private theorem measurable_besselInverseTail (c : ℝ) : Measurable (besselInverseTail c) :=
  Measurable.tsum fun j =>
    (measurable_inverseTailWeight c).comp ((measurable_pi_apply j).comp measurable_besselPoint)

private theorem measurableSet_exists_le {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {v : ι → Ω → ℝ} (hv : ∀ i, Measurable (v i)) (ε : ℝ) :
    MeasurableSet {ω | ∃ i, v i ω ≤ ε} := by
  rw [show {ω | ∃ i, v i ω ≤ ε} = ⋃ i, {ω | v i ω ≤ ε} by ext ω; simp]
  exact MeasurableSet.iUnion fun i => measurableSet_le (hv i) measurable_const

/-- The finite-side cutoff error from (150), with the near-zero and tail
expectations supplied separately by the first intensity. -/
theorem jacobi_laplace_dist_window_le (N : ℕ) {a b ε c z C : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hε : 0 ≤ ε) (hc : 0 ≤ c) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hTail : (∫⁻ x, ENNReal.ofReal (jacobiInverseTail c x) ∂jacobiLaw N a b) ≤ ENNReal.ofReal C) :
    dist (laplace (jacobiLaw N a b) jacobiInverseSum z)
        (laplace (jacobiLaw N a b) (jacobiInverseWindow ε c) z) ≤
      (jacobiLaw N a b).real {x | ∃ j, (N : ℝ) ^ 2 * x j ≤ ε} + z * C := by
  have : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  apply laplace_dist_le_measure_add_tail
    (measurable_scaledJacobiPowerSum N 1) (measurable_jacobiInverseWindow N ε c)
    (measurable_jacobiInverseTail N c) (ae_scaledJacobiPowerSum_one_nonneg N a b)
  · exact ae_of_all _ fun x => Finset.sum_nonneg fun j _ => inverseWindowWeight_nonneg hε _
  · exact ae_of_all _ fun x => Finset.sum_nonneg fun j _ => inverseTailWeight_nonneg hc _
  · exact measurableSet_exists_le (fun j => (measurable_pi_apply j).const_mul _) _
  · exact ae_of_all _ fun x hx => jacobiInverseSum_eq_window_add_tail fun j =>
      le_of_lt (lt_of_not_ge fun hj => hx ⟨j, hj⟩)
  · exact hC
  · exact hz
  · exact hTail

/-- The Bessel-side cutoff error from (150), for the all-shape Bessel law. -/
theorem bessel_laplace_dist_window_le {a ε c z C : ℝ} (ha : -1 < a)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν)
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hTail : (∫⁻ ω, ENNReal.ofReal (besselInverseTail c ω) ∂ν.toMeasure) ≤ ENNReal.ofReal C) :
    dist (laplace ν.toMeasure (besselPowerSum 1) z)
        (laplace ν.toMeasure (besselInverseWindow ε c) z) ≤
      ν.toMeasure.real {ω | ∃ j, besselPoint ω j ≤ ε} + z * C := by
  apply laplace_dist_le_measure_add_tail (measurable_besselPowerSum 1)
    (measurable_besselInverseWindow ε c) (measurable_besselInverseTail c)
  · exact ae_of_all _ fun _ => ENNReal.toReal_nonneg
  · exact ae_of_all _ fun _ => tsum_nonneg fun _ => inverseWindowWeight_nonneg hε _
  · exact ae_of_all _ fun _ => tsum_nonneg fun _ => inverseTailWeight_nonneg hc _
  · exact measurableSet_exists_le (fun j => (measurable_pi_apply j).comp measurable_besselPoint) _
  · filter_upwards [ae_summable_alphaPlus_of_isBesselLaw ha hν] with ω hω hE
    exact besselInverseSum_eq_window_add_tail hε hc hω fun j =>
      le_of_lt (lt_of_not_ge fun hj => hE ⟨j, hj⟩)
  · exact hC
  · exact hz
  · exact hTail

end
end PainleveOrthogonalSymplectic
