module

public import SymplecticOrthogonal.BesselQuarterCorrelation
public import InverseWishart.FactorialMeasure
import all InverseWishart.FactorialMeasure
import InverseWishart.LaguerreHardEdge
import Batteries.Tactic.OpenPrivate

/-! The Borel factorial measures of the quarter-scale Bessel process.
The measure-uniqueness argument follows `ISDE.InverseWishartFactorialMeasures`
 using the same pinned
inverse-Wishart integration lemmas. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

open private lintegral_factorialMeasure finiteOnCompacts_of_lintegral_test
  lintegral_labelMeasure measurable_labelObs labelObs labelLocations positiveLabels labelMeasure
  measurable_labelLocations measurableSet_positiveLabels
  from InverseWishart.FactorialMeasure

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open InverseWishart InverseWishart.Draft

/-- Push the native factorial measure through the reciprocal map on every label. -/
def quarterBesselFactorialMeasure (r : ℕ) (μ : Measure Omega) : Measure (Fin r → Positive) :=
  (factorialMeasure r μ).map (quarterReciprocal r)

/-- The determinant density of the quarter-scale factorial measure. -/
def quarterBesselCorrelationMeasure (a : ℝ) (r : ℕ) : Measure (Fin r → Positive) :=
  (Measure.pi fun _ : Fin r => positiveLebesgue).withDensity
    (fun x => ENNReal.ofReal (kernelDet (quarterBesselKernel a) x))

private theorem measurable_quarterBesselKernel (a : ℝ) (ha : -1 < a) :
    Measurable (fun p : Positive × Positive => quarterBesselKernel a p.1 p.2) := by
  let T := reciprocalPositive (c := 2) (by norm_num)
  let U := fun p : Positive × Positive => (T p.1, T p.2)
  let J := fun p : Positive × Positive => (2 : ℝ) / ((T p.1).val * (T p.2).val)
  have hU : Measurable U :=
    (T.continuous.measurable.comp measurable_fst).prodMk
      (T.continuous.measurable.comp measurable_snd)
  have hJ : Measurable J := measurable_const.div
    (((measurable_subtype_coe.comp T.continuous.measurable).comp measurable_fst).mul
      ((measurable_subtype_coe.comp T.continuous.measurable).comp measurable_snd))
  have hEq : (fun p : Positive × Positive => quarterBesselKernel a p.1 p.2) =
      fun p => (J p)⁻¹ * inverseBesselKernel a (U p).1 (U p).2 := by
    funext p
    have h₁ : T (T p.1) = p.1 := T.left_inv p.1
    have h₂ : T (T p.2) = p.2 := T.left_inv p.2
    have h := inverseBesselKernel_eq_quarter a (T p.1) (T p.2)
    change inverseBesselKernel a (T p.1) (T p.2) =
      J p * quarterBesselKernel a (T (T p.1)) (T (T p.2)) at h
    change _ = (J p)⁻¹ * inverseBesselKernel a (T p.1) (T p.2)
    rw [h, h₁, h₂, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact (div_pos (by norm_num) (mul_pos (T p.1).property (T p.2).property)).ne'
  rw [hEq]
  exact hJ.inv.mul <| (measurable_inverseBesselKernel_of_limit
    (inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit) a ha).comp hU

private theorem quarterBesselKernelDet_nonneg {r : ℕ} (a : ℝ) (ha : -1 < a)
    (x : Fin r → Positive) : 0 ≤ kernelDet (quarterBesselKernel a) x := by
  let T := quarterReciprocal r
  have hT : T (T x) = x := T.left_inv x
  have hn := inverseBesselKernelDet_nonneg_of_limit
    (inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit) a ha (T x)
  have h := inverseBesselCorrelation_eq_quarter a (fun _ : Fin r → Positive => 1) (T x)
  simp only [correlationTest, Function.comp_apply, one_mul] at h
  change kernelDet (inverseBesselKernel a) (T x) =
    (2 ^ r * ∏ i, ((T x i).val ^ 2)⁻¹) * kernelDet (quarterBesselKernel a) (T (T x)) at h
  rw [hT] at h
  rw [h] at hn
  have hJ : 0 < (2 : ℝ) ^ r * ∏ i, ((T x i).val ^ 2)⁻¹ :=
    mul_pos (by positivity) (Finset.prod_pos fun i _ => inv_pos.mpr (sq_pos_of_pos (T x i).property))
  exact nonneg_of_mul_nonneg_right hn hJ

/-- The native positive factorial measure agrees with the quarter-scale
correlation density after the reciprocal pushforward. -/
theorem quarterBesselFactorialMeasure_eq {a : ℝ} (ha : -1 < a)
    (ν : ProbabilityMeasure Omega) (hν : IsBesselLaw a ν) (r : ℕ) :
    quarterBesselFactorialMeasure (r + 1) ν.toMeasure = quarterBesselCorrelationMeasure a (r + 1) := by
  let μ := quarterBesselFactorialMeasure (r + 1) ν.toMeasure
  let ρ := quarterBesselCorrelationMeasure a (r + 1)
  have hn := quarterBesselKernelDet_nonneg (r := r + 1) a ha
  have hm : Measurable (kernelDet (n := r + 1) (quarterBesselKernel a)) := by
    have hm' := measurable_correlationTest (r := r + 1) (φ := fun _ => 1)
      (measurable_quarterBesselKernel a ha) measurable_const
    have heq : correlationTest (quarterBesselKernel a) (fun _ : Fin (r + 1) → Positive => 1) =
        kernelDet (quarterBesselKernel a) := funext fun _ => one_mul _
    rwa [heq] at hm'
  have hTest {φ : (Fin (r + 1) → Positive) → ℝ} (hφ : Continuous φ)
      (hs : HasCompactSupport φ) (hp : ∀ x, 0 ≤ φ x) :
      (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) = (∫⁻ x, ENNReal.ofReal (φ x) ∂ρ) ∧
        (∫⁻ x, ENNReal.ofReal (φ x) ∂ρ) < ∞ := by
    let T := quarterReciprocal (r + 1)
    obtain ⟨hI, hJ, hE⟩ := quarterBesselFactorial_correlation_integral hν r hφ hs
    have he₁ : (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) =
        ENNReal.ofReal (∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure) := by
      change (∫⁻ x, ENNReal.ofReal (φ x) ∂(factorialMeasure (r + 1) ν.toMeasure).map T) = _
      rw [lintegral_map hφ.measurable.ennreal_ofReal T.continuous.measurable]
      exact lintegral_factorialMeasure ν.toMeasure (hφ.comp T.continuous).measurable
        (hs.comp_homeomorph T) (fun x => hp (T x)) hI
    have he₂ : (∫⁻ x, ENNReal.ofReal (φ x) ∂ρ) =
        ENNReal.ofReal (∫ x, correlationTest (quarterBesselKernel a) φ x
          ∂(Measure.pi fun _ : Fin (r + 1) => positiveLebesgue)) := by
      change (∫⁻ x, ENNReal.ofReal (φ x) ∂(Measure.pi fun _ : Fin (r + 1) => positiveLebesgue).withDensity
        (fun x => ENNReal.ofReal (kernelDet (quarterBesselKernel a) x))) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hφ.measurable.ennreal_ofReal,
        ofReal_integral_eq_lintegral_ofReal hJ (ae_of_all _ fun x => mul_nonneg (hp x) (hn x))]
      apply lintegral_congr
      intro x
      change ENNReal.ofReal (kernelDet (quarterBesselKernel a) x) * ENNReal.ofReal (φ x) =
        ENNReal.ofReal (φ x * kernelDet (quarterBesselKernel a) x)
      rw [ENNReal.ofReal_mul (hp x), mul_comm]
    exact ⟨he₁.trans ((congrArg ENNReal.ofReal hE).trans he₂.symm),
      he₂.trans_lt ENNReal.ofReal_lt_top⟩
  let : LocallyCompactSpace Positive := isOpen_Ioi.locallyCompactSpace
  let : IsFiniteMeasureOnCompacts ρ :=
    finiteOnCompacts_of_lintegral_test ρ fun hφ hs hp => (hTest hφ hs hp).2
  let : IsFiniteMeasureOnCompacts μ :=
    finiteOnCompacts_of_lintegral_test μ fun hφ hs hp =>
      (hTest hφ hs hp).1.trans_lt (hTest hφ hs hp).2
  change μ = ρ
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  have hφ : Continuous (fun x => (f x : ℝ)) := NNReal.continuous_coe.comp f.continuous
  have hp (x) : 0 ≤ (f x : ℝ) := NNReal.coe_nonneg _
  have hs : HasCompactSupport (fun x => (f x : ℝ)) := by
    have heq : Function.support (fun x => (f x : ℝ)) = Function.support f := by
      ext x
      simp [Function.support]
    simpa only [HasCompactSupport, tsupport, heq] using f.hasCompactSupport
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hφ.measurable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hφ.measurable.aestronglyMeasurable,
    (hTest hφ hs hp).1]

/-- Nonnegative Borel tests in the native factorial measure are the corresponding
label sums in quarter coordinates, with the native convention on zero labels. -/
theorem lintegral_quarterBesselFactorialMeasure {r : ℕ} (μ : Measure Omega)
    {φ : (Fin r → Positive) → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ x, φ x ∂quarterBesselFactorialMeasure r μ) =
      ∫⁻ ω, ∑' labels : Fin r ↪ ℕ,
        if h : ∀ j, 0 < alphaPlus ω (labels j) then
          φ (fun j => ⟨besselPoint ω (labels j), div_pos (by norm_num) (h j)⟩)
        else 0 ∂μ := by
  classical
  have : Countable (Fin r ↪ ℕ) := Function.Embedding.coe_injective.countable
  let T := quarterReciprocal r
  have hψ : Measurable (φ ∘ T) := hφ.comp T.continuous.measurable
  rw [quarterBesselFactorialMeasure, lintegral_map hφ T.continuous.measurable,
    factorialMeasure, lintegral_sum_measure]
  change (∑' e : Fin r ↪ ℕ, ∫⁻ x, (φ ∘ T) x ∂labelMeasure μ e) = _
  simp_rw [lintegral_labelMeasure μ _ hψ]
  rw [← lintegral_tsum (fun e => (measurable_labelObs e hψ).aemeasurable)]
  apply lintegral_congr
  intro ω
  apply tsum_congr
  intro e
  unfold labelObs
  by_cases h : ∀ j, 0 < alphaPlus ω (e j)
  · have hm : ω ∈ positiveLabels e := h
    rw [dite_eq_left hm, dite_eq_left h]
    rfl
  · have hm : ω ∉ positiveLabels e := h
    rw [dite_eq_right hm, dite_eq_right h]

/-- Borel tests, including indicators of compact windows, may be integrated
against the quarter-scale determinant density. -/
theorem lintegral_quarterBessel_correlation_eq_labelTest {a : ℝ} (ha : -1 < a)
    (ν : ProbabilityMeasure Omega) (hν : IsBesselLaw a ν) (r : ℕ)
    {φ : (Fin (r + 1) → Positive) → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ x, φ x ∂quarterBesselCorrelationMeasure a (r + 1)) =
      ∫⁻ ω, ∑' labels : Fin (r + 1) ↪ ℕ,
        if h : ∀ j, 0 < alphaPlus ω (labels j) then
          φ (fun j => ⟨besselPoint ω (labels j), div_pos (by norm_num) (h j)⟩)
        else 0 ∂ν.toMeasure := by
  rw [← quarterBesselFactorialMeasure_eq ha ν hν r]
  exact lintegral_quarterBesselFactorialMeasure ν.toMeasure hφ

private theorem measurable_quarterBesselFactorialTest {r : ℕ} {φ : (Fin r → Positive) → ℝ}
    (hφ : Measurable φ) : Measurable (quarterBesselFactorialTest φ) := by
  classical
  have : Countable (Fin r ↪ ℕ) := Function.Embedding.coe_injective.countable
  apply Measurable.tsum
  intro e
  have hm : Measurable (fun ω : Omega => if hp : ω ∈ positiveLabels e then
      (φ ∘ quarterReciprocal r) (labelLocations e ⟨ω, hp⟩) else 0) :=
    ((hφ.comp (quarterReciprocal r).continuous.measurable).comp
      (measurable_labelLocations e)).dite measurable_const (measurableSet_positiveLabels e)
  convert hm using 1
  funext ω
  by_cases hp : ∀ j, 0 < alphaPlus ω (e j)
  · have hmem : ω ∈ positiveLabels e := hp
    rw [dite_eq_left hp, dite_eq_left hmem]
    rfl
  · have hmem : ω ∉ positiveLabels e := hp
    rw [dite_eq_right hp, dite_eq_right hmem]

/-- Nonnegative bounded Borel tests supported in a compact set give the same
real integrability and expectation as continuous compact tests. -/
theorem quarterBesselFactorial_correlation_integral_of_nonnegative {a : ℝ} (ha : -1 < a)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (r : ℕ)
    {φ : (Fin (r + 1) → Positive) → ℝ} (hφ : Measurable φ) (hp : ∀ x, 0 ≤ φ x)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, φ x ≤ C)
    {S : Set (Fin (r + 1) → Positive)} (hS : IsCompact S) (hs : Function.support φ ⊆ S) :
    Integrable (quarterBesselFactorialTest φ) ν.toMeasure ∧
    Integrable (correlationTest (quarterBesselKernel a) φ)
      (Measure.pi fun _ : Fin (r + 1) => positiveLebesgue) ∧
    (∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure) =
      ∫ x, correlationTest (quarterBesselKernel a) φ x ∂(Measure.pi fun _ : Fin (r + 1) => positiveLebesgue) := by
  let : LocallyCompactSpace Positive := isOpen_Ioi.locallyCompactSpace
  obtain ⟨ψ, hψone, hψs, _, hψ⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hS
    isOpen_univ (subset_univ S)
  let K := quarterBesselKernel a
  let μ := Measure.pi fun _ : Fin (r + 1) => positiveLebesgue
  have hn (x : Fin (r + 1) → Positive) : 0 ≤ kernelDet K x := quarterBesselKernelDet_nonneg a ha x
  have hK := measurable_quarterBesselKernel a ha
  have hm : Measurable (kernelDet (n := r + 1) K) := by
    have h := measurable_correlationTest hK (φ := fun _ : Fin (r + 1) → Positive => 1) measurable_const
    rwa [show correlationTest K (fun _ : Fin (r + 1) → Positive => 1) = kernelDet K from
      funext fun _ => one_mul _] at h
  have hfs : HasCompactSupport φ := hS.of_isClosed_subset isClosed_closure (closure_minimal hs hS.isClosed)
  have hJ : Integrable (correlationTest K φ) μ := by
    have hJψ := (quarterBesselFactorial_correlation_integral hν r ψ.continuous hψs).2.1
    apply (hJψ.const_mul C).mono' (measurable_correlationTest hK hφ).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖φ x * kernelDet K x‖ ≤ C * (ψ x * kernelDet K x)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp x) (hn x)), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hn x)
    by_cases hx : x ∈ S
    · rw [hψone hx, Pi.one_apply, mul_one]
      exact hbound x
    · have hz : φ x = 0 := by by_contra h; exact hx (hs h)
      rw [hz]
      exact mul_nonneg hC (hψ x).1
  have hsumm (ω : Omega) : Summable (factorialLabelTerm (φ ∘ quarterReciprocal (r + 1)) (alphaPlus ω)) := by
    obtain ⟨L, hL⟩ := factorialLabelTerm_finite (hfs.comp_homeomorph (quarterReciprocal _)) ω
    exact summable_of_ne_finset_zero hL
  have hObs (ω : Omega) (e : Fin (r + 1) ↪ ℕ) :
      0 ≤ factorialLabelTerm (φ ∘ quarterReciprocal (r + 1)) (alphaPlus ω) e := by
    unfold factorialLabelTerm
    split
    · exact hp _
    · rfl
  have hnnO : 0 ≤ᵐ[ν.toMeasure] quarterBesselFactorialTest φ :=
    ae_of_all _ fun ω => tsum_nonneg (hObs ω)
  have hEn := lintegral_quarterBessel_correlation_eq_labelTest ha ν hν r hφ.ennreal_ofReal
  have hE : (∫⁻ ω, ENNReal.ofReal (quarterBesselFactorialTest φ ω) ∂ν.toMeasure) =
      ENNReal.ofReal (∫ x, correlationTest K φ x ∂μ) := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal (φ x) ∂quarterBesselCorrelationMeasure a (r + 1) := by
        rw [hEn]
        apply lintegral_congr
        intro ω
        change ENNReal.ofReal (∑' e, factorialLabelTerm (φ ∘ quarterReciprocal (r + 1)) (alphaPlus ω) e) = _
        rw [ENNReal.ofReal_tsum_of_nonneg (hObs ω) (hsumm ω)]
        apply tsum_congr
        intro e
        unfold factorialLabelTerm
        by_cases he : ∀ j, 0 < alphaPlus ω (e j)
        · rw [dite_eq_left he, dite_eq_left he]
          rfl
        · rw [dite_eq_right he, dite_eq_right he, ENNReal.ofReal_zero]
      _ = _ := by
        change (∫⁻ x, ENNReal.ofReal (φ x) ∂μ.withDensity
          (fun x => ENNReal.ofReal (kernelDet K x))) = _
        rw [lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hφ.ennreal_ofReal,
          ofReal_integral_eq_lintegral_ofReal hJ (ae_of_all _ fun x => mul_nonneg (hp x) (hn x))]
        apply lintegral_congr
        intro x
        change ENNReal.ofReal (kernelDet K x) * ENNReal.ofReal (φ x) =
          ENNReal.ofReal (φ x * kernelDet K x)
        rw [ENNReal.ofReal_mul (hp x), mul_comm]
  have hI : Integrable (quarterBesselFactorialTest φ) ν.toMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable (measurable_quarterBesselFactorialTest hφ).aestronglyMeasurable
      hnnO).mp ((hE.trans_ne ENNReal.ofReal_ne_top))
  refine ⟨hI, hJ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnnO] at hE
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnnO)
    (integral_nonneg fun x => mul_nonneg (hp x) (hn x))).mp hE

/-- Real bounded Borel tests on compact windows satisfy the quarter-scale
factorial correlation identity. -/
theorem quarterBesselFactorial_correlation_integral_borel {a : ℝ} (ha : -1 < a)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (r : ℕ)
    {φ : (Fin (r + 1) → Positive) → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |φ x| ≤ C)
    {S : Set (Fin (r + 1) → Positive)} (hS : IsCompact S) (hs : Function.support φ ⊆ S) :
    Integrable (quarterBesselFactorialTest φ) ν.toMeasure ∧
    Integrable (correlationTest (quarterBesselKernel a) φ)
      (Measure.pi fun _ : Fin (r + 1) => positiveLebesgue) ∧
    (∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure) =
      ∫ x, correlationTest (quarterBesselKernel a) φ x ∂(Measure.pi fun _ : Fin (r + 1) => positiveLebesgue) := by
  let p := fun x => max (0 : ℝ) (φ x)
  let q := fun x => max (0 : ℝ) (-φ x)
  have hz (x) (hx : x ∉ S) : φ x = 0 := by by_contra h; exact hx (hs h)
  have hps : Function.support p ⊆ S := by
    intro x hx
    by_contra h
    exact hx (by simp [p, hz x h])
  have hqs : Function.support q ⊆ S := by
    intro x hx
    by_contra h
    exact hx (by simp [q, hz x h])
  have hd (x) : φ x = p x - q x := by
    rcases le_total 0 (φ x) with h | h
    · simp [p, q, max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · simp [p, q, max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  obtain ⟨hpI, hpJ, hpE⟩ := quarterBesselFactorial_correlation_integral_of_nonnegative ha hν r
    (measurable_const.max hφ) (fun x => le_max_left ..) hC
    (fun x => max_le hC ((le_abs_self (φ x)).trans (hbound x))) hS hps
  obtain ⟨hqI, hqJ, hqE⟩ := quarterBesselFactorial_correlation_integral_of_nonnegative ha hν r
    (measurable_const.max hφ.neg) (fun x => le_max_left ..) hC
    (fun x => max_le hC ((neg_le_abs (φ x)).trans (hbound x))) hS hqs
  let T := quarterReciprocal (r + 1)
  have hsum (f : (Fin (r + 1) → Positive) → ℝ) (hf : Function.support f ⊆ S) (ω : Omega) :
      Summable (factorialLabelTerm (f ∘ T) (alphaPlus ω)) := by
    have hfs : HasCompactSupport f := hS.of_isClosed_subset isClosed_closure (closure_minimal hf hS.isClosed)
    obtain ⟨L, hL⟩ := factorialLabelTerm_finite (hfs.comp_homeomorph T) ω
    exact summable_of_ne_finset_zero hL
  have hO : quarterBesselFactorialTest φ = quarterBesselFactorialTest p - quarterBesselFactorialTest q := by
    funext ω
    change (∑' e, factorialLabelTerm (φ ∘ T) (alphaPlus ω) e) =
      (∑' e, factorialLabelTerm (p ∘ T) (alphaPlus ω) e) -
        ∑' e, factorialLabelTerm (q ∘ T) (alphaPlus ω) e
    rw [← (hsum p hps ω).tsum_sub (hsum q hqs ω)]
    apply tsum_congr
    intro e
    unfold factorialLabelTerm
    by_cases he : ∀ j, 0 < alphaPlus ω (e j)
    · simp only [dite_eq_left he, Function.comp_apply, hd]
    · simp only [dite_eq_right he, sub_zero]
  have hK : correlationTest (quarterBesselKernel a) φ =
      correlationTest (quarterBesselKernel a) p - correlationTest (quarterBesselKernel a) q := by
    funext x
    change φ x * _ = p x * _ - q x * _
    rw [hd, sub_mul]
  rw [hO, hK]
  refine ⟨hpI.sub hqI, hpJ.sub hqJ, ?_⟩
  exact (integral_sub hpI hqI).trans ((congrArg₂ (· - ·) hpE hqE).trans (integral_sub hpJ hqJ).symm)

end SymplecticOrthogonal
