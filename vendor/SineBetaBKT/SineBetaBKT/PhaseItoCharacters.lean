module

public import SineBetaBKT.PhaseIto
public import SineBetaBKT.PhaseGenerator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! Applying the finite-driver Itô identity to the real and imaginary parts of a
phase character yields the exact Fourier generator in source time. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.PhaseIto

open Set Filter MeasureTheory ProbabilityTheory SineBetaBKT.Fourier
open LaguerreGeneral.Internal
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_of_time_integral {m A V : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hT : 0 < T) (hA : Continuous A) (hV : Continuous V)
    (h : ∀ S : ℝ≥0, m S - m 0 =
      (∫ r in Ioc (0 : ℝ) (S : ℝ), A r.toNNReal) +
        (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (S : ℝ), V r.toNNReal) :
    HasDerivAt (fun t : ℝ => m t.toNNReal) (A T + (1 / 2 : ℝ) * V T) (T : ℝ) := by
  have hAr : Continuous (fun t : ℝ => A t.toNNReal) := hA.comp continuous_real_toNNReal
  have hVr : Continuous (fun t : ℝ => V t.toNNReal) := hV.comp continuous_real_toNNReal
  have h₁ : HasDerivAt (fun t : ℝ => ∫ r in (0 : ℝ)..t, A r.toNNReal) (A T) (T : ℝ) := by
    simpa only [Real.toNNReal_coe] using
      (hAr.integral_hasStrictDerivAt (0 : ℝ) (T : ℝ)).hasDerivAt
  have h₂ : HasDerivAt (fun t : ℝ => ∫ r in (0 : ℝ)..t, V r.toNNReal) (V T) (T : ℝ) := by
    simpa only [Real.toNNReal_coe] using
      (hVr.integral_hasStrictDerivAt (0 : ℝ) (T : ℝ)).hasDerivAt
  have hD : HasDerivAt (fun t : ℝ => m 0 +
      ((∫ r in (0 : ℝ)..t, A r.toNNReal) + (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..t, V r.toNNReal))
      (A T + (1 / 2 : ℝ) * V T) (T : ℝ) := by
    exact (h₁.fun_add (h₂.const_mul (1 / 2))).const_add (m 0)
  apply hD.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < T from hT)] with t ht
  have he := h t.toNNReal
  rw [Real.coe_toNNReal t ht.le, ← intervalIntegral.integral_of_le ht.le,
    ← intervalIntegral.integral_of_le ht.le] at he
  linarith [he]

private theorem hasDerivAt_expected_test
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (U b : ℝ≥0 → Ω → ℝ)
    (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (hbA : StronglyAdapted ℱ b) (hbC : ∀ᵐ ω ∂P, Continuous (fun t => b t ω))
    (Cb : ℝ≥0) (hbB : ∀ᵐ ω ∂P, ∀ t, ‖b t ω‖ ≤ (Cb : ℝ))
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (C : α → ℝ≥0) (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C j : ℝ))
    (hUI : ∀ S, (fun ω => U S ω - U 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) S ω)
    (g dg ddg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : ∀ x, HasDerivAt dg (ddg x) x)
    (hddgc : Continuous ddg)
    (G D E : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ (G : ℝ))
    (hd : ∀ x, ‖dg x‖ ≤ (D : ℝ)) (he : ∀ x, ‖ddg x‖ ≤ (E : ℝ))
    {T : ℝ≥0} (hT : 0 < T) :
    HasDerivAt (fun t : ℝ => ∫ ω, g (U t.toNNReal ω) ∂P)
      ((∫ ω, dg (U T ω) * b T ω ∂P) +
        (1 / 2 : ℝ) * ∫ ω, ddg (U T ω) * ∑ j, K j T ω * K j T ω ∂P) (T : ℝ) := by
  have hdgc : Continuous dg := continuous_iff_continuousAt.mpr fun x => (hdg x).continuousAt
  let A : ℝ≥0 → Ω → ℝ := fun t ω => dg (U t ω) * b t ω
  let V : ℝ≥0 → Ω → ℝ := fun t ω => ddg (U t ω) * ∑ j, K j t ω * K j t ω
  have hAm t : AEStronglyMeasurable (A t) P :=
    (((hdgc.comp_stronglyMeasurable (hUa t)).mul (hbA t)).mono (ℱ.le t)).aestronglyMeasurable
  have hVm t : AEStronglyMeasurable (V t) P := by
    have h : StronglyMeasurable[ℱ t] (V t) :=
      (hddgc.comp_stronglyMeasurable (hUa t)).mul
        (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hKa j t).mul (hKa j t))
    exact (h.mono (ℱ.le t)).aestronglyMeasurable
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [hUc, hbC] with ω hu hb
    exact (hdgc.comp hu).mul hb
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) := by
    filter_upwards [hUc, ae_all_iff.mpr hKc] with ω hu hk
    exact (hddgc.comp hu).mul (continuous_finsetSum _ (fun j _ => (hk j).mul (hk j)))
  have hAb : ∀ᵐ ω ∂P, ∀ t, ‖A t ω‖ ≤ ((D * Cb : ℝ≥0) : ℝ) := by
    filter_upwards [hbB] with ω hω
    intro t
    simp only [A, norm_mul, NNReal.coe_mul]
    exact mul_le_mul (hd _) (hω t) (norm_nonneg _) (NNReal.coe_nonneg D)
  have hVb : ∀ᵐ ω ∂P, ∀ t, ‖V t ω‖ ≤ ((E * ∑ j, C j * C j : ℝ≥0) : ℝ) := by
    filter_upwards [ae_all_iff.mpr hKb] with ω hω
    intro t
    simp only [V, norm_mul, NNReal.coe_mul, NNReal.coe_sum]
    apply mul_le_mul (he _) _ (norm_nonneg _) (NNReal.coe_nonneg E)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => by
      rw [norm_mul]
      exact mul_le_mul (hω j t) (hω j t) (norm_nonneg _) (NNReal.coe_nonneg _)))
  exact hasDerivAt_of_time_integral hT
    (bounded_process_expectation_continuous A hAm hAc _ hAb)
    (bounded_process_expectation_continuous V hVm hVc _ hVb)
    (scalar_ito_expectation_of_bounded_coefficients B hB ℱ hBa hind hcross hjoint
      U b hUa hUc hbA hbC Cb hbB K hKa hKc C hKb hUI g dg ddg hgc hg hdg G D E hgb hd he)

private theorem phaseCharacter_eq_trig (n : ℤ) (z : ℝ) :
    phaseCharacter n z =
      (Real.cos ((n : ℝ) * z) : ℂ) + (Real.sin ((n : ℝ) * z) : ℂ) * Complex.I := by
  have h : Complex.I * (n : ℂ) * (z : ℂ) = (((n : ℝ) * z : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [phaseCharacter, h, Complex.exp_ofReal_mul_I]

set_option backward.isDefEq.respectTransparency false in
/-- Itô gives the expected phase-character derivative at an interior time of a
genuine finite-driver SDE. At the chosen time the drift and variance are those
of the source phase. The coefficients away from this time can use a clamped clock. -/
theorem hasDerivAt_phaseCharacter_expectation
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (U b : ℝ≥0 → Ω → ℝ)
    (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (hbA : StronglyAdapted ℱ b) (hbC : ∀ᵐ ω ∂P, Continuous (fun t => b t ω))
    (Cb : ℝ≥0) (hbB : ∀ᵐ ω ∂P, ∀ t, ‖b t ω‖ ≤ (Cb : ℝ))
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (C : α → ℝ≥0) (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C j : ℝ))
    (hUI : ∀ S, (fun ω => U S ω - U 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) S ω)
    {T : ℝ≥0} (hT : 0 < T) {a x : ℝ}
    (hbT : ∀ᵐ ω ∂P, b T ω = a * x / 2 - a * Real.sin (U T ω))
    (hKT : ∀ᵐ ω ∂P, ∑ j, K j T ω * K j T ω = 2 * (1 - Real.cos (U T ω)))
    (n : ℤ) :
    HasDerivAt (fun t : ℝ => ∫ ω, phaseCharacter n (U t.toNNReal ω) ∂P)
      (∫ ω, phaseItoGenerator a x n (U T ω) ∂P) (T : ℝ) := by
  let p : ℝ := n
  let c := fun z : ℝ => Real.cos (p * z)
  let s := fun z : ℝ => Real.sin (p * z)
  let dc := fun z : ℝ => -p * s z
  let ds := fun z : ℝ => p * c z
  let ddc := fun z : ℝ => -p ^ 2 * c z
  let dds := fun z : ℝ => -p ^ 2 * s z
  let M : ℝ≥0 := ⟨|p|, abs_nonneg _⟩
  have hc z : HasDerivAt c (dc z) z := by
    convert (Real.hasDerivAt_cos (p * z)).comp z ((hasDerivAt_id z).const_mul p) using 1
    · rfl
    · simp only [dc, s]
      ring
  have hs z : HasDerivAt s (ds z) z := by
    convert (Real.hasDerivAt_sin (p * z)).comp z ((hasDerivAt_id z).const_mul p) using 1
    · rfl
    · simp only [ds, c]
      ring
  have hdc z : HasDerivAt dc (ddc z) z := by
    convert (hs z).const_mul (-p) using 1
    simp [ddc, ds, pow_two, mul_assoc]
  have hds z : HasDerivAt ds (dds z) z := by
    convert (hc z).const_mul p using 1
    simp [dds, dc, pow_two, mul_assoc]
  have hcb z : ‖c z‖ ≤ (1 : ℝ≥0) := Real.abs_cos_le_one _
  have hsb z : ‖s z‖ ≤ (1 : ℝ≥0) := Real.abs_sin_le_one _
  have hdcb z : ‖dc z‖ ≤ (M : ℝ) := by
    simp only [dc, norm_mul, norm_neg, Real.norm_eq_abs, M]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hdsb z : ‖ds z‖ ≤ (M : ℝ) := by
    simp only [ds, norm_mul, Real.norm_eq_abs, M]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hddcb z : ‖ddc z‖ ≤ ((M ^ 2 : ℝ≥0) : ℝ) := by
    simp only [ddc, norm_mul, norm_neg, norm_pow, Real.norm_eq_abs, NNReal.coe_pow, M]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have hddsb z : ‖dds z‖ ≤ ((M ^ 2 : ℝ≥0) : ℝ) := by
    simp only [dds, norm_mul, norm_neg, norm_pow, Real.norm_eq_abs, NNReal.coe_pow, M]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sin_le_one _)
  have hc2 : ContDiff ℝ 2 c := by dsimp [c]; fun_prop
  have hs2 : ContDiff ℝ 2 s := by dsimp [s]; fun_prop
  have hddcc : Continuous ddc := by dsimp [ddc, c]; fun_prop
  have hddsc : Continuous dds := by dsimp [dds, s]; fun_prop
  have hD := ((hasDerivAt_expected_test B hB ℱ hBa hind hcross hjoint U b hUa hUc hbA hbC
    Cb hbB K hKa hKc C hKb hUI c dc ddc hc2 hc hdc hddcc 1 M (M ^ 2) hcb hdcb hddcb hT).ofReal_comp).add
    ((hasDerivAt_expected_test B hB ℱ hBa hind hcross hjoint U b hUa hUc hbA hbC
      Cb hbB K hKa hKc C hKb hUI s ds dds hs2 hs hds hddsc 1 M (M ^ 2) hsb hdsb hddsb
      hT).ofReal_comp.mul_const Complex.I)
  have hUi (t : ℝ≥0) : Measurable (U t) := ((hUa t).mono (ℱ.le t)).measurable
  have hphase (t : ℝ) :
      (∫ ω, phaseCharacter n (U t.toNNReal ω) ∂P) =
        ((∫ ω, c (U t.toNNReal ω) ∂P : ℝ) : ℂ) +
          ((∫ ω, s (U t.toNNReal ω) ∂P : ℝ) : ℂ) * Complex.I := by
    have hcI : Integrable (fun ω => c (U t.toNNReal ω)) P :=
      (integrable_const (μ := P) (1 : ℝ)).mono'
        ((hc2.continuous.measurable.comp (hUi _)).aestronglyMeasurable)
        (ae_of_all P fun _ => hcb _)
    have hsI : Integrable (fun ω => s (U t.toNNReal ω)) P :=
      (integrable_const (μ := P) (1 : ℝ)).mono'
        ((hs2.continuous.measurable.comp (hUi _)).aestronglyMeasurable)
        (ae_of_all P fun _ => hsb _)
    simp_rw [phaseCharacter_eq_trig]
    change (∫ ω, (c (U t.toNNReal ω) : ℂ) + (s (U t.toNNReal ω) : ℂ) * Complex.I ∂P) = _
    rw [integral_add hcI.ofReal (hsI.ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal]
  let A : ℝ → ℝ := fun z => a * x / 2 - a * Real.sin z
  let V : ℝ → ℝ := fun z => 2 * (1 - Real.cos z)
  have hAA : Continuous A := by dsimp [A]; fun_prop
  have hVV : Continuous V := by dsimp [V]; fun_prop
  have hAb : ∀ z, ‖A z‖ ≤ |a * x / 2| + |a| := by
    intro z
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Real.norm_eq_abs]
    exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) _
  have hVb : ∀ z, ‖V z‖ ≤ 4 := by
    intro z
    change ‖2 * (1 - Real.cos z)‖ ≤ 4
    rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    have h := norm_sub_le (1 : ℝ) (Real.cos z)
    have h' := Real.abs_cos_le_one z
    rw [Real.norm_eq_abs (Real.cos z), norm_one] at h
    linarith
  have hI {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
      {Cf Cg : ℝ} (hf' : ∀ z, ‖f z‖ ≤ Cf) (hg' : ∀ z, ‖g z‖ ≤ Cg) (hCf : 0 ≤ Cf) :
      Integrable (fun ω => f (U T ω) * g (U T ω)) P := by
    apply (integrable_const (μ := P) (Cf * Cg)).mono'
    · exact ((hf.mul hg).measurable.comp (hUi T)).aestronglyMeasurable
    · exact ae_of_all P fun _ => by
        rw [norm_mul]
        exact mul_le_mul (hf' _) (hg' _) (norm_nonneg _) hCf
  have hdc' : Continuous dc := by dsimp [dc, s]; fun_prop
  have hds' : Continuous ds := by dsimp [ds, c]; fun_prop
  have hcA := hI hdc' hAA hdcb hAb M.coe_nonneg
  have hsA := hI hds' hAA hdsb hAb M.coe_nonneg
  have hcV := hI hddcc hVV hddcb hVb (M ^ 2).coe_nonneg
  have hsV := hI hddsc hVV hddsb hVb (M ^ 2).coe_nonneg
  have hC {f : ℝ → ℝ} : (∫ ω, f (U T ω) * b T ω ∂P) =
      ∫ ω, f (U T ω) * A (U T ω) ∂P :=
    integral_congr_ae (hbT.mono fun _ h => by simp only [h, A])
  have hV {f : ℝ → ℝ} : (∫ ω, f (U T ω) * ∑ j, K j T ω * K j T ω ∂P) =
      ∫ ω, f (U T ω) * V (U T ω) ∂P :=
    integral_congr_ae (hKT.mono fun _ h => by simp only [h, V])
  have hpc : Integrable (fun ω => dc (U T ω) * A (U T ω) +
      (1 / 2 : ℝ) * (ddc (U T ω) * V (U T ω))) P := hcA.add (hcV.const_mul _)
  have hps : Integrable (fun ω => ds (U T ω) * A (U T ω) +
      (1 / 2 : ℝ) * (dds (U T ω) * V (U T ω))) P := hsA.add (hsV.const_mul _)
  have hg (z : ℝ) : phaseItoGenerator a x n z =
      ((dc z * A z + (1 / 2 : ℝ) * (ddc z * V z) : ℝ) : ℂ) +
        ((ds z * A z + (1 / 2 : ℝ) * (dds z * V z) : ℝ) : ℂ) * Complex.I := by
    rw [phaseItoGenerator, phaseCharacter_eq_trig]
    simp only [dc, ds, ddc, dds, A, V, c, s, p]
    push_cast
    linear_combination
      (n : ℂ) * (↑a * ↑x / 2 - ↑a * Complex.sin ↑z) * Complex.sin ((n : ℂ) * ↑z) *
        Complex.I_sq
  have hi : (∫ ω, phaseItoGenerator a x n (U T ω) ∂P) =
      ((∫ ω, dc (U T ω) * b T ω ∂P) +
        (1 / 2 : ℝ) * ∫ ω, ddc (U T ω) * ∑ j, K j T ω * K j T ω ∂P : ℝ) +
      (((∫ ω, ds (U T ω) * b T ω ∂P) +
        (1 / 2 : ℝ) * ∫ ω, dds (U T ω) * ∑ j, K j T ω * K j T ω ∂P : ℝ) : ℂ) *
        Complex.I := by
    simp_rw [hg, hC, hV]
    rw [integral_add hpc.ofReal (hps.ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal,
      integral_add hcA (hcV.const_mul _), integral_add hsA (hsV.const_mul _),
      integral_const_mul, integral_const_mul]
  simp only [hphase, hi]
  exact hD

end SineBetaBKT.PhaseIto
