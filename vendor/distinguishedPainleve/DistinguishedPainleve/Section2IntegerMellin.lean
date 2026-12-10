import DistinguishedPainleve.Section2IntegerDensity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Gamma

/-! The real Mellin computation in equations (68)–(69) of arXiv:2009.04760v3. -/

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Topology

namespace DistinguishedPainleve

noncomputable section

private def mellinRate (x : ℝ) : ℂ := 1 - Complex.I * (x : ℂ)

private theorem mellinRate_ne_zero (x : ℝ) : mellinRate x ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp [mellinRate, Complex.mul_re] at h'

private theorem mellinRate_norm_sq (x : ℝ) : ‖mellinRate x‖ ^ 2 = 1 + x ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [mellinRate, Complex.mul_re, Complex.mul_im]
  ring

private theorem one_le_norm_mellinRate (x : ℝ) : 1 ≤ ‖mellinRate x‖ := by
  nlinarith [mellinRate_norm_sq x, sq_nonneg x, norm_nonneg (mellinRate x)]

private theorem abs_le_norm_mellinRate (x : ℝ) : |x| ≤ ‖mellinRate x‖ := by
  nlinarith [mellinRate_norm_sq x, sq_abs x, abs_nonneg x, norm_nonneg (mellinRate x)]

private def mellinResolventTerm (q : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  ((x ^ q : ℝ) : ℂ) * (mellinRate x ^ (k + 1))⁻¹

private theorem measurable_mellinResolventTerm (q : ℝ) (k : ℕ) :
    Measurable (mellinResolventTerm q k) := by
  unfold mellinResolventTerm mellinRate
  fun_prop

private theorem norm_mellinResolventTerm (q : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖mellinResolventTerm q k x‖ = x ^ q / ‖mellinRate x‖ ^ (k + 1) := by
  rw [mellinResolventTerm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), norm_inv, norm_pow, div_eq_mul_inv]

private theorem norm_mellinResolventTerm_le (q : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖mellinResolventTerm q k x‖ ≤ x ^ q / ‖mellinRate x‖ := by
  rw [norm_mellinResolventTerm q k hx]
  apply div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (by
    exact lt_of_lt_of_le zero_lt_one (one_le_norm_mellinRate x))
  simpa only [pow_one] using
    (pow_le_pow_right₀ (one_le_norm_mellinRate x) (show 1 ≤ k + 1 by omega))

/-- The integrable half-line majorant in (68), including the first term. -/
theorem integrableOn_mellinResolventTerm {q : ℝ} (hq₀ : -1 < q) (hq₁ : q < 0) (k : ℕ) :
    IntegrableOn (mellinResolventTerm q k) (Ioi 0) := by
  have hlocal : IntegrableOn (mellinResolventTerm q k) (Ioo 0 1) := by
    apply ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hq₀).mono'
      (measurable_mellinResolventTerm q k).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (norm_mellinResolventTerm_le q k hx.1).trans
      (div_le_self (Real.rpow_nonneg hx.1.le _) (one_le_norm_mellinRate x))
  have htail : IntegrableOn (mellinResolventTerm q k) (Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt (a := q - 1) (by linarith) zero_lt_one).mono'
      (measurable_mellinResolventTerm q k).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    refine (norm_mellinResolventTerm_le q k hx0).trans ?_
    rw [Real.rpow_sub hx0, Real.rpow_one]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) hx0
      (by simpa [abs_of_pos hx0] using abs_le_norm_mellinRate x)
  have htail' : IntegrableOn (mellinResolventTerm q k) (Ici 1) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi htail
  have hsplit : Ioo (0 : ℝ) 1 ∪ Ici 1 = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith
    · intro h
      by_cases hx : x < 1
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr (le_of_not_gt hx)
  rw [← hsplit]
  exact hlocal.union htail'

private theorem integral_rpow_cauchy_halfLine {h : ℝ} (h₀ : -(1 / 2 : ℝ) < h) (h₁ : h < 0) :
    ∫ x : ℝ in Ioi 0, x ^ (2 * h) / (1 + x ^ 2) =
      Real.pi / (2 * Real.cos (Real.pi * h)) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let f : ℝ × ℝ → ℝ := fun z => z.2 ^ (2 * h) * Real.exp (-(1 + z.2 ^ 2) * z.1)
  have hf : Measurable f := by unfold f; fun_prop
  have hpos : 0 < h + 1 / 2 := by linarith
  have hpos' : 0 < 1 / 2 - h := by linarith
  have hfx (t : ℝ) (ht : 0 < t) :
      Integrable (fun x => f (t, x)) ν := by
    have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2 * h) (b := t)
      (by linarith) (by norm_num) ht
    have hm : Integrable (fun x : ℝ =>
        Real.exp (-t) * (x ^ (2 * h) * Real.exp (-t * x ^ (2 : ℝ)))) ν := hi.const_mul _
    apply hm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change _ = x ^ (2 * h) * Real.exp (-(1 + x ^ 2) * t)
    rw [Real.rpow_two]
    rw [show -(1 + x ^ 2) * t = -t + (-t * x ^ 2) by ring, Real.exp_add]
    ring
  have hix (t : ℝ) (ht : 0 < t) :
      (∫ x, f (t, x) ∂ν) =
        ((1 / 2 : ℝ) * Real.Gamma (h + 1 / 2)) * (Real.exp (-t) * t ^ (1 / 2 - h - 1)) := by
    rw [show (∫ x, f (t, x) ∂ν) = ∫ x in Ioi (0 : ℝ),
        Real.exp (-t) * (x ^ (2 * h) * Real.exp (-t * x ^ (2 : ℝ))) by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      change x ^ (2 * h) * Real.exp (-(1 + x ^ 2) * t) =
        Real.exp (-t) * (x ^ (2 * h) * Real.exp (-t * x ^ (2 : ℝ)))
      rw [Real.rpow_two, show -(1 + x ^ 2) * t = -t + (-t * x ^ 2) by ring, Real.exp_add]
      ring]
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) ht,
      show (2 * h + 1) / 2 = h + 1 / 2 by ring,
      show -(2 * h + 1) / 2 = 1 / 2 - h - 1 by ring]
    ring
  have hft : Integrable f (ν.prod ν) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t ht => hfx t ht, ?_⟩
    have hγ : Integrable (fun t : ℝ =>
        ((1 / 2 : ℝ) * Real.Gamma (h + 1 / 2)) * (Real.exp (-t) * t ^ (1 / 2 - h - 1))) ν :=
      (Real.GammaIntegral_convergent hpos').const_mul _
    apply hγ.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← hix t ht]
    symm
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    apply Real.norm_of_nonneg
    change 0 ≤ x ^ (2 * h) * Real.exp (-(1 + x ^ 2) * t)
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le
  have hit (x : ℝ) :
      (∫ t, f (t, x) ∂ν) = x ^ (2 * h) / (1 + x ^ 2) := by
    change ∫ t in Ioi (0 : ℝ), x ^ (2 * h) * Real.exp (-(1 + x ^ 2) * t) = _
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos
      (by positivity : 0 < (1 : ℝ) + x ^ 2))]
    simp only [mul_zero, Real.exp_zero, div_eq_mul_inv, inv_neg, neg_mul_neg, one_mul]
  calc
    _ = ∫ x, (∫ t, f (t, x) ∂ν) ∂ν := integral_congr_ae (ae_of_all _ fun x => (hit x).symm)
    _ = ∫ z, f z ∂(ν.prod ν) := (integral_prod_symm f hft).symm
    _ = ∫ t, (∫ x, f (t, x) ∂ν) ∂ν := integral_prod f hft
    _ = ((1 / 2 : ℝ) * Real.Gamma (h + 1 / 2)) * Real.Gamma (1 / 2 - h) := by
      rw [Real.Gamma_eq_integral hpos', ← integral_const_mul]
      exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hix t ht)
    _ = _ := by
      rw [mul_assoc, show 1 / 2 - h = 1 - (h + 1 / 2) by ring,
        Real.Gamma_mul_Gamma_one_sub,
        show Real.pi * (h + 1 / 2) = Real.pi * h + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
      ring


private theorem mellinResolvent_recurrence {q : ℝ} (hq₀ : -1 < q) (hq₁ : q < 0) (k : ℕ) :
    ((k : ℂ) + 1) * (∫ x in Ioi (0 : ℝ), mellinResolventTerm q (k + 1) x) =
      ((k : ℂ) - (q : ℂ)) * (∫ x in Ioi (0 : ℝ), mellinResolventTerm q k x) := by
  let F : ℝ → ℂ := fun x => ((x ^ (q + 1) : ℝ) : ℂ) * (mellinRate x ^ (k + 1))⁻¹
  let G : ℝ → ℂ := fun x => ((q : ℂ) - (k : ℂ)) * mellinResolventTerm q k x +
    ((k : ℂ) + 1) * mellinResolventTerm q (k + 1) x
  have hcont : Continuous mellinRate := by unfold mellinRate; fun_prop
  have hF : ContinuousAt F 0 :=
    (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const 0 (q + 1) (Or.inr (by linarith)))).mul
      ((hcont.continuousAt.pow _).inv₀ (pow_ne_zero _ (mellinRate_ne_zero _)))
  have hzero : F 0 = 0 := by
    simp only [F, Real.zero_rpow (by linarith : q + 1 ≠ 0), Complex.ofReal_zero, zero_mul]
  have hderiv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt F (G x) x := by
    have hx0 : 0 < x := hx
    have hr : HasDerivAt mellinRate (-Complex.I) x := by
      have hd : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
        exact Complex.ofRealCLM.hasDerivAt
      change HasDerivAt (fun y : ℝ => 1 - Complex.I * (y : ℂ)) (-Complex.I) x
      simpa only [mul_one] using (hd.const_mul Complex.I).const_sub (1 : ℂ)
    have hp := ((hr.inv (mellinRate_ne_zero x)).fun_pow (k + 1))
    simp only [Nat.add_sub_cancel, neg_neg] at hp
    have hp' : HasDerivAt (fun y => (mellinRate y ^ (k + 1))⁻¹)
        (((k : ℂ) + 1) * Complex.I * (mellinRate x ^ (k + 2))⁻¹) x := by
      convert hp using 1
      · ext y
        change (mellinRate y ^ (k + 1))⁻¹ = (mellinRate y)⁻¹ ^ (k + 1)
        exact (inv_pow _ _).symm
      · change _ = ((k + 1 : ℕ) : ℂ) * (mellinRate x)⁻¹ ^ k *
          (Complex.I / mellinRate x ^ 2)
        push_cast
        rw [pow_add (mellinRate x) k 2, mul_inv, inv_pow, div_eq_mul_inv]
        ring
    have hxpow := (Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl hx0.ne')).ofReal_comp
    rw [show q + 1 - 1 = q by ring] at hxpow
    convert hxpow.fun_mul hp' using 1
    simp only [G, mellinResolventTerm]
    rw [Real.rpow_add hx0, Real.rpow_one]
    push_cast
    have hrel : Complex.I * (x : ℂ) = 1 - mellinRate x := by simp [mellinRate]
    have hreduce : (x : ℂ) * (mellinRate x ^ (k + 2))⁻¹ * Complex.I =
        (mellinRate x ^ (k + 2))⁻¹ - (mellinRate x ^ (k + 1))⁻¹ := by
      calc
        _ = (Complex.I * (x : ℂ)) * (mellinRate x ^ (k + 2))⁻¹ := by ring
        _ = _ := by
          rw [hrel, sub_mul, one_mul, pow_succ (mellinRate x) (k + 1), mul_inv]
          have hc : mellinRate x * ((mellinRate x ^ (k + 1))⁻¹ * (mellinRate x)⁻¹) =
              (mellinRate x ^ (k + 1))⁻¹ := by
            rw [mul_left_comm, mul_inv_cancel₀ (mellinRate_ne_zero x), mul_one]
          rw [hc]
    linear_combination (-((x ^ q : ℝ) : ℂ) * ((k : ℂ) + 1)) * hreduce
  have hint : IntegrableOn G (Ioi 0) :=
    ((integrableOn_mellinResolventTerm hq₀ hq₁ k).const_mul ((q : ℂ) - (k : ℂ))).add
      ((integrableOn_mellinResolventTerm hq₀ hq₁ (k + 1)).const_mul ((k : ℂ) + 1))
  have hlim : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hp : Tendsto (fun x : ℝ => x ^ (q - (k : ℝ))) atTop (𝓝 0) := by
      rw [show q - (k : ℝ) = -((k : ℝ) - q) by ring]
      exact tendsto_rpow_neg_atTop (by linarith [Nat.cast_nonneg (α := ℝ) k])
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hp
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
    have hx0 : 0 < x := hx
    change ‖mellinResolventTerm (q + 1) k x‖ ≤ x ^ (q - (k : ℝ))
    rw [norm_mellinResolventTerm (q + 1) k hx0,
      show q - (k : ℝ) = q + 1 - (k + 1 : ℝ) by ring, Real.rpow_sub hx0,
      ← Nat.cast_succ, Real.rpow_natCast]
    apply div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) (pow_pos hx0 _)
    exact pow_le_pow_left₀ hx0.le (by simpa [abs_of_pos hx0] using abs_le_norm_mellinRate x) _
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hF.continuousWithinAt hderiv hint hlim
  rw [hzero, sub_zero] at hI
  change (∫ x in Ioi (0 : ℝ),
    ((q : ℂ) - (k : ℂ)) * mellinResolventTerm q k x +
      ((k : ℂ) + 1) * mellinResolventTerm q (k + 1) x) = 0 at hI
  rw [integral_add ((integrableOn_mellinResolventTerm hq₀ hq₁ k).const_mul _)
      ((integrableOn_mellinResolventTerm hq₀ hq₁ (k + 1)).const_mul _),
    integral_const_mul, integral_const_mul] at hI
  linear_combination hI



private theorem mellinResolventTerm_zero_re (q x : ℝ) :
    (mellinResolventTerm q 0 x).re = x ^ q / (1 + x ^ 2) := by
  have hr : (mellinRate x).re = 1 := by simp [mellinRate, Complex.mul_re]
  have hq := (Complex.sq_norm (mellinRate x)).symm.trans (mellinRate_norm_sq x)
  simp [mellinResolventTerm, Complex.mul_re, Complex.inv_re, hr, hq, div_eq_mul_inv]

private theorem integral_mellinResolventTerm_re {q : ℝ} (hq₀ : -1 < q) (hq₁ : q < 0) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), (mellinResolventTerm q k x).re =
      (∫ x in Ioi (0 : ℝ), mellinResolventTerm q k x).re :=
  integral_re (integrableOn_mellinResolventTerm hq₀ hq₁ k)

private def risingReal (a : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (a + (j : ℝ))

private theorem ofReal_risingReal (a : ℝ) (k : ℕ) :
    (risingReal a k : ℂ) = rising (a : ℂ) k := by
  simp only [risingReal, rising, Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_natCast]

/-- The real part of the table integral [35, 3.194.3] used in (69).
The rank-one Euler reflection integral and integration by parts give the
rising factorial with its exact normalization. -/
theorem cos_mul_factorial_mul_integral_mellinResolventTerm {h : ℝ}
    (h₀ : -(1 / 2 : ℝ) < h) (h₁ : h < 0) (k : ℕ) :
    Real.cos (Real.pi * h) * (k.factorial : ℝ) *
      (∫ x in Ioi (0 : ℝ), (mellinResolventTerm (2 * h) k x).re) =
        (Real.pi / 2) * risingReal (-2 * h) k := by
  have hq₀ : -1 < 2 * h := by linarith
  have hq₁ : 2 * h < 0 := by linarith
  have hc : 0 < Real.cos (Real.pi * h) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith [mul_lt_mul_of_pos_left h₀ Real.pi_pos]
    · nlinarith [mul_neg_of_pos_of_neg Real.pi_pos h₁, Real.pi_pos]
  rw [integral_mellinResolventTerm_re hq₀ hq₁]
  induction k with
  | zero =>
    rw [← integral_mellinResolventTerm_re hq₀ hq₁, show
      (∫ x in Ioi (0 : ℝ), (mellinResolventTerm (2 * h) 0 x).re) =
        ∫ x in Ioi (0 : ℝ), x ^ (2 * h) / (1 + x ^ 2) by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      exact mellinResolventTerm_zero_re (2 * h) x, integral_rpow_cauchy_halfLine h₀ h₁]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, risingReal, Finset.range_zero,
      Finset.prod_empty]
    field_simp [hc.ne']
  | succ k ih =>
    have hrec := congrArg Complex.re (mellinResolvent_recurrence hq₀ hq₁ k)
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, add_zero, zero_mul] at hrec
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    change Real.cos (Real.pi * h) * (((k : ℝ) + 1) * (k.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), mellinResolventTerm (2 * h) (k + 1) x).re =
      (Real.pi / 2) * risingReal (-2 * h) (k + 1)
    rw [risingReal, Finset.prod_range_succ, ← risingReal]
    calc
      _ = Real.cos (Real.pi * h) * (k.factorial : ℝ) * (((k : ℝ) + 1) *
          (∫ x in Ioi (0 : ℝ), mellinResolventTerm (2 * h) (k + 1) x).re) := by ring
      _ = Real.cos (Real.pi * h) * (k.factorial : ℝ) * (((k : ℝ) - 2 * h) *
          (∫ x in Ioi (0 : ℝ), mellinResolventTerm (2 * h) k x).re) := by rw [hrec]
      _ = (Real.cos (Real.pi * h) * (k.factorial : ℝ) *
          (∫ x in Ioi (0 : ℝ), mellinResolventTerm (2 * h) k x).re) *
            (-2 * h + (k : ℝ)) := by ring
      _ = _ := by rw [ih]; ring

private def densityMellinTerm (s : ℕ) (q : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  x ^ q * (densitySeriesTerm s x k).re

private def mellinCoefficientBound (s k : ℕ) : ℝ :=
  2 * (‖densityCoefficient s k‖ * (k.factorial : ℝ) * (2 : ℝ) ^ k)

private def mellinMajorant (q x : ℝ) : ℝ :=
  x ^ q / (1 + x ^ 2)

private theorem integrableOn_mellinMajorant {q : ℝ} (hq₀ : -1 < q) (hq₁ : q < 0) :
    IntegrableOn (mellinMajorant q) (Ioi 0) := by
  have hint : IntegrableOn (fun x => (mellinResolventTerm q 0 x).re) (Ioi 0) :=
    Complex.reCLM.integrable_comp (integrableOn_mellinResolventTerm hq₀ hq₁ 0)
  exact hint.congr_fun (fun x _ => mellinResolventTerm_zero_re q x) measurableSet_Ioi

private theorem norm_densityMellinTerm_le (s : ℕ) (q : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖densityMellinTerm s q k x‖ ≤ mellinCoefficientBound s k * mellinMajorant q x := by
  rw [densityMellinTerm, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  refine (mul_le_mul_of_nonneg_left (abs_re_densitySeriesTerm_le s x k)
    (Real.rpow_nonneg hx.le _)).trans_eq ?_
  unfold mellinCoefficientBound mellinMajorant
  ring

private theorem integrableOn_densityMellinTerm {q : ℝ} (hq₀ : -1 < q) (hq₁ : q < 0)
    (s k : ℕ) : IntegrableOn (densityMellinTerm s q k) (Ioi 0) := by
  have hf : Measurable (densityMellinTerm s q k) := by
    unfold densityMellinTerm densitySeriesTerm
    fun_prop
  have h : Integrable (fun x => mellinCoefficientBound s k * mellinMajorant q x)
      (volume.restrict (Ioi 0)) := (integrableOn_mellinMajorant hq₀ hq₁).const_mul _
  exact h.mono' hf.aestronglyMeasurable <|
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => norm_densityMellinTerm_le s q k hx

/-- The sum of the absolute Mellin integrals is finite in the real strip (68). -/
theorem summable_integral_norm_densityMellinTerm {s : ℕ} (hs : 0 < s) {q : ℝ}
    (hq₀ : -1 < q) (hq₁ : q < 0) :
    Summable (fun k => ∫ x in Ioi (0 : ℝ), ‖densityMellinTerm s q k x‖) := by
  have hsum : Summable (mellinCoefficientBound s) := (summable_densityCoefficient_factorial_two hs).mul_left _
  have hm := integrableOn_mellinMajorant hq₀ hq₁
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    (hsum.mul_right (∫ x in Ioi (0 : ℝ), mellinMajorant q x))
  intro k
  rw [← integral_const_mul]
  exact integral_mono_ae (integrableOn_densityMellinTerm hq₀ hq₁ s k).norm (hm.const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => norm_densityMellinTerm_le s q k hx)



private def mellinDensityPrefactor (s : ℕ) : ℝ :=
  (-1 : ℝ) ^ (s * (s - 1) / 2) / (2 * Real.pi * JointMoments.barnesConstant (s : ℝ))

private theorem weighted_densitySeries_eq_tsum {s : ℕ} (hs : 0 < s) (q x : ℝ) :
    x ^ q * densitySeries s x = mellinDensityPrefactor s * ∑' k, densityMellinTerm s q k x := by
  have hf := (summable_norm_densitySeriesTerm hs x).of_norm
  have hre := Complex.reCLM.map_tsum hf
  change (∑' k, densitySeriesTerm s x k).re = ∑' k, (densitySeriesTerm s x k).re at hre
  rw [densitySeries, hre]
  simp only [densityMellinTerm, tsum_mul_left, mellinDensityPrefactor]
  ring

private theorem integral_densityMellinTerm_scaled {s k : ℕ} {h : ℝ}
    (h₀ : -(1 / 2 : ℝ) < h) (h₁ : h < 0) :
    Real.cos (Real.pi * h) * (∫ x in Ioi (0 : ℝ), densityMellinTerm s (2 * h) k x) =
      Real.pi * ((densityCoefficient s k).re * risingReal (-2 * h) k * (2 : ℝ) ^ k) := by
  have hterm (x : ℝ) :
      densityMellinTerm s (2 * h) k x =
        ((densityCoefficient s k).re * (k.factorial : ℝ) * (2 : ℝ) ^ (k + 1)) *
          (mellinResolventTerm (2 * h) k x).re := by
    have hk :
        densitySeriesTerm s x k =
          ((densityCoefficient s k).re * (k.factorial : ℝ) * (2 : ℝ) ^ (k + 1) : ℝ) *
            (mellinRate x ^ (k + 1))⁻¹ := by
      simp only [densitySeriesTerm, mellinRate, div_eq_mul_inv, mul_pow, inv_pow, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_ofNat, ofReal_re_densityCoefficient, Complex.ofReal_natCast,
        mul_assoc]
    rw [densityMellinTerm, hk, mellinResolventTerm]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  simp_rw [hterm]
  rw [integral_const_mul, pow_succ (2 : ℝ) k]
  calc
    _ = (2 * (densityCoefficient s k).re * (2 : ℝ) ^ k) *
        (Real.cos (Real.pi * h) * (k.factorial : ℝ) *
          ∫ x in Ioi (0 : ℝ), (mellinResolventTerm (2 * h) k x).re) := by ring
    _ = _ := by rw [cos_mul_factorial_mul_integral_mellinResolventTerm h₀ h₁]; ring

private theorem weighted_density_halfLine_scaled {s : ℕ} (hs : 0 < s) {h : ℝ}
    (h₀ : -(1 / 2 : ℝ) < h) (h₁ : h < 0) :
    Real.cos (Real.pi * h) * (∫ x : ℝ in Ioi 0, x ^ (2 * h) * densitySeries s x) =
      mellinDensityPrefactor s * Real.pi *
        ∑' k, (densityCoefficient s k).re * risingReal (-2 * h) k * (2 : ℝ) ^ k := by
  have hq₀ : -1 < 2 * h := by linarith
  have hq₁ : 2 * h < 0 := by linarith
  have hF := integral_tsum_of_summable_integral_norm
    (integrableOn_densityMellinTerm hq₀ hq₁ s) (summable_integral_norm_densityMellinTerm hs hq₀ hq₁)
  simp_rw [weighted_densitySeries_eq_tsum hs (2 * h)]
  rw [integral_const_mul, ← hF]
  rw [mul_left_comm, ← tsum_mul_left]
  simp_rw [integral_densityMellinTerm_scaled h₀ h₁]
  rw [tsum_mul_left, mul_assoc]

private theorem densitySeries_even {s : ℕ} (hs : 0 < s) : Function.Even (densitySeries s) := by
  intro x
  have hterm (k : ℕ) : conj (densitySeriesTerm s x k) = densitySeriesTerm s (-x) k := by
    unfold densitySeriesTerm
    rw [← ofReal_re_densityCoefficient s k]
    simp only [map_mul, map_natCast, map_div₀, map_sub, map_pow, map_ofNat, map_one,
      Complex.conj_ofReal, Complex.conj_I, neg_mul, Complex.ofReal_neg, mul_neg]
  have h := Complex.conjCLE.toContinuousLinearMap.map_tsum
    (summable_norm_densitySeriesTerm hs x).of_norm
  change conj (∑' k, densitySeriesTerm s x k) = ∑' k, conj (densitySeriesTerm s x k) at h
  simp_rw [hterm] at h
  rw [densitySeries, densitySeries, ← h, Complex.conj_re]

private theorem integrableOn_weighted_densitySeries {s : ℕ} (hs : 0 < s) {q : ℝ}
    (hq₀ : -1 < q) (hq₁ : q < 0) (hmeas : Measurable (densitySeries s)) :
    IntegrableOn (fun x : ℝ => x ^ q * densitySeries s x) (Ioi 0) := by
  let C : ℝ := ∑' k, mellinCoefficientBound s k
  have hg : Summable (mellinCoefficientBound s) :=
    (summable_densityCoefficient_factorial_two hs).mul_left _
  have hb : Integrable (fun x => (|mellinDensityPrefactor s| * C) * mellinMajorant q x)
      (volume.restrict (Ioi 0)) := (integrableOn_mellinMajorant hq₀ hq₁).const_mul _
  apply hb.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hs' := hg.mul_right (mellinMajorant q x)
  have hf : Summable (fun k => ‖densityMellinTerm s q k x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_densityMellinTerm_le s q k hx) hs'
  have hsum : ‖∑' k, densityMellinTerm s q k x‖ ≤ C * mellinMajorant q x :=
    (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum
      (fun k => norm_densityMellinTerm_le s q k hx) hs').trans_eq tsum_mul_right)
  change ‖x ^ q * densitySeries s x‖ ≤ _
  rw [weighted_densitySeries_eq_tsum hs q x, norm_mul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

private theorem weighted_density_integral_eq_two_halfLine {s : ℕ} (hs : 0 < s)
    {q : ℝ} (hq₀ : -1 < q) (hq₁ : q < 0) (hmeas : Measurable (densitySeries s)) :
    (∫ x : ℝ, |x| ^ q * densitySeries s x) =
      2 * ∫ x : ℝ in Ioi 0, x ^ q * densitySeries s x := by
  let f : ℝ → ℝ := fun x => |x| ^ q * densitySeries s x
  have he : (fun x : ℝ => f (-x)) = f := by
    ext x
    simp [f, densitySeries_even hs x]
  have hI : IntegrableOn f (Ioi 0) :=
    (integrableOn_weighted_densitySeries hs hq₀ hq₁ hmeas).congr_fun
      (fun x hx => by simp [f, abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hIR : IntegrableOn f (Ici (-(0 : ℝ))) := by
    rw [neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hI
  have hL : IntegrableOn f (Iic 0) := by
    have h := IntegrableOn.comp_neg_Iic (c := (0 : ℝ)) hIR
    rwa [he] at h
  have hsplit :
      (∫ x, f x) = (∫ x in Iic (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f x := by
    simpa only [Iic_union_Ioi, Measure.restrict_univ] using
      (setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hL hI)
  have hR := integral_comp_neg_Iic (0 : ℝ) f
  rw [he, neg_zero] at hR
  change (∫ x, f x) = _
  rw [hsplit, hR, ← two_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp [f, abs_of_pos (mem_Ioi.mp hx)]



private theorem integral_absComplexPower_eq_weighted_density {s : ℕ} {p : ℝ → ℝ}
    (hp : HasDensity (xLaw (s : ℝ) (naturalParameter_admissible s)).toMeasure p) (h : ℝ) :
    (∫ x, absComplexPower x (2 * (h : ℂ))
      ∂(xLaw (s : ℝ) (naturalParameter_admissible s)).toMeasure) =
      ((∫ x : ℝ, |x| ^ (2 * h) * p x : ℝ) : ℂ) := by
  rw [hp.2.2.2,
    integral_withDensity_eq_integral_toReal_smul hp.1.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (ENNReal.ofReal (p x)).toReal • absComplexPower x (2 * (h : ℂ)) =
    ((|x| ^ (2 * h) * p x : ℝ) : ℂ)
  rw [ENNReal.toReal_ofReal (hp.2.2.1 x), Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_cpow (abs_nonneg x), absComplexPower]
  push_cast
  exact mul_comm _ _

/-- Equation (69) on the initial real strip. Multiplication by the
Barnes and scaling factors gives precisely the input to complex continuation. -/
theorem momentCosine_mul_complexJointMoment_of_proposition2_6
    (hB : Proposition2_6) {s : ℕ} (hs : 0 < s) (h : ℝ)
    (h₀ : -(1 / 2 : ℝ) < h) (h₁ : h < 0) :
    momentCosine (h : ℂ) * complexJointMoment (s : ℝ) (naturalParameter_admissible s) (h : ℂ) =
      (2 : ℂ) ^ (-2 * (h : ℂ)) * momentNumerator s (h : ℂ) := by
  have hp := integer_density_of_proposition2_6 hB hs
  have hb := (JointMoments.barnesConstant_pos (s : ℝ)).ne'
  have hreal :
      JointMoments.barnesConstant (s : ℝ) * Real.cos (Real.pi * h) *
          (∫ x : ℝ, |x| ^ (2 * h) * densitySeries s x) =
      (-1 : ℝ) ^ (s * (s - 1) / 2) *
        ∑' k, (densityCoefficient s k).re * risingReal (-2 * h) k * (2 : ℝ) ^ k := by
    rw [weighted_density_integral_eq_two_halfLine hs (by linarith) (by linarith) hp.1]
    rw [show JointMoments.barnesConstant (s : ℝ) * Real.cos (Real.pi * h) *
          (2 * ∫ x : ℝ in Ioi 0, x ^ (2 * h) * densitySeries s x) =
        (2 * JointMoments.barnesConstant (s : ℝ)) * (Real.cos (Real.pi * h) *
          ∫ x : ℝ in Ioi 0, x ^ (2 * h) * densitySeries s x) by ring,
      weighted_density_halfLine_scaled hs h₀ h₁]
    unfold mellinDensityPrefactor
    field_simp [hb, Real.pi_ne_zero]
  have hcast := congrArg Complex.ofReal hreal
  simp only [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_tsum, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one, ofReal_re_densityCoefficient,
    ofReal_risingReal] at hcast
  change (JointMoments.barnesConstant (s : ℝ) : ℂ) * momentCosine (h : ℂ) *
      ((∫ x : ℝ, |x| ^ (2 * h) * densitySeries s x : ℝ) : ℂ) = _ at hcast
  have hn : (-1 : ℂ) ^ (s * (s - 1) / 2) *
        ∑' k, densityCoefficient s k * rising (-2 * (h : ℂ)) k * (2 : ℂ) ^ k =
      momentNumerator s (h : ℂ) := rfl
  rw [hn] at hcast
  rw [complexJointMoment, integral_absComplexPower_eq_weighted_density hp h, ← hcast]
  ring


end

end DistinguishedPainleve
