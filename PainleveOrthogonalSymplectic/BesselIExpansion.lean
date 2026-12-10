module

public import PainleveOrthogonalSymplectic.BesselIPoisson
public import PainleveOrthogonalSymplectic.BesselInfinityAssembly
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! Exact endpoint Taylor data for the Poisson integral of the modified Bessel function. -/

open Set Filter MeasureTheory
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The smooth factor at the dominant endpoint after setting `t = 1 - s`. -/
def besselIEndpointKernel (a t : ℝ) : ℝ := (1 - t / 2) ^ (a - 1 / 2)

/-- The derivative coefficient of the endpoint kernel. -/
def besselIEndpointDerivativeCoefficient (a : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (((j : ℝ) + 1 / 2 - a) / 2)

/-- The ordinary Taylor coefficient of the endpoint kernel at zero. -/
def besselIEndpointCoefficient (a : ℝ) (n : ℕ) : ℝ :=
  besselIEndpointDerivativeCoefficient a n / (n.factorial : ℝ)

theorem besselIEndpointDerivativeCoefficient_succ (a : ℝ) (n : ℕ) :
    besselIEndpointDerivativeCoefficient a (n + 1) =
      besselIEndpointDerivativeCoefficient a n * (((n : ℝ) + 1 / 2 - a) / 2) := by
  exact Finset.prod_range_succ _ _

theorem contDiffAt_besselIEndpointKernel (a : ℝ) {t : ℝ} (ht : t < 2) (n : ℕ∞) :
    ContDiffAt ℝ n (besselIEndpointKernel a) t := by
  apply (contDiffAt_const.sub (contDiffAt_id.div_const 2)).rpow_const_of_ne
  dsimp
  linarith

theorem iteratedDeriv_besselIEndpointKernel (a : ℝ) (n : ℕ) {t : ℝ} (ht : t < 2) :
    iteratedDeriv n (besselIEndpointKernel a) t =
      besselIEndpointDerivativeCoefficient a n *
        (1 - t / 2) ^ (a - 1 / 2 - (n : ℝ)) := by
  induction n generalizing t with
  | zero => simp [besselIEndpointDerivativeCoefficient, besselIEndpointKernel]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (besselIEndpointKernel a) =ᶠ[𝓝 t]
        (fun x => besselIEndpointDerivativeCoefficient a n *
          (1 - x / 2) ^ (a - 1 / 2 - (n : ℝ))) := by
      filter_upwards [eventually_lt_nhds ht] with x hx
      exact ih hx
    rw [heq.deriv_eq]
    have hp : 1 - t / 2 ≠ 0 := by linarith
    have hd := ((Real.hasDerivAt_rpow_const (p := a - 1 / 2 - (n : ℝ))
      (Or.inl hp)).comp t ((hasDerivAt_const t 1).sub ((hasDerivAt_id t).div_const 2))).const_mul
        (besselIEndpointDerivativeCoefficient a n)
    change HasDerivAt (fun x => besselIEndpointDerivativeCoefficient a n *
      (1 - x / 2) ^ (a - 1 / 2 - (n : ℝ))) _ t at hd
    rw [hd.deriv, besselIEndpointDerivativeCoefficient_succ]
    push_cast
    have hpow : a - 1 / 2 - (n : ℝ) - 1 = a - 1 / 2 - ((n : ℝ) + 1) := by ring
    rw [hpow]
    ring

theorem iteratedDeriv_besselIEndpointKernel_zero (a : ℝ) (n : ℕ) :
    iteratedDeriv n (besselIEndpointKernel a) 0 =
      besselIEndpointDerivativeCoefficient a n := by
  rw [iteratedDeriv_besselIEndpointKernel a n (by norm_num)]
  simp

theorem contDiffOn_besselIEndpointKernel (a : ℝ) (n : ℕ∞) :
    ContDiffOn ℝ n (besselIEndpointKernel a) (Icc 0 1) := by
  intro t ht
  exact (contDiffAt_besselIEndpointKernel a (by linarith [ht.2]) n).contDiffWithinAt

theorem taylor_besselIEndpointKernel (a t : ℝ) (n : ℕ) :
    taylorWithinEval (besselIEndpointKernel a) n (Icc 0 1) 0 t =
      ∑ k ∈ Finset.range (n + 1), besselIEndpointCoefficient a k * t ^ k := by
  rw [taylor_within_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    (contDiffAt_besselIEndpointKernel a (by norm_num) k) (by norm_num),
    iteratedDeriv_besselIEndpointKernel_zero]
  simp only [sub_zero, smul_eq_mul, besselIEndpointCoefficient, div_eq_mul_inv]
  ring

/-- A uniform endpoint Taylor bound, valid for every real order and every finite truncation. -/
theorem exists_besselIEndpoint_remainder_bound (a : ℝ) (n : ℕ) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      |besselIEndpointKernel a t -
          ∑ k ∈ Finset.range (n + 1), besselIEndpointCoefficient a k * t ^ k| ≤
        C * t ^ (n + 1) := by
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (by norm_num : (0 : ℝ) ≤ 1)
    (contDiffOn_besselIEndpointKernel a (n + 1))
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro t ht
  have h := hC t ht
  rw [taylor_besselIEndpointKernel] at h
  simp only [Real.norm_eq_abs, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.1 _))

theorem besselIEndpointCoefficient_succ (a : ℝ) (n : ℕ) :
    besselIEndpointCoefficient a (n + 1) =
      besselIEndpointCoefficient a n *
        (((n : ℝ) + 1 / 2 - a) / (2 * ((n : ℝ) + 1))) := by
  rw [besselIEndpointCoefficient, besselIEndpointCoefficient,
    besselIEndpointDerivativeCoefficient_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- Integrating the endpoint monomial against its Laplace weight produces exactly the
classical normalized `I` coefficient, including its alternating sign. -/
theorem besselIEndpointCoefficient_hankel (a : ℝ) (n : ℕ) :
    (besselIEndpointCoefficient a n : ℂ) *
        (∏ j ∈ Finset.range n, ((a : ℂ) + 1 / 2 + (j : ℂ))) =
      (-1 : ℂ) ^ n * besselHankelCoefficient a n := by
  induction n with
  | zero => simp [besselIEndpointCoefficient, besselIEndpointDerivativeCoefficient,
      besselHankelCoefficient]
  | succ n ih =>
    have hH : besselHankelCoefficient a (n + 1) = besselHankelCoefficient a n *
        ((4 * (a : ℂ) ^ 2 - (2 * (n : ℂ) + 1) ^ 2) / (8 * ((n : ℂ) + 1))) :=
      Finset.prod_range_succ _ _
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
    have hf : (((n : ℂ) + 1 / 2 - (a : ℂ)) / (2 * ((n : ℂ) + 1))) *
        ((a : ℂ) + 1 / 2 + (n : ℂ)) =
        -(4 * (a : ℂ) ^ 2 - (2 * (n : ℂ) + 1) ^ 2) / (8 * ((n : ℂ) + 1)) := by
      field_simp
      ring
    rw [besselIEndpointCoefficient_succ, Finset.prod_range_succ, hH, pow_succ]
    push_cast
    calc
      _ = ((besselIEndpointCoefficient a n : ℂ) *
          (∏ j ∈ Finset.range n, ((a : ℂ) + 1 / 2 + (j : ℂ)))) *
          ((((n : ℂ) + 1 / 2 - (a : ℂ)) / (2 * ((n : ℂ) + 1))) *
            ((a : ℂ) + 1 / 2 + (n : ℂ))) := by ring
      _ = _ := by rw [ih, hf]; ring

theorem besselIEndpoint_gamma_product {a : ℝ} (ha : -(1 / 2 : ℝ) < a) (n : ℕ) :
    (∏ j ∈ Finset.range n, ((a : ℂ) + 1 / 2 + (j : ℂ))) *
        Complex.Gamma ((a : ℂ) + 1 / 2) =
      Complex.Gamma ((a : ℂ) + 1 / 2 + (n : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : (a : ℂ) + 1 / 2 + (n : ℂ) ≠ 0 := by
      apply ne_of_apply_ne Complex.re
      have hp : 0 < a + 1 / 2 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      simpa using hp.ne'
    rw [Finset.prod_range_succ]
    push_cast
    rw [show (a : ℂ) + 1 / 2 + ((n : ℂ) + 1) =
      ((a : ℂ) + 1 / 2 + (n : ℂ)) + 1 by ring, Complex.Gamma_add_one _ hne]
    rw [← ih]
    ring

theorem besselIEndpointCoefficient_gamma {a : ℝ} (ha : -(1 / 2 : ℝ) < a) (n : ℕ) :
    (besselIEndpointCoefficient a n : ℂ) *
        Complex.Gamma ((a : ℂ) + 1 / 2 + (n : ℂ)) =
      (-1 : ℂ) ^ n * besselHankelCoefficient a n *
        Complex.Gamma ((a : ℂ) + 1 / 2) := by
  rw [← besselIEndpoint_gamma_product ha n, ← mul_assoc,
    besselIEndpointCoefficient_hankel]

/-- The exact change of weight at the positive endpoint, with no asymptotic premise. -/
theorem besselIPoissonWeight_one_sub (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    besselIPoissonWeight a (1 - t) =
      (2 : ℝ) ^ (a - 1 / 2) * t ^ (a - 1 / 2) * besselIEndpointKernel a t := by
  unfold besselIPoissonWeight besselIEndpointKernel
  rw [show 1 - (1 - t) ^ 2 = (2 * t) * (1 - t / 2) by ring,
    Real.mul_rpow (mul_nonneg (by norm_num) ht.1) (by linarith [ht.2]),
    Real.mul_rpow (by norm_num) ht.1]

/-- The exact endpoint form of the Poisson integral, before any truncation or estimate. -/
theorem besselI_poisson_endpoint {a : ℝ} (ha : -(1 / 2 : ℝ) < a) (z : ℂ) :
    besselI (a : ℂ) z =
      ((z / 2) ^ (a : ℂ) / ((Real.sqrt Real.pi : ℂ) *
        Complex.Gamma ((a : ℂ) + 1 / 2))) *
      (Complex.exp z * ((2 : ℝ) ^ (a - 1 / 2) : ℝ)) *
      (∫ t in (0 : ℝ)..2, Complex.exp (-z * t) *
        ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ)) := by
  rw [besselI_poisson_integral ha]
  have hs := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := 2)
    (fun s : ℝ => Complex.exp (z * s) * (besselIPoissonWeight a s : ℂ)) 1
  norm_num only [sub_self, show (1 : ℝ) - 2 = -1 by norm_num] at hs
  rw [← hs]
  have heq : (∫ t in (0 : ℝ)..2,
      Complex.exp (z * ((1 - t : ℝ) : ℂ)) * (besselIPoissonWeight a (1 - t) : ℂ)) =
      (Complex.exp z * ((2 : ℝ) ^ (a - 1 / 2) : ℝ)) *
      (∫ t in (0 : ℝ)..2, Complex.exp (-z * t) *
        ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [uIcc_of_le (by norm_num)] at ht
    rw [besselIPoissonWeight_one_sub a ht]
    push_cast
    rw [show z * (1 - (t : ℂ)) = z + (-z * (t : ℂ)) by ring,
      Complex.exp_add]
    ring
  rw [heq]
  ring

/-- A uniform integrated remainder for the dominant half of the Poisson integral.
The dependence on `z` is explicit and uses only its positive real part. -/
theorem exists_besselIEndpoint_laplace_remainder_bound {a : ℝ}
    (ha : -(1 / 2 : ℝ) < a) (n : ℕ) :
    ∃ C > 0, ∀ z : ℂ, 0 < z.re →
      ‖∫ t in (0 : ℝ)..1, Complex.exp (-z * t) *
        ((t ^ (a - 1 / 2) * (besselIEndpointKernel a t -
          ∑ k ∈ Finset.range (n + 1), besselIEndpointCoefficient a k * t ^ k) : ℝ) : ℂ)‖ ≤
      C * (1 / z.re) ^ (a + (n : ℝ) + 3 / 2) *
        Real.Gamma (a + (n : ℝ) + 3 / 2) := by
  obtain ⟨C, hCpos, hC⟩ := exists_besselIEndpoint_remainder_bound a n
  refine ⟨C, hCpos, ?_⟩
  intro z hz
  let p : ℝ := a + (n : ℝ) + 1 / 2
  have hp : -1 < p := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi : IntegrableOn (fun t : ℝ => C * (t ^ p * Real.exp (-(z.re * t))))
      (Ioi 0) := by
    simpa only [IntegrableOn, Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow hp (by norm_num : (0 : ℝ) < 1) hz).const_mul C
  have hib : IntervalIntegrable
      (fun t : ℝ => C * (t ^ p * Real.exp (-(z.re * t)))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hi.mono_set Ioc_subset_Ioi_self)
  have hb := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (g := fun t : ℝ => C * (t ^ p * Real.exp (-(z.re * t)))) (f := fun t : ℝ =>
      Complex.exp (-z * t) * ((t ^ (a - 1 / 2) * (besselIEndpointKernel a t -
        ∑ k ∈ Finset.range (n + 1), besselIEndpointCoefficient a k * t ^ k) : ℝ) : ℂ))
    (Filter.Eventually.of_forall fun t ht => ?_) hib
  · have hmono : (∫ t in (0 : ℝ)..1, C * (t ^ p * Real.exp (-(z.re * t)))) ≤
        ∫ t in Ioi (0 : ℝ), C * (t ^ p * Real.exp (-(z.re * t))) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      apply MeasureTheory.setIntegral_mono_set hi
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        exact mul_nonneg hCpos.le (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
      · exact Filter.Eventually.of_forall fun t ht => ht.1
    refine (hb.trans hmono).trans_eq ?_
    rw [MeasureTheory.integral_const_mul]
    have hshape : p = (a + (n : ℝ) + 3 / 2) - 1 := by dsimp [p]; ring
    rw [hshape, Real.integral_rpow_mul_exp_neg_mul_Ioi (by dsimp [p] at hp; linarith) hz]
    ring
  · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    have hre : (-z * (t : ℂ)).re = -(z.re * t) := by simp
    rw [hre]
    have hmul := mul_le_mul_of_nonneg_left (hC t ⟨ht.1.le, ht.2⟩)
      (mul_nonneg (Real.exp_nonneg (-(z.re * t)))
        (Real.rpow_nonneg ht.1.le (a - 1 / 2)))
    have hpow : t ^ (a - 1 / 2) * t ^ (n + 1) = t ^ p := by
      rw [← Real.rpow_add_natCast ht.1.ne']
      congr 1
      dsimp [p]
      push_cast
      ring
    calc
      _ ≤ (Real.exp (-(z.re * t)) * t ^ (a - 1 / 2)) * (C * t ^ (n + 1)) := by
        simpa only [mul_assoc] using hmul
      _ = C * (t ^ p * Real.exp (-(z.re * t))) := by rw [← hpow]; ring

/-- The complex Laplace integral for a positive real Gamma shape. -/
def besselIGammaLaplace (p : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), ((t ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-z * t)

private theorem continuousOn_gamma_laplace_integrand (p : ℝ) (z : ℂ) :
    ContinuousOn (fun t : ℝ => ((t ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-z * t)) (Ioi 0) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  apply ContinuousAt.mul
  · exact Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const t (p - 1) (Or.inl ht.ne'))
  · fun_prop

theorem integrableOn_besselIGammaLaplace {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => ((t ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-z * t)) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-(z.re * t))) (Ioi 0) := by
    simpa only [IntegrableOn, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < p - 1)
        (by norm_num : (0 : ℝ) < 1) hz
  apply hi.mono' ((continuousOn_gamma_laplace_integrand p z).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ht.le _), Complex.norm_exp]
  simp

theorem differentiableAt_besselIGammaLaplace {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (besselIGammaLaplace p) z := by
  let F : ℂ → ℝ → ℂ := fun w t => ((t ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-w * t)
  let F' : ℂ → ℝ → ℂ := fun w t => ((t ^ (p - 1) : ℝ) : ℂ) *
    (Complex.exp (-w * t) * (-(t : ℂ)))
  let bound : ℝ → ℝ := fun t => t ^ p * Real.exp (-((z.re / 2) * t))
  have hb : IntegrableOn bound (Ioi 0) := by
    simpa only [bound, IntegrableOn, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < p)
        (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < z.re / 2)
  have hF'm : AEStronglyMeasurable (F' z) (volume.restrict (Ioi 0)) := by
    have heq : F' z = (fun t : ℝ =>
        (((t ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-z * t)) * (-(t : ℂ))) := by
      funext t
      dsimp [F']
      ring
    rw [heq]
    exact ((continuousOn_gamma_laplace_integrand p z).mul
      (show ContinuousOn (fun t : ℝ => -(t : ℂ)) (Ioi 0) by fun_prop)).aestronglyMeasurable
      measurableSet_Ioi
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := F') (bound := bound)
    (s := {w : ℂ | z.re / 2 < w.re})
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show z.re / 2 < z.re by linarith))
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ w ∈ {w : ℂ | z.re / 2 < w.re}, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards with t w hw
    dsimp [F, F']
    convert (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp).const_mul
      ((t ^ (p - 1) : ℝ) : ℂ) using 1 <;> simp
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ w ∈ {w : ℂ | z.re / 2 < w.re}, ‖F' w t‖ ≤ bound t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    intro w hw
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_neg, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ht.le _), abs_of_pos ht]
    have hpow : t ^ (p - 1) * t = t ^ p := by
      rw [← Real.rpow_add_one ht.ne']
      congr 1
      ring
    calc
      _ = t ^ p * Real.exp (-(w.re * t)) := by
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
        rw [← hpow]
        ring
      _ ≤ _ := by
        have ht0 : 0 < t := ht
        gcongr
  exact (hd (Filter.Eventually.of_forall fun w =>
    (continuousOn_gamma_laplace_integrand p w).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_besselIGammaLaplace hp hz) hF'm hbound hb hdiff).2.differentiableAt

private theorem besselIGammaLaplace_ofReal {p : ℝ} (hp : 0 < p) {r : ℝ} (hr : 0 < r) :
    besselIGammaLaplace p (r : ℂ) =
      (1 / (r : ℂ)) ^ (p : ℂ) * Complex.Gamma (p : ℂ) := by
  rw [besselIGammaLaplace]
  convert Complex.integral_cpow_mul_exp_neg_mul_Ioi
    (a := (p : ℂ)) (by simpa using hp) hr using 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [show (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow ht.le]
  congr 1
  congr 1
  ring

/-- The Gamma Laplace-moment formula on the full positive complex half-plane. -/
theorem besselIGammaLaplace_eq {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.re) :
    besselIGammaLaplace p z =
      (1 / z) ^ (p : ℂ) * Complex.Gamma (p : ℂ) := by
  let U : Set ℂ := {w | 0 < w.re}
  let G : ℂ → ℂ := fun w => (1 / w) ^ (p : ℂ) * Complex.Gamma (p : ℂ)
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reLm.isLinear (0 : ℝ)).isPreconnected
  have hF : AnalyticOnNhd ℂ (besselIGammaLaplace p) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    exact (differentiableAt_besselIGammaLaplace hp hw).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hw0 : w ≠ 0 := by intro h; simp [U, h] at hw
    have hwi : 1 / w ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simpa only [one_div, Complex.inv_re] using
        div_pos hw (Complex.normSq_pos.mpr hw0)
    have hdiv : DifferentiableAt ℂ (fun w : ℂ => 1 / w) w := by
      simpa only [one_div] using (hasDerivAt_inv hw0).differentiableAt
    exact ((hdiv.cpow_const hwi).mul_const (Complex.Gamma (p : ℂ))).differentiableWithinAt
  have hac : (1 : ℂ) ∈ closure ({w | besselIGammaLaplace p w = G w} \ {(1 : ℂ)}) := by
    have ht : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1 |>.ofReal
    apply mem_closure_of_tendsto ht
    apply Filter.Eventually.of_forall
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨besselIGammaLaplace_ofReal hp (by linarith), ?_⟩
    simp only [Set.mem_singleton_iff]
    intro heq
    have heq' := congrArg Complex.re heq
    simp only [Complex.ofReal_re, Complex.one_re] at heq'
    linarith
  exact hF.eqOn_of_preconnected_of_mem_closure hG hconn
    (by change (0 : ℝ) < 1; norm_num) hac hz

/-- Exact assembly of the full Laplace moments of the endpoint Taylor polynomial. -/
theorem besselIEndpoint_laplace_polynomial {a : ℝ} (ha : -(1 / 2 : ℝ) < a)
    (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∑ k ∈ Finset.range (n + 1), (besselIEndpointCoefficient a k : ℂ) *
        besselIGammaLaplace (a + 1 / 2 + (k : ℝ)) z) =
      Complex.Gamma ((a : ℂ) + 1 / 2) * (1 / z) ^ ((a : ℂ) + 1 / 2) *
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * besselHankelCoefficient a k * (1 / z) ^ k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hp : 0 < a + 1 / 2 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [besselIGammaLaplace_eq hp hz]
  push_cast
  rw [Complex.cpow_add _ _ (one_div_ne_zero hz0), Complex.cpow_natCast]
  calc
    _ = ((besselIEndpointCoefficient a k : ℂ) *
        Complex.Gamma ((a : ℂ) + 1 / 2 + (k : ℂ))) *
        ((1 / z) ^ ((a : ℂ) + 1 / 2) * (1 / z) ^ k) := by ring
    _ = _ := by rw [besselIEndpointCoefficient_gamma ha k]; ring

theorem intervalIntegrable_besselIEndpointWeight {a : ℝ} (ha : -(1 / 2 : ℝ) < a) :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1 / 2) * besselIEndpointKernel a t)
      volume 0 2 := by
  have hw := ((intervalIntegrable_besselIPoissonWeight ha).comp_sub_left 1).symm
  norm_num only [sub_self, show (1 : ℝ) - -1 = 2 by norm_num] at hw
  have hi := hw.const_mul ((2 : ℝ) ^ (a - 1 / 2))⁻¹
  refine IntervalIntegrable.congr ?_ hi
  intro t ht
  rw [uIoc_of_le (by norm_num)] at ht
  dsimp only
  rw [besselIPoissonWeight_one_sub a ⟨ht.1.le, ht.2⟩]
  have h2 : (2 : ℝ) ^ (a - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp

/-- Exponential control of the opposite half of the endpoint integral. -/
theorem besselIEndpoint_far_bound {a : ℝ} (ha : -(1 / 2 : ℝ) < a)
    {z : ℂ} (hz : 0 < z.re) :
    ‖∫ t in (1 : ℝ)..2, Complex.exp (-z * t) *
        ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ)‖ ≤
      Real.exp (-z.re) *
        (∫ t in (1 : ℝ)..2, t ^ (a - 1 / 2) * besselIEndpointKernel a t) := by
  have hi : IntervalIntegrable
      (fun t : ℝ => t ^ (a - 1 / 2) * besselIEndpointKernel a t) volume 1 2 :=
    (intervalIntegrable_besselIEndpointWeight ha).mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  have hb := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (1 : ℝ) ≤ 2)
    (g := fun t : ℝ => Real.exp (-z.re) * (t ^ (a - 1 / 2) * besselIEndpointKernel a t))
    (f := fun t : ℝ => Complex.exp (-z * t) *
      ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ))
    (Filter.Eventually.of_forall fun t ht => ?_) (hi.const_mul (Real.exp (-z.re)))
  · simpa only [intervalIntegral.integral_const_mul] using hb
  · have hw : 0 ≤ t ^ (a - 1 / 2) * besselIEndpointKernel a t :=
      mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)
        (Real.rpow_nonneg (by linarith [ht.2]) _)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    apply mul_le_mul_of_nonneg_right _ hw
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    nlinarith [ht.1]

/-- Exponentially small tails when full Gamma moments replace the truncated moments. -/
theorem besselIGammaLaplace_tail_bound {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 1 ≤ z.re) :
    ‖∫ t in Ioi (1 : ℝ), ((t ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-z * t)‖ ≤
      Real.exp (-(z.re / 2)) * (2 : ℝ) ^ p * Real.Gamma p := by
  let g : ℝ → ℝ := fun t => Real.exp (-(z.re / 2)) *
    (t ^ (p - 1) * Real.exp (-((1 / 2 : ℝ) * t)))
  have hi : IntegrableOn g (Ioi 0) := by
    simpa only [g, IntegrableOn, Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < p - 1)
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          (Real.exp (-(z.re / 2)))
  have hb : ‖∫ t in Ioi (1 : ℝ), ((t ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-z * t)‖ ≤
      ∫ t in Ioi (1 : ℝ), g t := by
    apply MeasureTheory.norm_integral_le_of_norm_le (hi.mono_set (Ioi_subset_Ioi (by norm_num)))
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ht0.le _), Complex.norm_exp]
    have hrt : z.re / 2 + t / 2 ≤ z.re * t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr ht1.le)]
    calc
      _ ≤ t ^ (p - 1) * Real.exp (-(z.re / 2) - t / 2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0.le _)
        apply Real.exp_le_exp.mpr
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        linarith
      _ = g t := by
        dsimp [g]
        rw [show -(z.re / 2) - t / 2 = -(z.re / 2) + -((1 / 2 : ℝ) * t) by ring,
          Real.exp_add]
        ring
  have hmono : (∫ t in Ioi (1 : ℝ), g t) ≤ ∫ t in Ioi (0 : ℝ), g t := by
    apply MeasureTheory.setIntegral_mono_set hi
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      dsimp [g]
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.rpow_nonneg ht.le _)
        (Real.exp_nonneg _))
    · exact Filter.Eventually.of_forall fun t ht => lt_trans (by norm_num) ht
  refine (hb.trans hmono).trans_eq ?_
  dsimp only [g]
  rw [MeasureTheory.integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hp (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num
  ring

/-- Exact decomposition into the Taylor remainder, the opposite endpoint, and the full-moment
tails. Every integral here is convergent under the stated order and half-plane conditions. -/
theorem besselIEndpoint_error_decomposition {a : ℝ} (ha : -(1 / 2 : ℝ) < a)
    (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ t in (0 : ℝ)..2, Complex.exp (-z * t) *
        ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ)) -
      Complex.Gamma ((a : ℂ) + 1 / 2) * (1 / z) ^ ((a : ℂ) + 1 / 2) *
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * besselHankelCoefficient a k * (1 / z) ^ k) =
    (∫ t in (0 : ℝ)..1, Complex.exp (-z * t) *
        ((t ^ (a - 1 / 2) * (besselIEndpointKernel a t -
          ∑ k ∈ Finset.range (n + 1), besselIEndpointCoefficient a k * t ^ k) : ℝ) : ℂ)) +
      (∫ t in (1 : ℝ)..2, Complex.exp (-z * t) *
        ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ)) -
      (∑ k ∈ Finset.range (n + 1), (besselIEndpointCoefficient a k : ℂ) *
        (∫ t in Ioi (1 : ℝ), ((t ^ (a - 1 / 2 + (k : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-z * t))) := by
  let A : ℝ → ℂ := fun t => Complex.exp (-z * t) *
    ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ)
  let f : ℕ → ℝ → ℂ := fun k t => (besselIEndpointCoefficient a k : ℂ) *
    (((t ^ (a - 1 / 2 + (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-z * t))
  have hA : IntervalIntegrable A volume 0 2 := by
    have hw := intervalIntegrable_besselIEndpointWeight ha
    exact (show IntervalIntegrable (fun t : ℝ =>
      ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ)) volume 0 2 from
      ⟨hw.1.ofReal, hw.2.ofReal⟩).continuousOn_mul (by fun_prop)
  have hA01 : IntervalIntegrable A volume 0 1 := hA.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have hA12 : IntervalIntegrable A volume 1 2 := hA.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  have hf (k : ℕ) : IntegrableOn (f k) (Ioi 0) := by
    have hp : 0 < a + 1 / 2 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have he : a + 1 / 2 + (k : ℝ) - 1 = a - 1 / 2 + (k : ℝ) := by ring
    simpa only [IntegrableOn, f, he] using
      (integrableOn_besselIGammaLaplace hp hz).const_mul
        (besselIEndpointCoefficient a k : ℂ)
  have hf01 (k : ℕ) : IntervalIntegrable (f k) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((hf k).mono_set Ioc_subset_Ioi_self)
  have hsum : IntervalIntegrable (fun t => ∑ k ∈ Finset.range (n + 1), f k t) volume 0 1 := by
    exact ⟨integrable_finsetSum _ (fun k hk => (hf01 k).1),
      integrable_finsetSum _ (fun k hk => (hf01 k).2)⟩
  have hrem : (∫ t in (0 : ℝ)..1, Complex.exp (-z * t) *
      ((t ^ (a - 1 / 2) * (besselIEndpointKernel a t -
        ∑ k ∈ Finset.range (n + 1), besselIEndpointCoefficient a k * t ^ k) : ℝ) : ℂ)) =
      (∫ t in (0 : ℝ)..1, A t) - ∑ k ∈ Finset.range (n + 1), ∫ t in (0 : ℝ)..1, f k t := by
    rw [← intervalIntegral.integral_finsetSum (fun k hk => hf01 k),
      ← intervalIntegral.integral_sub hA01 hsum]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only [A, f]
    have hpow (k : ℕ) : t ^ (a - 1 / 2 + (k : ℝ)) = t ^ (a - 1 / 2) * t ^ k :=
      Real.rpow_add_natCast ht.1.ne' _ _
    simp_rw [hpow]
    push_cast
    rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hmoment (k : ℕ) : (∫ t in (0 : ℝ)..1, f k t) =
      (besselIEndpointCoefficient a k : ℂ) * besselIGammaLaplace (a + 1 / 2 + (k : ℝ)) z -
      (besselIEndpointCoefficient a k : ℂ) *
        (∫ t in Ioi (1 : ℝ), ((t ^ (a - 1 / 2 + (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-z * t)) := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi (hf k) zero_le_one]
    dsimp only [f, besselIGammaLaplace]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [show a + 1 / 2 + (k : ℝ) - 1 = a - 1 / 2 + (k : ℝ) by ring]
  rw [hrem, ← besselIEndpoint_laplace_polynomial ha n hz]
  change (∫ t in (0 : ℝ)..2, A t) - _ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hA01 hA12]
  simp_rw [hmoment]
  rw [Finset.sum_sub_distrib]
  ring

/-- Quantitative scalar expansion with an algebraic near-endpoint remainder and two explicit
exponentially small errors. It is uniform for all complex `z` with `1 ≤ re z`. -/
theorem exists_besselIEndpoint_expansion_bound {a : ℝ} (ha : -(1 / 2 : ℝ) < a) (n : ℕ) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ z.re →
      ‖(∫ t in (0 : ℝ)..2, Complex.exp (-z * t) *
          ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ)) -
        Complex.Gamma ((a : ℂ) + 1 / 2) * (1 / z) ^ ((a : ℂ) + 1 / 2) *
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * besselHankelCoefficient a k * (1 / z) ^ k)‖ ≤
      C * (1 / z.re) ^ (a + (n : ℝ) + 3 / 2) * Real.Gamma (a + (n : ℝ) + 3 / 2) +
        Real.exp (-z.re) *
          (∫ t in (1 : ℝ)..2, t ^ (a - 1 / 2) * besselIEndpointKernel a t) +
        Real.exp (-(z.re / 2)) *
          (∑ k ∈ Finset.range (n + 1), |besselIEndpointCoefficient a k| *
            (2 : ℝ) ^ (a + 1 / 2 + (k : ℝ)) * Real.Gamma (a + 1 / 2 + (k : ℝ))) := by
  obtain ⟨C, hCpos, hC⟩ := exists_besselIEndpoint_laplace_remainder_bound ha n
  refine ⟨C, hCpos, ?_⟩
  intro z hz
  have hzpos : 0 < z.re := lt_of_lt_of_le zero_lt_one hz
  have hsum : ‖∑ k ∈ Finset.range (n + 1), (besselIEndpointCoefficient a k : ℂ) *
      (∫ t in Ioi (1 : ℝ), ((t ^ (a - 1 / 2 + (k : ℝ)) : ℝ) : ℂ) * Complex.exp (-z * t))‖ ≤
      Real.exp (-(z.re / 2)) *
        (∑ k ∈ Finset.range (n + 1), |besselIEndpointCoefficient a k| *
          (2 : ℝ) ^ (a + 1 / 2 + (k : ℝ)) * Real.Gamma (a + 1 / 2 + (k : ℝ))) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hp : 0 < a + 1 / 2 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have he : a - 1 / 2 + (k : ℝ) = (a + 1 / 2 + (k : ℝ)) - 1 := by ring
    rw [he]
    have h := mul_le_mul_of_nonneg_left (besselIGammaLaplace_tail_bound hp hz)
      (abs_nonneg (besselIEndpointCoefficient a k))
    convert h using 1
    ring
  rw [besselIEndpoint_error_decomposition ha n hzpos]
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (hC z hzpos)
      (besselIEndpoint_far_bound ha hzpos))) hsum)

end PainleveOrthogonalSymplectic
