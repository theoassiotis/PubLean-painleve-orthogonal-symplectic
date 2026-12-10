import PainleveOrthogonalSymplectic.MomentMajorants
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform exponential-integral expansions on a bounded spectral parameter set.
The coefficients below are independent of the truncation order. -/

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology
noncomputable section
namespace PainleveOrthogonalSymplectic

/-- Coefficients of the normalized exponential integral of an integrable weight. -/
def rhExpIntegralCoeff (f : ℝ → ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  (w^k / (k.factorial : ℂ)) * ∫ t in (0:ℝ)..1, (t:ℂ)^k * f t

theorem continuous_rhExpIntegralCoeff (f : ℝ → ℂ) (k : ℕ) :
    Continuous (rhExpIntegralCoeff f k) := by
  exact (continuous_id.pow k |>.div_const _).mul_const _

private theorem exp_scaled_remainder_bound {B x t : ℝ} {w : ℂ}
    (hB : 0 ≤ B) (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hw : ‖w‖ ≤ B) (n : ℕ) :
    ‖Complex.exp (((x*t:ℝ):ℂ)*w) -
      ∑ k ∈ Finset.range n, (((x*t:ℝ):ℂ)*w)^k / (k.factorial:ℂ)‖ ≤
      x^n * (B^n * Real.exp B) := by
  have hnorm : ‖((x*t:ℝ):ℂ)*w‖ ≤ x*B := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1 ht.1)]
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hw),mul_nonneg hx.1 (sub_nonneg.mpr ht.2),norm_nonneg w]
  have hnormB : ‖((x*t:ℝ):ℂ)*w‖ ≤ B :=
    hnorm.trans (mul_le_of_le_one_left hB hx.2)
  calc
    _ ≤ ‖((x*t:ℝ):ℂ)*w‖^n * Real.exp ‖((x*t:ℝ):ℂ)*w‖ :=
      Complex.norm_exp_sub_sum_le_norm_mul_exp _ _
    _ ≤ (x*B)^n * Real.exp B := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm n)
      (Real.exp_le_exp.mpr hnormB) (Real.exp_nonneg _) (pow_nonneg (mul_nonneg hx.1 hB) _)
    _ = _ := by simp only [mul_pow]; ring

/-- Uniform Taylor estimate, valid for every integrable normalized weight.
No regularity at zero of the weight is required. -/
theorem norm_rhExpIntegral_sub_sum_le {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) {B : ℝ} (hB : 0 ≤ B)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ B) (n : ℕ) :
    ‖(∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w) * f t) -
      ∑ k ∈ Finset.range n, (x:ℂ)^k * rhExpIntegralCoeff f k w‖ ≤
      x^n * (B^n * Real.exp B) * (∫ t in (0:ℝ)..1, ‖f t‖) := by
  have hpoly (k : ℕ) : IntervalIntegrable (fun t : ℝ => (t:ℂ)^k * f t) volume 0 1 :=
    hf.continuousOn_mul (by fun_prop)
  have hterm (k : ℕ) : IntervalIntegrable
      (fun t : ℝ => ((((x*t:ℝ):ℂ)*w)^k / (k.factorial:ℂ))*f t) volume 0 1 :=
    hf.continuousOn_mul (by fun_prop)
  have hexp : IntervalIntegrable
      (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)*f t) volume 0 1 :=
    hf.continuousOn_mul (by fun_prop)
  have hsum : (∫ t in (0:ℝ)..1,
      (∑ k ∈ Finset.range n, (((x*t:ℝ):ℂ)*w)^k / (k.factorial:ℂ))*f t) =
      ∑ k ∈ Finset.range n, (x:ℂ)^k * rhExpIntegralCoeff f k w := by
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum (fun k _ => hterm k)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [rhExpIntegralCoeff,← mul_assoc,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    push_cast
    simp only [mul_pow]
    ring
  rw [← hsum,← intervalIntegral.integral_sub hexp
    (hf.continuousOn_mul (by fun_prop))]
  have hbound (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      ‖Complex.exp (((x*t:ℝ):ℂ)*w)*f t -
        (∑ k ∈ Finset.range n, (((x*t:ℝ):ℂ)*w)^k/(k.factorial:ℂ))*f t‖ ≤
      (x^n*(B^n*Real.exp B))*‖f t‖ := by
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (exp_scaled_remainder_bound hB hx ⟨ht.1.le,ht.2⟩ hw n) (norm_nonneg _)
  have h := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hbound) (hf.norm.const_mul (x^n*(B^n*Real.exp B)))
  simpa only [intervalIntegral.integral_const_mul] using h

/-- The normalized and physical exponential integrals agree exactly. -/
theorem rhExpIntegral_scaling (m : ℝ → ℂ) (x : ℝ) (w : ℂ) :
    (x:ℂ) * (∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w)*m (x*t)) =
      ∫ t in (0:ℝ)..x, Complex.exp ((t:ℂ)*w)*m t := by
  simpa only [mul_zero,mul_one,Complex.real_smul] using
    (intervalIntegral.smul_integral_comp_mul_left
      (f := fun t : ℝ => Complex.exp ((t:ℂ)*w)*m t) (a:=0) (b:=1) x)

/-- The power-weight normalized exponential kernel. -/
def rhExpPowerKernel (p x : ℝ) (w : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w) * (t^p : ℝ)

/-- The logarithmic companion to the power-weight kernel. -/
def rhExpLogKernel (p x : ℝ) (w : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w) * (t^p * Real.log t : ℝ)

theorem intervalIntegrable_complex_rpow {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ => (t^p : ℝ) : ℝ → ℂ) volume 0 1 := by
  exact intervalIntegrable_iff.mpr (Complex.ofRealCLM.integrable_comp
    (intervalIntegral.intervalIntegrable_rpow' hp).def')

theorem intervalIntegrable_complex_rpow_log {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ => ((t^p * Real.log t : ℝ):ℂ)) volume 0 1 := by
  refine (intervalIntegrable_rpow_mul_abs_log hp zero_le_one le_rfl).mono_fun'
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const p).mul Real.measurable_log)).aestronglyMeasurable ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg ht.1.le p),le_refl]

/-- The power-kernel coefficient functions, shared by every truncation. -/
def rhExpPowerCoeff (p : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  rhExpIntegralCoeff (fun t : ℝ => (t^p : ℝ)) k w

/-- The logarithmic-kernel coefficient functions, shared by every truncation. -/
def rhExpLogCoeff (p : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  rhExpIntegralCoeff (fun t : ℝ => (t^p * Real.log t : ℝ)) k w

theorem continuous_rhExpPowerCoeff (p : ℝ) (k : ℕ) :
    Continuous (rhExpPowerCoeff p k) := continuous_rhExpIntegralCoeff _ _

theorem continuous_rhExpLogCoeff (p : ℝ) (k : ℕ) :
    Continuous (rhExpLogCoeff p k) := continuous_rhExpIntegralCoeff _ _

/-- Uniform Taylor expansion of the power kernel on every bounded spectral set. -/
theorem exists_rhExpPowerKernel_series_bound {p : ℝ} (hp : -1 < p) (B : ℝ) (M : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖rhExpPowerKernel p x w - ∑ k ∈ Finset.range (M+1),
        (x:ℂ)^k * rhExpPowerCoeff p k w‖ ≤ K*x^(M+1) := by
  let B' := max B 0
  let A := ∫ t in (0:ℝ)..1, ‖((t^p:ℝ):ℂ)‖
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)
  refine ⟨(B'^(M+1)*Real.exp B')*A,mul_nonneg (by positivity) hA,?_⟩
  intro x hx w hw
  have h := norm_rhExpIntegral_sub_sum_le (intervalIntegrable_complex_rpow hp)
    (le_max_right B 0) hx (hw.trans (le_max_left B 0)) (M+1)
  simpa only [rhExpPowerKernel,rhExpPowerCoeff,mul_assoc,mul_left_comm,mul_comm,A,B'] using h

/-- Uniform Taylor expansion of the logarithmic kernel, with the singular
logarithm integrated absolutely rather than bounded pointwise at zero. -/
theorem exists_rhExpLogKernel_series_bound {p : ℝ} (hp : -1 < p) (B : ℝ) (M : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖rhExpLogKernel p x w - ∑ k ∈ Finset.range (M+1),
        (x:ℂ)^k * rhExpLogCoeff p k w‖ ≤ K*x^(M+1) := by
  let B' := max B 0
  let A := ∫ t in (0:ℝ)..1, ‖((t^p*Real.log t:ℝ):ℂ)‖
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)
  refine ⟨(B'^(M+1)*Real.exp B')*A,mul_nonneg (by positivity) hA,?_⟩
  intro x hx w hw
  have h := norm_rhExpIntegral_sub_sum_le (intervalIntegrable_complex_rpow_log hp)
    (le_max_right B 0) hx (hw.trans (le_max_left B 0)) (M+1)
  simpa only [rhExpLogKernel,rhExpLogCoeff,mul_assoc,mul_left_comm,mul_comm,A,B'] using h

/-- The fractional or logarithmic scale carried by the mass expansion. -/
def rhOriginSeriesScale (p : ℝ) (logCase : Bool) (x : ℝ) : ℝ :=
  x^p * if logCase then Real.log x else 1

theorem abs_rhOriginSeriesScale_mul_le {p x t : ℝ} (hp : 0 < p)
    (hx : x ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) (logCase : Bool) :
    |rhOriginSeriesScale p logCase (x*t)| ≤
      (1+|rhOriginSeriesScale p logCase x|)*(1+|Real.log t|) := by
  have hxp : 0 ≤ x^p := Real.rpow_nonneg hx.1.le _
  have htp : 0 ≤ t^p := Real.rpow_nonneg ht.1.le _
  have hxp1 : x^p ≤ 1 := Real.rpow_le_one hx.1.le hx.2 hp.le
  have htp1 : t^p ≤ 1 := Real.rpow_le_one ht.1.le ht.2 hp.le
  cases logCase
  · simp only [rhOriginSeriesScale,Bool.false_eq_true,↓reduceIte,mul_one,
      Real.mul_rpow hx.1.le ht.1.le,abs_of_nonneg hxp,
      abs_of_nonneg (mul_nonneg hxp htp)]
    have h := mul_le_mul_of_nonneg_left htp1 hxp
    nlinarith [abs_nonneg (Real.log t)]
  · simp only [rhOriginSeriesScale,↓reduceIte,Real.mul_rpow hx.1.le ht.1.le,
      Real.log_mul hx.1.ne' ht.1.ne',abs_mul,abs_of_nonneg hxp,
      abs_of_nonneg htp]
    calc
      _ ≤ (x^p*t^p)*(|Real.log x|+|Real.log t|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg hxp htp)
      _ ≤ x^p*|Real.log x|+|Real.log t| := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hxp htp1) (abs_nonneg (Real.log x))
        have h2 := mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right hxp htp1).trans hxp1) (abs_nonneg (Real.log t))
        nlinarith
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hxp (abs_nonneg (Real.log x))) (abs_nonneg (Real.log t))]

/-- A mass remainder gains one full ordinary power after the physical
exponential integral, uniformly on a bounded set of complex parameters. -/
theorem exists_rhExpIntegral_remainder_bound {p δ : ℝ} (hp : 0 < p)
    (_hδ : 0 < δ) (hδ1 : δ ≤ 1) (logCase : Bool)
    {f : ℝ → ℂ} {K : ℝ} (hK : 0 ≤ K) (n : ℕ)
    (hR : ∀ x ∈ Ioc (0:ℝ) δ,
      ‖f x‖ ≤ K*x^n*(1+|rhOriginSeriesScale p logCase x|)) (B : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ x ∈ Ioc (0:ℝ) δ, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖(x:ℂ)*(∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w)*f (x*t))‖ ≤
        C*x^(n+1)*(1+|rhOriginSeriesScale p logCase x|) := by
  let B' := max B 0
  let A := ∫ t in (0:ℝ)..1, (1+|Real.log t|)
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one (by intros; positivity)
  have hInt : IntervalIntegrable (fun t : ℝ => 1+|Real.log t|) volume 0 1 := by
    have hlog := intervalIntegrable_rpow_mul_abs_log (s:=0) (by norm_num) zero_le_one le_rfl
    exact (intervalIntegrable_const).add (by simpa only [Real.rpow_zero,one_mul] using hlog)
  refine ⟨2*K*Real.exp B'*A,by positivity,?_⟩
  intro x hx w hw
  have hx1 : x ≤ 1 := hx.2.trans hδ1
  have hBound (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      ‖Complex.exp (((x*t:ℝ):ℂ)*w)*f (x*t)‖ ≤
      (2*K*Real.exp B'*x^n*(1+|rhOriginSeriesScale p logCase x|))*(1+|Real.log t|) := by
    have hxt : x*t ∈ Ioc (0:ℝ) δ :=
      ⟨mul_pos hx.1 ht.1,(mul_le_of_le_one_right hx.1.le ht.2).trans hx.2⟩
    have hY := abs_rhOriginSeriesScale_mul_le hp ⟨hx.1,hx1⟩ ht logCase
    have hPow : (x*t)^n ≤ x^n := pow_le_pow_left₀ (mul_nonneg hx.1.le ht.1.le)
      (mul_le_of_le_one_right hx.1.le ht.2) n
    have hExp : ‖Complex.exp (((x*t:ℝ):ℂ)*w)‖ ≤ Real.exp B' := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hxt.1]
      exact (mul_le_mul_of_nonneg_right
        (hxt.2.trans hδ1) (norm_nonneg w)).trans
          (by simpa only [one_mul,B'] using hw.trans (le_max_left B 0))
    rw [norm_mul]
    calc
      _ ≤ Real.exp B'*(K*x^n*(1+|rhOriginSeriesScale p logCase (x*t)|)) :=
        mul_le_mul hExp ((hR _ hxt).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hK) (by positivity)))
          (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ _ := by
        have h1 : 1 ≤ (1+|rhOriginSeriesScale p logCase x|)*(1+|Real.log t|) := by
          nlinarith [abs_nonneg (rhOriginSeriesScale p logCase x),abs_nonneg (Real.log t)]
        have h2 : 1+|rhOriginSeriesScale p logCase (x*t)| ≤
            2*((1+|rhOriginSeriesScale p logCase x|)*(1+|Real.log t|)) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2
          (mul_nonneg (Real.exp_nonneg B') (mul_nonneg hK (pow_nonneg hx.1.le n)))
        nlinarith only [h3]
  have h := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hBound) (hInt.const_mul _)
  rw [intervalIntegral.integral_const_mul] at h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
  have hh := mul_le_mul_of_nonneg_left h hx.1.le
  simpa only [A,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hh

/-- Continuity in the spectral variable of the actual physical integral.
Only continuity on its interval of integration is assumed. -/
theorem continuous_rhExpIntegral {x : ℝ} (hx : 0 ≤ x) {m : ℝ → ℂ}
    (hm : ContinuousOn m (Icc 0 x)) :
    Continuous (fun w : ℂ => ∫ t in (0:ℝ)..x, Complex.exp ((t:ℂ)*w)*m t) := by
  let q : ℝ → ℝ := fun t => max 0 (min x t)
  have hq (t : ℝ) : q t ∈ Icc 0 x :=
    ⟨le_max_left _ _,max_le hx (min_le_left _ _)⟩
  have hmc : Continuous (fun t : ℝ => m (q t)) :=
    hm.comp_continuous (by dsimp [q]; fun_prop) hq
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun w : ℂ => fun t : ℝ => Complex.exp ((t:ℂ)*w)*m (q t))
    (by
      change Continuous (fun z : ℂ × ℝ => Complex.exp ((z.2:ℂ)*z.1)*m (q z.2))
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)).mul (hmc.comp continuous_snd)) 0 x
  apply h.congr
  intro w
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc 0 x := by simpa only [uIcc_of_le hx] using ht
  have he : q t = t := by dsimp [q]; rw [min_eq_right ht'.2,max_eq_right ht'.1]
  simp only [he]

/-- Real-valued masses give continuous actual exponential integrals. -/
theorem continuous_rhExpIntegral_real {x : ℝ} (hx : 0 ≤ x) {m : ℝ → ℝ}
    (hm : ContinuousOn m (Icc 0 x)) :
    Continuous (fun w : ℂ => ∫ t in (0:ℝ)..x, Complex.exp ((t:ℂ)*w)*(m t:ℂ)) :=
  continuous_rhExpIntegral hx (Complex.continuous_ofReal.comp_continuousOn hm)

/-- Exact power-kernel scaling for the physical integral. -/
theorem rhExpPowerKernel_scaling {p x : ℝ} (hx : 0 < x) (w : ℂ) :
    (∫ t in (0:ℝ)..x, Complex.exp ((t:ℂ)*w)*(t^p:ℝ)) =
      ((x*x^p:ℝ):ℂ)*rhExpPowerKernel p x w := by
  rw [← rhExpIntegral_scaling (fun t : ℝ => (t^p:ℝ)) x w]
  have he : (∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w)*((x*t)^p:ℝ)) =
      (x^p:ℝ)*rhExpPowerKernel p x w := by
    rw [rhExpPowerKernel,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    apply ae_of_all
    intro t ht
    have ht' : 0 < t := (uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1) ▸ ht).1
    rw [Real.mul_rpow hx.le ht'.le]
    push_cast
    ring
  rw [he,Complex.ofReal_mul,mul_assoc]

/-- Exact logarithmic splitting; the `log t` companion is an ordinary
coefficient contribution after the integer-order shift. -/
theorem rhExpLogKernel_scaling {p x : ℝ} (hp : -1 < p) (hx : 0 < x) (w : ℂ) :
    (∫ t in (0:ℝ)..x, Complex.exp ((t:ℂ)*w)*(t^p*Real.log t:ℝ)) =
      ((x*x^p:ℝ):ℂ)*((Real.log x:ℂ)*rhExpPowerKernel p x w+rhExpLogKernel p x w) := by
  rw [← rhExpIntegral_scaling (fun t : ℝ => (t^p*Real.log t:ℝ)) x w]
  have hP : IntervalIntegrable
      (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)*(t^p:ℝ)) volume 0 1 :=
    (intervalIntegrable_complex_rpow hp).continuousOn_mul (by fun_prop)
  have hL : IntervalIntegrable
      (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)*(t^p*Real.log t:ℝ)) volume 0 1 :=
    (intervalIntegrable_complex_rpow_log hp).continuousOn_mul (by fun_prop)
  have he : (∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w)*((x*t)^p*Real.log (x*t):ℝ)) =
      (x^p:ℝ)*((Real.log x:ℂ)*rhExpPowerKernel p x w+rhExpLogKernel p x w) := by
    rw [rhExpPowerKernel,rhExpLogKernel,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hP.const_mul _) hL,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    apply ae_of_all
    intro t ht
    have ht' : 0 < t := (uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1) ▸ ht).1
    rw [Real.mul_rpow hx.le ht'.le,Real.log_mul hx.ne' ht'.ne']
    push_cast
    ring
  rw [he,Complex.ofReal_mul,mul_assoc]

/-- The triangular convolution, independent of a truncation order. -/
def rhKernelConvolutionCoeff (q : ℕ → ℕ → ℂ → ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (k+1), q i (k-i) w

theorem continuous_rhKernelConvolutionCoeff {q : ℕ → ℕ → ℂ → ℂ}
    (hq : ∀ i j, Continuous (q i j)) (k : ℕ) :
    Continuous (rhKernelConvolutionCoeff q k) := by
  unfold rhKernelConvolutionCoeff
  exact continuous_finsetSum _ (fun i _ => hq i (k-i))

private theorem kernelConvolution_sum_eq (q : ℕ → ℕ → ℂ → ℂ)
    (M : ℕ) (x : ℝ) (w : ℂ) :
    (∑ k ∈ Finset.range (M+1), (x:ℂ)^k*rhKernelConvolutionCoeff q k w) =
      ∑ i ∈ Finset.range (M+1), (x:ℂ)^i*
        ∑ j ∈ Finset.range (M+1-i), (x:ℂ)^j*q i j w := by
  simp only [rhKernelConvolutionCoeff,Finset.mul_sum]
  have h := Finset.sum_range_diag_flip (M+1)
    (fun i j => (x:ℂ)^(i+j)*q i j w)
  convert h using 2
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  · simp only [pow_add,mul_assoc]

/-- Triangular assembly of uniform kernel series. Its single coefficient
sequence works simultaneously for every truncation order. -/
theorem exists_rhKernelConvolution_series_bound
    {F : ℕ → ℝ → ℂ → ℂ} {q : ℕ → ℕ → ℂ → ℂ} (B : ℝ)
    (hSeries : ∀ i M : ℕ, ∃ C ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1,
      ∀ w : ℂ, ‖w‖ ≤ B →
      ‖F i x w - ∑ j ∈ Finset.range (M+1), (x:ℂ)^j*q i j w‖ ≤ C*x^(M+1))
    (M : ℕ) : ∃ C ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖(∑ i ∈ Finset.range (M+1), (x:ℂ)^i*F i x w) -
        ∑ k ∈ Finset.range (M+1), (x:ℂ)^k*rhKernelConvolutionCoeff q k w‖ ≤
          C*x^(M+1) := by
  classical
  choose K hK hBound using hSeries
  refine ⟨∑ i ∈ Finset.range (M+1), K i (M-i),
    Finset.sum_nonneg (fun i _ => hK i (M-i)),?_⟩
  intro x hx w hw
  rw [kernelConvolution_sum_eq,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range (M+1), ‖(x:ℂ)^i*F i x w -
        (x:ℂ)^i*∑ j ∈ Finset.range (M+1-i), (x:ℂ)^j*q i j w‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (M+1), K i (M-i)*x^(M+1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiM : i ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [← mul_sub,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
      have h := hBound i (M-i) x hx w hw
      rw [show M-i+1 = M+1-i by omega] at h
      calc
        _ ≤ x^i*(K i (M-i)*x^(M+1-i)) := mul_le_mul_of_nonneg_left h (pow_nonneg hx.1 _)
        _ = _ := by
          calc
            _ = K i (M-i)*(x^i*x^(M+1-i)) := by ring
            _ = _ := by rw [← pow_add,Nat.add_sub_of_le (by omega : i ≤ M+1)]
    _ = _ := (Finset.sum_mul ..).symm

/-- Ordinary coefficients after exponential integration of a mass series. -/
def rhExpMassOrdinaryCoeff (u : ℕ → ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  rhKernelConvolutionCoeff (fun i j w => (u i:ℂ)*rhExpPowerCoeff (i:ℝ) j w) k w

/-- Fractional coefficients after exponential integration of a mass series. -/
def rhExpMassFractionalCoeff (p : ℝ) (v : ℕ → ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  rhKernelConvolutionCoeff (fun i j w => (v i:ℂ)*rhExpPowerCoeff (p+i) j w) k w

theorem continuous_rhExpMassOrdinaryCoeff (u : ℕ → ℝ) (k : ℕ) :
    Continuous (rhExpMassOrdinaryCoeff u k) :=
  continuous_rhKernelConvolutionCoeff (fun _ _ => continuous_const.mul (continuous_rhExpPowerCoeff _ _)) k

theorem continuous_rhExpMassFractionalCoeff (p : ℝ) (v : ℕ → ℝ) (k : ℕ) :
    Continuous (rhExpMassFractionalCoeff p v k) :=
  continuous_rhKernelConvolutionCoeff (fun _ _ => continuous_const.mul (continuous_rhExpPowerCoeff _ _)) k

private theorem const_mul_kernel_series {F : ℝ → ℂ → ℂ} {q : ℕ → ℂ → ℂ}
    {B : ℝ} (a : ℂ) (M : ℕ)
    (h : ∃ C ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖F x w-∑ j ∈ Finset.range (M+1), (x:ℂ)^j*q j w‖ ≤ C*x^(M+1)) :
    ∃ C ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖a*F x w-∑ j ∈ Finset.range (M+1), (x:ℂ)^j*(a*q j w)‖ ≤ C*x^(M+1) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨‖a‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
  intro x hx w hw
  have he : (∑ j ∈ Finset.range (M+1), (x:ℂ)^j*(a*q j w)) =
      a*∑ j ∈ Finset.range (M+1), (x:ℂ)^j*q j w := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [he,← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_left (h x hx w hw) (norm_nonneg _)).trans_eq (by ring)

/-- Uniform assembly of the two integrated kernel families. The coefficients
are continuous in the spectral variable and fixed before the truncation order. -/
theorem exists_rhExpMassKernel_series_bound {p : ℝ} (hp : 0 < p)
    (u v : ℕ → ℝ) (B : ℝ) (M : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ B → ∀ y : ℝ,
      ‖((x:ℂ)*∑ i ∈ Finset.range (M+1), (x:ℂ)^i*
          ((u i:ℂ)*rhExpPowerKernel (i:ℝ) x w+
            (y:ℂ)*((v i:ℂ)*rhExpPowerKernel (p+i) x w))) -
        ∑ k ∈ Finset.range (M+1), (x:ℂ)^(k+1)*
          (rhExpMassOrdinaryCoeff u k w+(y:ℂ)*rhExpMassFractionalCoeff p v k w)‖ ≤
        K*x^(M+2)*(1+|y|) := by
  obtain ⟨C,hC,hU⟩ := exists_rhKernelConvolution_series_bound B
    (fun i L => const_mul_kernel_series (u i:ℂ) L
      (exists_rhExpPowerKernel_series_bound (p:=(i:ℝ)) (by have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg i; linarith) B L)) M
  obtain ⟨D,hD,hV⟩ := exists_rhKernelConvolution_series_bound B
    (fun i L => const_mul_kernel_series (v i:ℂ) L
      (exists_rhExpPowerKernel_series_bound (p:=p+i) (by have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg i; linarith) B L)) M
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro x hx w hw y
  let U := (∑ i ∈ Finset.range (M+1), (x:ℂ)^i*((u i:ℂ)*rhExpPowerKernel (i:ℝ) x w)) -
    ∑ k ∈ Finset.range (M+1), (x:ℂ)^k*rhExpMassOrdinaryCoeff u k w
  let V := (∑ i ∈ Finset.range (M+1), (x:ℂ)^i*((v i:ℂ)*rhExpPowerKernel (p+i) x w)) -
    ∑ k ∈ Finset.range (M+1), (x:ℂ)^k*rhExpMassFractionalCoeff p v k w
  have hU' : ‖U‖ ≤ C*x^(M+1) := hU x hx w hw
  have hV' : ‖V‖ ≤ D*x^(M+1) := hV x hx w hw
  have he : ((x:ℂ)*∑ i ∈ Finset.range (M+1), (x:ℂ)^i*
          ((u i:ℂ)*rhExpPowerKernel (i:ℝ) x w+
            (y:ℂ)*((v i:ℂ)*rhExpPowerKernel (p+i) x w))) -
        ∑ k ∈ Finset.range (M+1), (x:ℂ)^(k+1)*
          (rhExpMassOrdinaryCoeff u k w+(y:ℂ)*rhExpMassFractionalCoeff p v k w) =
      (x:ℂ)*(U+(y:ℂ)*V) := by
    dsimp [U,V]
    simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_sub,pow_succ]
    ring_nf
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  calc
    _ ≤ x*(‖U‖+|y| *‖V‖) := mul_le_mul_of_nonneg_left
      ((norm_add_le U ((y:ℂ)*V)).trans_eq (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs])) hx.1
    _ ≤ x*(C*x^(M+1)+|y| *(D*x^(M+1))) := mul_le_mul_of_nonneg_left
      (add_le_add hU' (mul_le_mul_of_nonneg_left hV' (abs_nonneg y))) hx.1
    _ ≤ _ := by
      have h := mul_nonneg (pow_nonneg hx.1 (M+2))
        (show 0 ≤ D+C*|y| by positivity)
      simp only [show M+2 = (M+1)+1 by omega,pow_succ] at h ⊢
      nlinarith only [h]

/-- Two-branch finite mass polynomial (the nonlogarithmic scale). -/
def rhExpMassPolynomial (p : ℝ) (u v : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (M+1), ((u i:ℂ)*(t:ℂ)^i+(v i:ℂ)*(t:ℂ)^i*(t^p:ℝ))

theorem continuousOn_rhExpMassPolynomial {p : ℝ} (hp : 0 ≤ p)
    (u v : ℕ → ℝ) (M : ℕ) : Continuous (rhExpMassPolynomial p u v M) := by
  unfold rhExpMassPolynomial
  apply continuous_finsetSum
  intro i hi
  exact (continuous_const.mul (Complex.continuous_ofReal.pow i)).add
    ((continuous_const.mul (Complex.continuous_ofReal.pow i)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hp)))

private theorem rhExpMassPolynomial_normalized {p x : ℝ} (hp : 0 < p)
    (hx : 0 < x) (u v : ℕ → ℝ) (M : ℕ) (w : ℂ) :
    (∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w)*rhExpMassPolynomial p u v M (x*t)) =
      ∑ i ∈ Finset.range (M+1), (x:ℂ)^i*
        ((u i:ℂ)*rhExpPowerKernel (i:ℝ) x w+
          (x^p:ℝ)*((v i:ℂ)*rhExpPowerKernel (p+i) x w)) := by
  let G (i : ℕ) (t : ℝ) : ℂ := (x:ℂ)^i*
    ((u i:ℂ)*(Complex.exp (((x*t:ℝ):ℂ)*w)*(t^(i:ℝ):ℝ))+
      (x^p:ℝ)*((v i:ℂ)*(Complex.exp (((x*t:ℝ):ℂ)*w)*(t^(p+i):ℝ))))
  have hU (i : ℕ) : IntervalIntegrable
      (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)*(t^(i:ℝ):ℝ)) volume 0 1 :=
    (intervalIntegrable_complex_rpow (p:=(i:ℝ)) (by have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg i; linarith)).continuousOn_mul (by fun_prop)
  have hV (i : ℕ) : IntervalIntegrable
      (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)*(t^(p+i):ℝ)) volume 0 1 :=
    (intervalIntegrable_complex_rpow (p:=p+i) (by have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg i; linarith)).continuousOn_mul (by fun_prop)
  have hG (i : ℕ) : IntervalIntegrable (G i) volume 0 1 :=
    ((hU i).const_mul _ |>.add (((hV i).const_mul _).const_mul _)).const_mul _
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ i ∈ Finset.range (M+1), G i t := by
      apply intervalIntegral.integral_congr_ae
      apply ae_of_all
      intro t ht
      have ht' : 0 < t := (uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1) ▸ ht).1
      rw [rhExpMassPolynomial,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [G]
      rw [Real.mul_rpow hx.le ht'.le,Real.rpow_add ht',Real.rpow_natCast]
      push_cast
      ring
    _ = ∑ i ∈ Finset.range (M+1), ∫ t in (0:ℝ)..1, G i t :=
      intervalIntegral.integral_finsetSum (fun i _ => hG i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [G]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hU i).const_mul _) (((hV i).const_mul _).const_mul _)]
      simp only [intervalIntegral.integral_const_mul,rhExpPowerKernel]

/-- A full coefficient expansion for the physical exponential integral of
a two-branch nonlogarithmic mass series. All coefficients are fixed before M. -/
theorem rhExpIntegral_mass_series {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {m : ℝ → ℂ} (hm : ContinuousOn m (Icc 0 δ)) (u v : ℕ → ℝ)
    (hMass : ∀ M : ℕ, ∃ K ≥ (0:ℝ), ∀ x ∈ Ioc (0:ℝ) δ,
      ‖m x-rhExpMassPolynomial p u v M x‖ ≤ K*x^(M+1)*(1+x^p)) (B : ℝ) :
    ∀ M : ℕ, ∃ K ≥ (0:ℝ), ∀ x ∈ Ioc (0:ℝ) δ, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖(∫ t in (0:ℝ)..x, Complex.exp ((t:ℂ)*w)*m t) -
        ∑ k ∈ Finset.range (M+1), (x:ℂ)^(k+1)*
          (rhExpMassOrdinaryCoeff u k w+(x^p:ℝ)*rhExpMassFractionalCoeff p v k w)‖ ≤
        K*x^(M+2)*(1+x^p) := by
  intro M
  obtain ⟨K,hK,hR⟩ := hMass M
  have hR' : ∀ x ∈ Ioc (0:ℝ) δ,
      ‖(m x-rhExpMassPolynomial p u v M x)‖ ≤
        K*x^(M+1)*(1+|rhOriginSeriesScale p false x|) := by
    intro x hx
    simpa only [rhOriginSeriesScale,Bool.false_eq_true,↓reduceIte,mul_one,
      abs_of_nonneg (Real.rpow_nonneg hx.1.le p)] using hR x hx
  obtain ⟨C,hC,hBound⟩ := exists_rhExpIntegral_remainder_bound hp hδ hδ1 false hK (M+1) hR' B
  obtain ⟨D,hD,hPoly⟩ := exists_rhExpMassKernel_series_bound hp u v B M
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro x hx w hw
  have hx01 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans hδ1⟩
  have hBm := hBound x hx w hw
  have hBp := hPoly x hx01 w hw (x^p)
  have hCont : ContinuousOn (fun t : ℝ => m (x*t)) (Icc 0 1) :=
    hm.comp (by fun_prop) (fun t ht =>
      ⟨mul_nonneg hx.1.le ht.1,(mul_le_of_le_one_right hx.1.le ht.2).trans hx.2⟩)
  have hIM : IntervalIntegrable
      (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)*m (x*t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (by fun_prop : ContinuousOn (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)) (Icc 0 1)).mul hCont
  have hIP : IntervalIntegrable
      (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)*rhExpMassPolynomial p u v M (x*t)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (by fun_prop : Continuous (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w))).mul
      ((continuousOn_rhExpMassPolynomial hp.le u v M).comp (by fun_prop))
  have hEq : (∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w)*
      (m (x*t)-rhExpMassPolynomial p u v M (x*t))) =
      (∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w)*m (x*t)) -
      ∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w)*rhExpMassPolynomial p u v M (x*t) := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hIM hIP
  rw [hEq,mul_sub,rhExpMassPolynomial_normalized hp hx.1] at hBm
  rw [← rhExpIntegral_scaling m x w]
  simp only [rhOriginSeriesScale,Bool.false_eq_true,↓reduceIte,mul_one,
    abs_of_nonneg (Real.rpow_nonneg hx.1.le p),show M+1+1=M+2 by omega] at hBm
  rw [abs_of_nonneg (Real.rpow_nonneg hx.1.le p)] at hBp
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hBm hBp).trans_eq (by ring))

private def logShiftKernel (q : ℕ) (v : ℕ → ℝ) (i : ℕ) (x : ℝ) (w : ℂ) : ℂ :=
  if q ≤ i then (v (i-q):ℂ)*rhExpLogKernel (i:ℝ) x w else 0

private def logShiftCoeff (q : ℕ) (v : ℕ → ℝ) (i j : ℕ) (w : ℂ) : ℂ :=
  if q ≤ i then (v (i-q):ℂ)*rhExpLogCoeff (i:ℝ) j w else 0

/-- The ordinary coefficient generated by integrating the normalized log t term. -/
def rhExpMassLogCorrectionCoeff (q : ℕ) (v : ℕ → ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  rhKernelConvolutionCoeff (logShiftCoeff q v) k w

theorem continuous_rhExpMassLogCorrectionCoeff (q : ℕ) (v : ℕ → ℝ) (k : ℕ) :
    Continuous (rhExpMassLogCorrectionCoeff q v k) := by
  apply continuous_rhKernelConvolutionCoeff
  intro i j
  unfold logShiftCoeff
  split_ifs
  · exact continuous_const.mul (continuous_rhExpLogCoeff _ _)
  · exact continuous_const

private theorem logShift_series (q : ℕ) (v : ℕ → ℝ) (B : ℝ) (i M : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖logShiftKernel q v i x w-
        ∑ j ∈ Finset.range (M+1), (x:ℂ)^j*logShiftCoeff q v i j w‖ ≤ C*x^(M+1) := by
  by_cases hi : q ≤ i
  · simpa only [logShiftKernel,logShiftCoeff,ite_eq_left hi] using
      const_mul_kernel_series (v (i-q):ℂ) M
        (exists_rhExpLogKernel_series_bound (p:=(i:ℝ))
          (by have h : 0 ≤ (i:ℝ) := Nat.cast_nonneg i; linarith) B M)
  · refine ⟨0,le_rfl,?_⟩
    intro x hx w hw
    simp [logShiftKernel,logShiftCoeff,hi]

private theorem logShift_bound (q : ℕ) (v : ℕ → ℝ) (B : ℝ) (i : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ B → ‖logShiftKernel q v i x w‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := logShift_series q v B i 0
  have hzero (w : ℂ) : logShiftCoeff q v i 0 w = logShiftCoeff q v i 0 0 := by
    simp [logShiftCoeff,rhExpLogCoeff,rhExpIntegralCoeff]
  refine ⟨C+‖logShiftCoeff q v i 0 0‖,by positivity,?_⟩
  intro x hx w hw
  have h' : ‖logShiftKernel q v i x w-logShiftCoeff q v i 0 0‖ ≤ C*x := by
    simpa only [Nat.zero_add,Finset.sum_range_one,pow_zero,one_mul,pow_one,hzero] using h x hx w hw
  exact (norm_le_norm_sub_add (logShiftKernel q v i x w) (logShiftCoeff q v i 0 0)).trans
    (add_le_add (h'.trans (mul_le_of_le_one_right hC hx.2)) le_rfl)

private theorem logShift_sum (q M : ℕ) (v : ℕ → ℝ) (x : ℝ) (w : ℂ) :
    (∑ i ∈ Finset.range (M+1+q), (x:ℂ)^i*logShiftKernel q v i x w) =
      (x:ℂ)^q * ∑ i ∈ Finset.range (M+1), (x:ℂ)^i*((v i:ℂ)*rhExpLogKernel (q+i:ℝ) x w) := by
  rw [show M+1+q = q+(M+1) by omega,Finset.sum_range_add]
  have hz : (∑ i ∈ Finset.range q, (x:ℂ)^i*logShiftKernel q v i x w)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [logShiftKernel,show ¬ (q ≤ i) by have := Finset.mem_range.mp hi; omega]
  rw [hz,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [logShiftKernel,show q≤q+i by omega,↓reduceIte,Nat.add_sub_cancel_left,
    Nat.cast_add,pow_add,mul_assoc]

/-- Uniform ordinary expansion of the log t correction, with the integer
power shifted into the ordinary coefficient sequence before truncation. -/
theorem exists_rhExpLogMassKernel_series_bound (q : ℕ) (v : ℕ → ℝ) (B : ℝ) (M : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖(x:ℂ)^(q+1)*(∑ i ∈ Finset.range (M+1),
          (x:ℂ)^i*((v i:ℂ)*rhExpLogKernel (q+i:ℝ) x w)) -
        ∑ k ∈ Finset.range (M+1), (x:ℂ)^(k+1)*rhExpMassLogCorrectionCoeff q v k w‖ ≤
          K*x^(M+2) := by
  classical
  obtain ⟨C,hC,hSeries⟩ := exists_rhKernelConvolution_series_bound B (logShift_series q v B) M
  choose D hD hBound using logShift_bound q v B
  let A := ∑ i ∈ Finset.Ico (M+1) (M+1+q), D i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => hD i)
  refine ⟨C+A,add_nonneg hC hA,?_⟩
  intro x hx w hw
  let F (L : ℕ) := ∑ i ∈ Finset.range L, (x:ℂ)^i*logShiftKernel q v i x w
  have hTail : ‖F (M+1+q)-F (M+1)‖ ≤ A*x^(M+1) := by
    rw [← Finset.sum_Ico_eq_sub (fun i => (x:ℂ)^i*logShiftKernel q v i x w) (by omega)]
    calc
      _ ≤ ∑ i ∈ Finset.Ico (M+1) (M+1+q), ‖(x:ℂ)^i*logShiftKernel q v i x w‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico (M+1) (M+1+q), D i*x^(M+1) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
        exact (mul_le_mul (pow_le_pow_of_le_one hx.1 hx.2 (Finset.mem_Ico.mp hi).1)
          (hBound i x hx w hw) (norm_nonneg _) (pow_nonneg hx.1 _)).trans_eq (by ring)
      _ = _ := (Finset.sum_mul ..).symm
  have hS := hSeries x hx w hw
  have hTot := (norm_sub_le_norm_sub_add_norm_sub (F (M+1+q)) (F (M+1))
    (∑ k ∈ Finset.range (M+1), (x:ℂ)^k*rhExpMassLogCorrectionCoeff q v k w)).trans
      (add_le_add hTail hS)
  have hE : (x:ℂ)^(q+1)*(∑ i ∈ Finset.range (M+1),
          (x:ℂ)^i*((v i:ℂ)*rhExpLogKernel (q+i:ℝ) x w)) -
        ∑ k ∈ Finset.range (M+1), (x:ℂ)^(k+1)*rhExpMassLogCorrectionCoeff q v k w =
      (x:ℂ)*(F (M+1+q)-∑ k ∈ Finset.range (M+1),
        (x:ℂ)^k*rhExpMassLogCorrectionCoeff q v k w) := by
    dsimp [F]
    rw [logShift_sum]
    simp only [mul_sub,Finset.mul_sum,pow_succ]
    congr 1 <;> ring_nf
  rw [hE,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact (mul_le_mul_of_nonneg_left hTot hx.1).trans_eq (by rw [show M+2=(M+1)+1 by omega,pow_succ]; ring)

/-- The finite logarithmic mass polynomial. -/
def rhExpMassLogPolynomial (q : ℕ) (u v : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (M+1),
    ((u i:ℂ)*(t:ℂ)^i+(v i:ℂ)*(t:ℂ)^i*(t^q*Real.log t:ℝ))

private theorem rhExpMassLogPolynomial_normalized (q : ℕ) {x : ℝ}
    (hx : 0 < x) (u v : ℕ → ℝ) (M : ℕ) (w : ℂ) :
    IntervalIntegrable (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)*
      rhExpMassLogPolynomial q u v M (x*t)) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, Complex.exp (((x*t:ℝ):ℂ)*w)*rhExpMassLogPolynomial q u v M (x*t)) =
      (∑ i ∈ Finset.range (M+1), (x:ℂ)^i*
        ((u i:ℂ)*rhExpPowerKernel (i:ℝ) x w+
          (x^q*Real.log x:ℝ)*((v i:ℂ)*rhExpPowerKernel (q+i:ℝ) x w))) +
      (x:ℂ)^q*∑ i ∈ Finset.range (M+1), (x:ℂ)^i*((v i:ℂ)*rhExpLogKernel (q+i:ℝ) x w) := by
  let E (t : ℝ) := Complex.exp (((x*t:ℝ):ℂ)*w)
  let G (i : ℕ) (t : ℝ) : ℂ := (x:ℂ)^i*
    (((u i:ℂ)*(E t*(t^(i:ℝ):ℝ))+
      (x^q*Real.log x:ℝ)*((v i:ℂ)*(E t*(t^(q+i:ℝ):ℝ))))) +
      (x:ℂ)^q*((x:ℂ)^i*((v i:ℂ)*(E t*(t^(q+i:ℝ)*Real.log t:ℝ))))
  have hU (i : ℕ) : IntervalIntegrable (fun t : ℝ => E t*(t^(i:ℝ):ℝ)) volume 0 1 :=
    (intervalIntegrable_complex_rpow (p:=(i:ℝ))
      (by have h : 0 ≤ (i:ℝ) := Nat.cast_nonneg i; linarith)).continuousOn_mul (by dsimp [E]; fun_prop)
  have hV (i : ℕ) : IntervalIntegrable (fun t : ℝ => E t*(t^(q+i:ℝ):ℝ)) volume 0 1 :=
    (intervalIntegrable_complex_rpow (p:=q+i)
      (by have hq : 0 ≤ (q:ℝ) := Nat.cast_nonneg q; have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg i; linarith)).continuousOn_mul (by dsimp [E]; fun_prop)
  have hL (i : ℕ) : IntervalIntegrable (fun t : ℝ => E t*(t^(q+i:ℝ)*Real.log t:ℝ)) volume 0 1 :=
    (intervalIntegrable_complex_rpow_log (p:=q+i)
      (by have hq : 0 ≤ (q:ℝ) := Nat.cast_nonneg q; have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg i; linarith)).continuousOn_mul (by dsimp [E]; fun_prop)
  have hG (i : ℕ) : IntervalIntegrable (G i) volume 0 1 :=
    (((hU i).const_mul _ |>.add (((hV i).const_mul _).const_mul _)).const_mul _).add
      ((((hL i).const_mul _).const_mul _).const_mul _)
  have heq : (fun t : ℝ => E t*rhExpMassLogPolynomial q u v M (x*t)) =ᵐ[volume.restrict (Ioc 0 1)]
      (fun t => ∑ i ∈ Finset.range (M+1), G i t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [rhExpMassLogPolynomial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [G]
    rw [Real.log_mul hx.ne' ht.1.ne',Real.rpow_add ht.1,Real.rpow_natCast,Real.rpow_natCast]
    push_cast
    simp only [mul_pow]
    ring
  have hSum : IntervalIntegrable (fun t => ∑ i ∈ Finset.range (M+1), G i t) volume 0 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.range (M+1)) (fun i _ => hG i)
  refine ⟨hSum.congr_ae (by simpa only [uIoc_of_le zero_le_one] using heq.symm),?_⟩
  change (∫ t in (0:ℝ)..1, E t*rhExpMassLogPolynomial q u v M (x*t)) = _
  rw [intervalIntegral.integral_congr_ae_restrict (by simpa only [uIoc_of_le zero_le_one] using heq)]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hG i)]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [G]
  rw [intervalIntegral.integral_add
    (((hU i).const_mul _ |>.add (((hV i).const_mul _).const_mul _)).const_mul _)
    ((((hL i).const_mul _).const_mul _).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hU i).const_mul _) (((hV i).const_mul _).const_mul _)]
  simp only [intervalIntegral.integral_const_mul,rhExpPowerKernel,rhExpLogKernel,E]

/-- Ordinary coefficient of the full integer logarithmic mass transform. -/
def rhExpMassLogOrdinaryCoeff (q : ℕ) (u v : ℕ → ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  rhExpMassOrdinaryCoeff u k w+rhExpMassLogCorrectionCoeff q v k w

theorem continuous_rhExpMassLogOrdinaryCoeff (q : ℕ) (u v : ℕ → ℝ) (k : ℕ) :
    Continuous (rhExpMassLogOrdinaryCoeff q u v k) :=
  (continuous_rhExpMassOrdinaryCoeff u k).add (continuous_rhExpMassLogCorrectionCoeff q v k)

/-- The full physical integral expansion in the integer logarithmic case.
The log t contribution is shifted into the ordinary coefficient sequence. -/
theorem rhExpIntegral_logmass_series {q : ℕ} (hq : 0 < q) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {m : ℝ → ℂ} (hm : ContinuousOn m (Icc 0 δ))
    (u v : ℕ → ℝ)
    (hMass : ∀ M : ℕ, ∃ K ≥ (0:ℝ), ∀ x ∈ Ioc (0:ℝ) δ,
      ‖m x-rhExpMassLogPolynomial q u v M x‖ ≤ K*x^(M+1)*(1+|x^q*Real.log x|)) (B : ℝ) :
    ∀ M : ℕ, ∃ K ≥ (0:ℝ), ∀ x ∈ Ioc (0:ℝ) δ, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖(∫ t in (0:ℝ)..x, Complex.exp ((t:ℂ)*w)*m t) -
        ∑ k ∈ Finset.range (M+1), (x:ℂ)^(k+1)*
          (rhExpMassLogOrdinaryCoeff q u v k w+
            (x^q*Real.log x:ℝ)*rhExpMassFractionalCoeff (q:ℝ) v k w)‖ ≤
        K*x^(M+2)*(1+|x^q*Real.log x|) := by
  intro M
  have hqR : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨K,hK,hR⟩ := hMass M
  have hR' : ∀ x ∈ Ioc (0:ℝ) δ,
      ‖m x-rhExpMassLogPolynomial q u v M x‖ ≤
        K*x^(M+1)*(1+|rhOriginSeriesScale (q:ℝ) true x|) := by
    simpa only [rhOriginSeriesScale,↓reduceIte,Real.rpow_natCast] using hR
  obtain ⟨C,hC,hBound⟩ := exists_rhExpIntegral_remainder_bound hqR hδ hδ1 true hK (M+1) hR' B
  obtain ⟨D,hD,hPoly⟩ := exists_rhExpMassKernel_series_bound hqR u v B M
  obtain ⟨E,hE,hLog⟩ := exists_rhExpLogMassKernel_series_bound q v B M
  refine ⟨C+D+E,by positivity,?_⟩
  intro x hx w hw
  have hx01 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans hδ1⟩
  let y := x^q*Real.log x
  let A := (x:ℂ)*∑ i ∈ Finset.range (M+1), (x:ℂ)^i*
    ((u i:ℂ)*rhExpPowerKernel (i:ℝ) x w+(y:ℂ)*((v i:ℂ)*rhExpPowerKernel (q+i:ℝ) x w))
  let P := ∑ k ∈ Finset.range (M+1), (x:ℂ)^(k+1)*
    (rhExpMassOrdinaryCoeff u k w+(y:ℂ)*rhExpMassFractionalCoeff (q:ℝ) v k w)
  let L := (x:ℂ)^(q+1)*∑ i ∈ Finset.range (M+1), (x:ℂ)^i*((v i:ℂ)*rhExpLogKernel (q+i:ℝ) x w)
  let Q := ∑ k ∈ Finset.range (M+1), (x:ℂ)^(k+1)*rhExpMassLogCorrectionCoeff q v k w
  have hAP : ‖A-P‖ ≤ D*x^(M+2)*(1+|y|) := hPoly x hx01 w hw y
  have hLQ : ‖L-Q‖ ≤ E*x^(M+2) := hLog x hx01 w hw
  obtain ⟨hIP,hNorm⟩ := rhExpMassLogPolynomial_normalized q hx.1 u v M w
  have hCont : ContinuousOn (fun t : ℝ => m (x*t)) (Icc 0 1) :=
    hm.comp (by fun_prop) (fun t ht =>
      ⟨mul_nonneg hx.1.le ht.1,(mul_le_of_le_one_right hx.1.le ht.2).trans hx.2⟩)
  have hIM : IntervalIntegrable
      (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)*m (x*t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (by fun_prop : ContinuousOn (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)) (Icc 0 1)).mul hCont
  have hEqPhys : (x:ℂ)*(∫ t in (0:ℝ)..1,
      Complex.exp (((x*t:ℝ):ℂ)*w)*rhExpMassLogPolynomial q u v M (x*t)) = A+L := by
    rw [hNorm,mul_add]
    dsimp [A,L,y]
    rw [pow_succ]
    ring
  have hMassBound : ‖(∫ t in (0:ℝ)..x, Complex.exp ((t:ℂ)*w)*m t)-(A+L)‖ ≤
      C*x^(M+2)*(1+|y|) := by
    have h := hBound x hx w hw
    have he : (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)*
        (m (x*t)-rhExpMassLogPolynomial q u v M (x*t))) =
      (fun t : ℝ => Complex.exp (((x*t:ℝ):ℂ)*w)*m (x*t)-
        Complex.exp (((x*t:ℝ):ℂ)*w)*rhExpMassLogPolynomial q u v M (x*t)) := by ext; ring
    rw [he,intervalIntegral.integral_sub hIM hIP,mul_sub,hEqPhys,rhExpIntegral_scaling m x w] at h
    simpa only [rhOriginSeriesScale,↓reduceIte,Real.rpow_natCast,
      show M+1+1=M+2 by omega,y] using h
  have hOutput : (∑ k ∈ Finset.range (M+1), (x:ℂ)^(k+1)*
          (rhExpMassLogOrdinaryCoeff q u v k w+
            (x^q*Real.log x:ℝ)*rhExpMassFractionalCoeff (q:ℝ) v k w)) = P+Q := by
    dsimp [P,Q,rhExpMassLogOrdinaryCoeff,y]
    simp only [mul_add,Finset.sum_add_distrib]
    abel
  rw [hOutput]
  have hJoin : ‖(A+L)-(P+Q)‖ ≤ D*x^(M+2)*(1+|y|)+E*x^(M+2) := by
    rw [show (A+L)-(P+Q)=(A-P)+(L-Q) by ring]
    exact (norm_add_le _ _).trans (add_le_add hAP hLQ)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A+L) _).trans
    ((add_le_add hMassBound hJoin).trans ?_)
  change C*x^(M+2)*(1+|y|)+(D*x^(M+2)*(1+|y|)+E*x^(M+2)) ≤ _
  have h := mul_nonneg (mul_nonneg hE (pow_nonneg hx.1.le (M+2))) (abs_nonneg y)
  nlinarith only [h]

/-- Uniform exponential-integral transport of an actual real mass expansion.
In the logarithmic case its positive order is an integer. Both continuous
coefficient sequences are selected once, before all truncation orders. -/
theorem exists_rhExpIntegral_mass_series {p δ : ℝ} (hp : 0 < p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (logCase : Bool)
    (hNat : logCase = true → ∃ q : ℕ, p=(q:ℝ))
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 δ)) (u v : ℕ → ℝ)
    (hMass : ∀ M : ℕ, ∃ K ≥ (0:ℝ), ∀ x ∈ Ioc (0:ℝ) δ,
      |m x-∑ i ∈ Finset.range (M+1),
        (u i*x^i+v i*x^i*rhOriginSeriesScale p logCase x)| ≤
          K*x^(M+1)*(1+|rhOriginSeriesScale p logCase x|)) (B : ℝ) :
    ∃ c d : ℕ → ℂ → ℂ, (∀ k, Continuous (c k)) ∧ (∀ k, Continuous (d k)) ∧
      ∀ M : ℕ, ∃ K ≥ (0:ℝ), ∀ x ∈ Ioc (0:ℝ) δ, ∀ w : ℂ, ‖w‖ ≤ B →
        ‖(∫ t in (0:ℝ)..x, Complex.exp ((t:ℂ)*w)*(m t:ℂ)) -
          ∑ k ∈ Finset.range (M+1), (x:ℂ)^(k+1)*
            (c k w+(rhOriginSeriesScale p logCase x:ℂ)*d k w)‖ ≤
          K*x^(M+2)*(1+|rhOriginSeriesScale p logCase x|) := by
  have hmC : ContinuousOn (fun t => (m t:ℂ)) (Icc 0 δ) :=
    Complex.continuous_ofReal.comp_continuousOn hm
  cases logCase
  · have hMC : ∀ M : ℕ, ∃ K ≥ (0:ℝ), ∀ x ∈ Ioc (0:ℝ) δ,
        ‖(m x:ℂ)-rhExpMassPolynomial p u v M x‖ ≤ K*x^(M+1)*(1+x^p) := by
      intro M
      obtain ⟨K,hK,h⟩ := hMass M
      refine ⟨K,hK,?_⟩
      intro x hx
      have hPoly : rhExpMassPolynomial p u v M x =
          ((∑ i ∈ Finset.range (M+1), (u i*x^i+v i*x^i*x^p):ℝ):ℂ) := by
        simp only [rhExpMassPolynomial,Complex.ofReal_sum,Complex.ofReal_add,
          Complex.ofReal_mul,Complex.ofReal_pow]
      rw [hPoly,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      simpa only [rhOriginSeriesScale,Bool.false_eq_true,↓reduceIte,mul_one,
        abs_of_nonneg (Real.rpow_nonneg hx.1.le p)] using h x hx
    refine ⟨rhExpMassOrdinaryCoeff u,rhExpMassFractionalCoeff p v,
      continuous_rhExpMassOrdinaryCoeff u,continuous_rhExpMassFractionalCoeff p v,?_⟩
    intro M
    obtain ⟨K,hK,h⟩ := rhExpIntegral_mass_series hp hδ hδ1 hmC u v hMC B M
    refine ⟨K,hK,?_⟩
    intro x hx w hw
    simpa only [rhOriginSeriesScale,Bool.false_eq_true,↓reduceIte,mul_one,
      abs_of_nonneg (Real.rpow_nonneg hx.1.le p)] using h x hx w hw
  · obtain ⟨q,hpEq⟩ := hNat rfl
    subst p
    have hq : 0 < q := Nat.cast_pos.mp hp
    have hMC : ∀ M : ℕ, ∃ K ≥ (0:ℝ), ∀ x ∈ Ioc (0:ℝ) δ,
        ‖(m x:ℂ)-rhExpMassLogPolynomial q u v M x‖ ≤ K*x^(M+1)*(1+|x^q*Real.log x|) := by
      intro M
      obtain ⟨K,hK,h⟩ := hMass M
      refine ⟨K,hK,?_⟩
      intro x hx
      have hPoly : rhExpMassLogPolynomial q u v M x =
          ((∑ i ∈ Finset.range (M+1), (u i*x^i+v i*x^i*(x^q*Real.log x)):ℝ):ℂ) := by
        simp only [rhExpMassLogPolynomial,Complex.ofReal_sum,Complex.ofReal_add,
          Complex.ofReal_mul,Complex.ofReal_pow]
      rw [hPoly,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      simpa only [rhOriginSeriesScale,↓reduceIte,Real.rpow_natCast] using h x hx
    refine ⟨rhExpMassLogOrdinaryCoeff q u v,rhExpMassFractionalCoeff (q:ℝ) v,
      continuous_rhExpMassLogOrdinaryCoeff q u v,continuous_rhExpMassFractionalCoeff (q:ℝ) v,?_⟩
    intro M
    obtain ⟨K,hK,h⟩ := rhExpIntegral_logmass_series hq hδ hδ1 hmC u v hMC B M
    refine ⟨K,hK,?_⟩
    intro x hx w hw
    simpa only [rhOriginSeriesScale,↓reduceIte,Real.rpow_natCast] using h x hx w hw

end PainleveOrthogonalSymplectic
