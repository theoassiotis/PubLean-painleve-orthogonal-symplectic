module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The Mellin identity for Laplace transforms used in Lemma 6.2. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The real Laplace transform of a real random variable. -/
def laplace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    (z : ℝ) : ℝ :=
  ∫ ω, Real.exp (-z * Y ω) ∂μ

private theorem mem_interior_integrableExpSet_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω) {z : ℝ} (hz : 0 < z) :
    z ∈ interior (integrableExpSet (fun ω => -Y ω) μ) := by
  apply interior_maximal _ isOpen_Ioi (show z ∈ Ioi (0 : ℝ) from hz)
  intro t ht
  refine (integrable_const (1 : ℝ)).mono'
    (Real.continuous_exp.measurable.comp (hY.neg.const_mul t)).aestronglyMeasurable ?_
  filter_upwards [hY₀] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le (neg_nonpos.mpr hω)

/-- At positive time the derivatives of a Laplace transform are signed tilted moments.
The random variable need only be nonnegative almost surely. -/
theorem iteratedDeriv_laplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (n : ℕ) {z : ℝ} (hz : 0 < z) :
    iteratedDeriv n (laplace μ Y) z =
      (-1 : ℝ) ^ n * ∫ ω, Y ω ^ n * Real.exp (-z * Y ω) ∂μ := by
  have hmgf : laplace μ Y = mgf (fun ω => -Y ω) μ := by
    funext t
    simp only [laplace, mgf, neg_mul, mul_neg]
  rw [hmgf, iteratedDeriv_mgf (mem_interior_integrableExpSet_neg hY hY₀ hz),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [neg_pow, mul_neg, neg_mul, mul_assoc]

/-- The scaled Gamma integral underlying equation (177). -/
theorem mellin_exp_mul_pow {y : ℝ} (hy : 0 < y) {h : ℂ} (n : ℕ)
    (hn : h.re < n) :
    (∫ z : ℝ in Ioi 0, (z : ℂ) ^ ((n : ℂ) - h - 1) *
      ((y ^ n * Real.exp (-z * y) : ℝ) : ℂ)) =
      Complex.Gamma ((n : ℂ) - h) * (y : ℂ) ^ h := by
  let α : ℂ := (n : ℂ) - h
  have hα : 0 < α.re := by
    simpa [α, Complex.sub_re] using sub_pos.mpr hn
  calc
    _ = (y : ℂ) ^ n * (∫ z : ℝ in Ioi 0, (z : ℂ) ^ (α - 1) *
        Complex.exp (-(y * z))) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z _
      simp only [α, Complex.ofReal_mul, Complex.ofReal_pow, neg_mul,
        Complex.ofReal_exp, Complex.ofReal_neg, mul_comm z y]
      ring
    _ = _ := by
      rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hα hy,
        one_div, Complex.inv_cpow_ofReal_nonneg hy.le, ← Complex.cpow_neg,
        ← Complex.cpow_natCast]
      have he : (n : ℂ) + -α = h := by dsimp [α]; ring
      calc
        _ = Complex.Gamma α * ((y : ℂ) ^ (n : ℂ) * (y : ℂ) ^ (-α)) := by ring
        _ = _ := by rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), he]

/-- Complex powers taken using the real logarithm on the positive half-line. -/
def positiveCpow (x : ℝ) (h : ℂ) : ℂ :=
  if 0 < x then Complex.exp ((Real.log x : ℂ) * h) else if h = 0 then 1 else 0

theorem positiveCpow_eq_cpow {x : ℝ} (hx : 0 < x) (h : ℂ) :
    positiveCpow x h = (x : ℂ) ^ h := by
  rw [positiveCpow, ite_eq_left hx, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]

theorem measurable_positiveCpow (h : ℂ) : Measurable (fun x => positiveCpow x h) := by
  unfold positiveCpow
  apply Measurable.ite measurableSet_Ioi
  · exact Complex.continuous_exp.measurable.comp <|
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul_const h
  · exact measurable_const

theorem norm_positiveCpow {x : ℝ} (hx : 0 < x) (h : ℂ) :
    ‖positiveCpow x h‖ = x ^ h.re := by
  rw [positiveCpow_eq_cpow hx, Complex.norm_cpow_eq_rpow_re_of_pos hx]

private theorem integrable_tiltedPow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (n : ℕ) {z : ℝ} (hz : 0 < z) :
    Integrable (fun ω => Y ω ^ n * Real.exp (-z * Y ω)) μ := by
  have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (mem_interior_integrableExpSet_neg hY hY₀ hz) n
  have hs : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  refine (h.const_mul ((-1 : ℝ) ^ n)).congr ?_
  filter_upwards with ω
  rw [neg_pow (Y ω) n]
  simp only [mul_neg, neg_mul]
  calc
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Y ω ^ n * Real.exp (-(z * Y ω))) := by ring
    _ = _ := by rw [hs, one_mul]

/-- The integral in the Laplace-transform moment identity, including its Gamma factor. -/
def laplaceMoment (L : ℝ → ℝ) (h : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n / Complex.Gamma ((n : ℂ) - h) *
    ∫ z : ℝ in Ioi 0, positiveCpow z ((n : ℂ) - h - 1) * ((iteratedDeriv n L z : ℝ) : ℂ)

/-- Lemma 6.2. The hypothesis is the absolute-integrability condition in the paper. -/
theorem laplace_moment_identity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY₀ : ∀ᵐ ω ∂μ, 0 < Y ω) (h : ℂ) (n : ℕ) (hn : h.re < n)
    (hAbs : IntegrableOn (fun z : ℝ => Real.rpow z ((n : ℝ) - h.re - 1) *
      |iteratedDeriv n (laplace μ Y) z|) (Ioi 0)) :
    Integrable (fun ω => positiveCpow (Y ω) h) μ ∧
    IntegrableOn (fun z : ℝ => positiveCpow z ((n : ℂ) - h - 1) *
      ((iteratedDeriv n (laplace μ Y) z : ℝ) : ℂ)) (Ioi 0) ∧
    (∫ ω, positiveCpow (Y ω) h ∂μ) = laplaceMoment (laplace μ Y) h n := by
  let α : ℂ := (n : ℂ) - h
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let k (ω : Ω) (z : ℝ) := Y ω ^ n * Real.exp (-z * Y ω)
  let f (p : Ω × ℝ) := positiveCpow p.2 (α - 1) * (k p.1 p.2 : ℂ)
  have hα : 0 < α.re := by simpa [α, Complex.sub_re] using sub_pos.mpr hn
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hα
  have hYnonneg : ∀ᵐ ω ∂μ, 0 ≤ Y ω := hY₀.mono fun _ hω => hω.le
  have hf : Measurable f := by
    apply ((measurable_positiveCpow _).comp measurable_snd).mul
    apply Complex.continuous_ofReal.measurable.comp
    exact ((hY.comp measurable_fst).pow_const n).mul <|
      Real.continuous_exp.measurable.comp (measurable_snd.neg.mul (hY.comp measurable_fst))
  have hpos : ∀ᵐ z ∂ν, 0 < z := ae_restrict_mem measurableSet_Ioi
  have hk (z : ℝ) : ∀ᵐ ω ∂μ, 0 ≤ k ω z := by
    filter_upwards [hYnonneg] with ω hω
    exact mul_nonneg (pow_nonneg hω _) (Real.exp_nonneg _)
  have hfprod : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hpos] with z hz
      exact ((integrable_tiltedPow hY hYnonneg n hz).ofReal (𝕜 := ℂ)).const_mul (positiveCpow z (α - 1))
    · refine hAbs.congr ?_
      filter_upwards [hpos] with z hz
      have hnorm : ‖positiveCpow z (α - 1)‖ = Real.rpow z ((n : ℝ) - h.re - 1) := by
        rw [norm_positiveCpow hz]
        simp [α, Complex.sub_re]
      have hsign : |iteratedDeriv n (laplace μ Y) z| = ∫ ω, k ω z ∂μ := by
        rw [iteratedDeriv_laplace hY hYnonneg n hz, abs_mul,
          abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact abs_of_nonneg (integral_nonneg_of_ae (hk z))
      rw [hnorm.symm, hsign, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hk z] with ω hω
      rw [show f (ω, z) = positiveCpow z (α - 1) * (k ω z : ℂ) from rfl,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hω]
  have hinner : (fun ω => ∫ z, f (ω, z) ∂ν) =ᵐ[μ]
      (fun ω => Complex.Gamma α * positiveCpow (Y ω) h) := by
    filter_upwards [hY₀] with ω hω
    calc
      _ = ∫ z : ℝ in Ioi 0, (z : ℂ) ^ (α - 1) * (k ω z : ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro z hz
        exact congrArg (· * (k ω z : ℂ)) (positiveCpow_eq_cpow hz (α - 1))
      _ = _ := by
        rw [positiveCpow_eq_cpow hω]
        exact mellin_exp_mul_pow hω n hn
  have houter : (fun z => ∫ ω, f (ω, z) ∂μ) =ᵐ[ν]
      (fun z => (-1 : ℂ) ^ n * (positiveCpow z (α - 1) *
        ((iteratedDeriv n (laplace μ Y) z : ℝ) : ℂ))) := by
    filter_upwards [hpos] with z hz
    have hs : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    simp only [f, integral_const_mul, integral_complex_ofReal,
      iteratedDeriv_laplace hY hYnonneg n hz, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
    calc
      _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          (positiveCpow z (α - 1) * (∫ ω, k ω z ∂μ : ℝ)) := by rw [hs, one_mul]
      _ = _ := by ring
  have hI := hfprod.integral_prod_left.congr hinner
  have hO := hfprod.integral_prod_right.congr houter
  have hsign : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hΓ) _).mp hI,
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hsign) _).mp hO, ?_⟩
  have hswap := integral_integral_swap (f := fun ω z => f (ω, z)) hfprod
  rw [integral_congr_ae hinner, integral_congr_ae houter] at hswap
  simp only [integral_const_mul] at hswap
  unfold laplaceMoment
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hΓ).mpr (by simpa only [mul_comm] using hswap)

end

end PainleveOrthogonalSymplectic
