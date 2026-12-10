module

public import PainleveOrthogonalSymplectic.ModifiedBessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-! Beta moments and the classical Poisson representation of modified Bessel I. -/

open MeasureTheory Set Filter
open scoped Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The real beta-integral kernel. -/
def poissonBetaKernel (u v s : ℝ) : ℝ := s ^ (u - 1) * (1 - s) ^ (v - 1)

private theorem poissonBetaKernel_complex (u v : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (s : ℂ) ^ ((u : ℂ) - 1) * (1 - (s : ℂ)) ^ ((v : ℂ) - 1) =
      (poissonBetaKernel u v s : ℂ) := by
  have hu : (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hv : (v : ℂ) - 1 = ((v - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hs' : 1 - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; rfl
  rw [hu, hv, hs', ← Complex.ofReal_cpow hs.1,
    ← Complex.ofReal_cpow (sub_nonneg.mpr hs.2), ← Complex.ofReal_mul]
  rfl

theorem intervalIntegrable_poissonBetaKernel {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (poissonBetaKernel u v) volume 0 1 := by
  have h := Complex.betaIntegral_convergent (u := (u : ℂ)) (v := (v : ℂ))
    (by simpa using hu) (by simpa using hv)
  refine IntervalIntegrable.congr ?_ h.norm
  intro s hs
  rw [uIoc_of_le zero_le_one] at hs
  change ‖(s : ℂ) ^ ((u : ℂ) - 1) * (1 - (s : ℂ)) ^ ((v : ℂ) - 1)‖ = _
  rw [poissonBetaKernel_complex u v ⟨hs.1.le, hs.2⟩, Complex.norm_real,
    Real.norm_of_nonneg]
  exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)

theorem betaIntegral_eq_poissonBetaKernel (u v : ℝ) :
    Complex.betaIntegral (u : ℂ) (v : ℂ) =
      Complex.ofReal (∫ s in (0 : ℝ)..1, poissonBetaKernel u v s) := by
  change (∫ s in (0 : ℝ)..1, (s : ℂ) ^ ((u : ℂ) - 1) *
    (1 - (s : ℂ)) ^ ((v : ℂ) - 1)) = _
  calc
    _ = ∫ s in (0 : ℝ)..1, (poissonBetaKernel u v s : ℂ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      exact poissonBetaKernel_complex u v hs
    _ = _ := intervalIntegral.integral_ofReal

/-- The exact beta/Gamma value needed for each even moment. -/
theorem poissonBetaKernel_integral_gamma {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Complex.ofReal (∫ s in (0 : ℝ)..1, poissonBetaKernel u v s) =
      Complex.Gamma (u : ℂ) * Complex.Gamma (v : ℂ) / Complex.Gamma ((u : ℂ) + v) := by
  rw [← betaIntegral_eq_poissonBetaKernel]
  apply (eq_div_iff (Complex.Gamma_ne_zero_of_re_pos (by simpa using add_pos hu hv))).mpr
  rw [mul_comm]
  exact (Complex.Gamma_mul_Gamma_eq_betaIntegral (by simpa using hu) (by simpa using hv)).symm

private theorem poisson_square_kernel {ν : ℝ} (n : ℕ) {s : ℝ} (hs : 0 < s) :
    poissonBetaKernel ((n : ℝ) + 1 / 2) (ν + 1 / 2) (s ^ 2) * (2 * s) =
      2 * (s ^ (2 * n) * (1 - s ^ 2) ^ (ν - 1 / 2)) := by
  have hpow : (s ^ 2) ^ ((n : ℝ) - 1 / 2) * s = s ^ (2 * n) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
    nth_rw 2 [← Real.rpow_one s]
    rw [← Real.rpow_add hs]
    have he : (2 : ℝ) * ((n : ℝ) - 1 / 2) + 1 = ((2 * n : ℕ) : ℝ) := by
      push_cast
      ring
    norm_num only [Nat.cast_ofNat]
    rw [he, Real.rpow_natCast]
  have he₁ : (n : ℝ) + 1 / 2 - 1 = (n : ℝ) - 1 / 2 := by ring
  have he₂ : ν + 1 / 2 - 1 = ν - 1 / 2 := by ring
  unfold poissonBetaKernel
  rw [he₁, he₂]
  calc
    _ = 2 * ((s ^ 2) ^ ((n : ℝ) - 1 / 2) * s) * (1 - s ^ 2) ^ (ν - 1 / 2) := by ring
    _ = _ := by rw [hpow]; ring

/-- Squaring the positive half of the Poisson contour gives the beta integral,
including all endpoint-singular cases in the admissible range. -/
theorem poisson_even_moment_half (ν : ℝ) (n : ℕ) :
    2 * (∫ s in (0 : ℝ)..1, s ^ (2 * n) * (1 - s ^ 2) ^ (ν - 1 / 2)) =
      ∫ y in (0 : ℝ)..1, poissonBetaKernel ((n : ℝ) + 1 / 2) (ν + 1 / 2) y := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun s : ℝ => s ^ 2) (f' := fun s : ℝ => 2 * s)
    (g := poissonBetaKernel ((n : ℝ) + 1 / 2) (ν + 1 / 2))
    (a := 0) (b := 1) (by fun_prop)
    (fun s _ => by simpa using (hasDerivAt_pow 2 s))
    (fun s hs => by
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
      have hs₀ : 0 < s := hs.1
      positivity)
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), one_pow, Function.comp_def] at h
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_congr_ae ?_).trans h
  filter_upwards [] with s hs
  rw [uIoc_of_le zero_le_one] at hs
  exact (poisson_square_kernel n hs.1).symm

theorem intervalIntegrable_poisson_even_moment {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (n : ℕ) :
    IntervalIntegrable (fun s : ℝ => s ^ (2 * n) * (1 - s ^ 2) ^ (ν - 1 / 2)) volume (-1) 1 := by
  let f : ℝ → ℝ := fun s => s ^ (2 * n) * (1 - s ^ 2) ^ (ν - 1 / 2)
  have heven (s : ℝ) : f (-s) = f s := by simp [f, pow_mul]
  have hbeta := intervalIntegrable_poissonBetaKernel
    (u := (n : ℝ) + 1 / 2) (v := ν + 1 / 2) (by positivity) (by linarith)
  have hsub := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (f := fun s : ℝ => s ^ 2) (f' := fun s : ℝ => 2 * s)
    (g := poissonBetaKernel ((n : ℝ) + 1 / 2) (ν + 1 / 2))
    (a := 0) (b := 1) (by fun_prop)
    (fun s _ => by simpa using (hasDerivAt_pow 2 s))
    (fun s hs => by
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
      have hs₀ : 0 < s := hs.1
      positivity)).mpr
    (by simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), one_pow] using hbeta)
  have htwo : IntervalIntegrable (fun s : ℝ => 2 * f s) volume 0 1 := by
    refine IntervalIntegrable.congr ?_ hsub
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    change poissonBetaKernel _ _ (s ^ 2) * (2 * s) = 2 * f s
    exact poisson_square_kernel n hs.1
  have hpos : IntervalIntegrable f volume 0 1 := by
    convert htwo.const_mul (1 / 2 : ℝ) using 1
    funext s
    ring
  have hneg : IntervalIntegrable f volume (-1) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa only [heven, neg_neg, neg_zero] using hpos.symm
  exact hneg.trans hpos

/-- Every even Poisson moment, with its exact beta value. -/
theorem poisson_even_moment_beta {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (n : ℕ) :
    (∫ s in (-1 : ℝ)..1, s ^ (2 * n) * (1 - s ^ 2) ^ (ν - 1 / 2)) =
      ∫ y in (0 : ℝ)..1, poissonBetaKernel ((n : ℝ) + 1 / 2) (ν + 1 / 2) y := by
  let f : ℝ → ℝ := fun s => s ^ (2 * n) * (1 - s ^ 2) ^ (ν - 1 / 2)
  have heven (s : ℝ) : f (-s) = f s := by simp [f, pow_mul]
  have hI := intervalIntegrable_poisson_even_moment hν n
  have hneg : IntervalIntegrable f volume (-1) 0 := hI.mono_set (by
    intro x hx
    norm_num at hx ⊢
    exact ⟨hx.1, hx.2.trans zero_le_one⟩)
  have hpos : IntervalIntegrable f volume 0 1 := hI.mono_set (by
    intro x hx
    norm_num at hx ⊢
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩)
  have he := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := 1)
  simp only [heven, neg_zero] at he
  change (∫ s in (-1 : ℝ)..1, f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hneg hpos, ← he]
  exact (two_mul _).symm.trans (poisson_even_moment_half ν n)

/-- Gamma evaluation of the even moments used in the exponential expansion. -/
theorem poisson_even_moment_gamma {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (n : ℕ) :
    Complex.ofReal (∫ s in (-1 : ℝ)..1, s ^ (2 * n) * (1 - s ^ 2) ^ (ν - 1 / 2)) =
      Complex.Gamma ((n : ℂ) + 1 / 2) * Complex.Gamma ((ν : ℂ) + 1 / 2) /
        Complex.Gamma ((n : ℂ) + ν + 1) := by
  rw [poisson_even_moment_beta hν n, poissonBetaKernel_integral_gamma (by positivity) (by linarith)]
  congr 2 <;> push_cast <;> ring

/-- Every odd Poisson moment vanishes by reflection symmetry. -/
theorem poisson_odd_moment (ν : ℝ) (n : ℕ) :
    (∫ s in (-1 : ℝ)..1, s ^ (2 * n + 1) * (1 - s ^ 2) ^ (ν - 1 / 2)) = 0 := by
  let f : ℝ → ℝ := fun s => s ^ (2 * n + 1) * (1 - s ^ 2) ^ (ν - 1 / 2)
  have hodd (s : ℝ) : f (-s) = -f s := by simp [f, pow_add, pow_mul]
  have h := intervalIntegral.integral_comp_neg (f := f) (a := -1) (b := 1)
  simp only [hodd, neg_neg, intervalIntegral.integral_neg] at h
  change (∫ s in (-1 : ℝ)..1, f s) = 0
  linarith

/-- Half-integer Gamma normalization in the exact form used by the Poisson series. -/
theorem poisson_gamma_half_factorial (n : ℕ) :
    Complex.Gamma ((n : ℂ) + 1 / 2) / ((2 * n).factorial : ℂ) =
      (Real.sqrt Real.pi : ℂ) / ((4 : ℂ) ^ n * n.factorial) := by
  have h := Complex.Gamma_mul_Gamma_add_half ((n : ℂ) + 1 / 2)
  have ha : (n : ℂ) + 1 / 2 + 1 / 2 = (n : ℂ) + 1 := by ring
  have hb : 2 * ((n : ℂ) + 1 / 2) = ((2 * n : ℕ) : ℂ) + 1 := by push_cast; ring
  have he : 1 - 2 * ((n : ℂ) + 1 / 2) = -((2 * n : ℕ) : ℂ) := by push_cast; ring
  have hp : (2 : ℂ) ^ (1 - 2 * ((n : ℂ) + 1 / 2)) = ((4 : ℂ) ^ n)⁻¹ := by
    rw [he, Complex.cpow_neg, Complex.cpow_natCast, pow_mul]
    norm_num
  rw [ha, hp, hb, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial] at h
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn₂ : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfour : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (div_eq_div_iff hn₂ (mul_ne_zero hfour hn)).mpr
  calc
    _ = (Complex.Gamma ((n : ℂ) + 1 / 2) * n.factorial) * (4 : ℂ) ^ n := by ring
    _ = _ := by rw [h]; field_simp

/-- The normalized beta coefficient is exactly the regularized Bessel coefficient. -/
theorem poisson_beta_even_coefficient {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (n : ℕ) :
    Complex.betaIntegral ((n : ℂ) + 1 / 2) ((ν : ℂ) + 1 / 2) /
        ((2 * n).factorial : ℂ) =
      (Real.sqrt Real.pi : ℂ) * Complex.Gamma ((ν : ℂ) + 1 / 2) /
        ((4 : ℂ) ^ n * n.factorial * Complex.Gamma ((n : ℂ) + ν + 1)) := by
  have hpos : 0 < (((n : ℂ) + ν + 1) : ℂ).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re, Complex.one_re]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hb : Complex.betaIntegral ((n : ℂ) + 1 / 2) ((ν : ℂ) + 1 / 2) =
      Complex.Gamma ((n : ℂ) + 1 / 2) * Complex.Gamma ((ν : ℂ) + 1 / 2) /
        Complex.Gamma ((n : ℂ) + ν + 1) := by
    apply (eq_div_iff (Complex.Gamma_ne_zero_of_re_pos hpos)).mpr
    have h := Complex.Gamma_mul_Gamma_eq_betaIntegral
      (s := (n : ℂ) + 1 / 2) (t := (ν : ℂ) + 1 / 2)
      (by simp; positivity) (by simp; linarith)
    have he : (n : ℂ) + 1 / 2 + ((ν : ℂ) + 1 / 2) = (n : ℂ) + ν + 1 := by ring
    rw [he] at h
    simpa only [mul_comm] using h.symm
  rw [hb]
  calc
    _ = (Complex.Gamma ((n : ℂ) + 1 / 2) / ((2 * n).factorial : ℂ)) *
        Complex.Gamma ((ν : ℂ) + 1 / 2) / Complex.Gamma ((n : ℂ) + ν + 1) := by ring
    _ = _ := by rw [poisson_gamma_half_factorial]; ring

/-- The integrable Poisson weight on the whole symmetric interval. -/
def besselIPoissonWeight (ν s : ℝ) : ℝ := (1 - s ^ 2) ^ (ν - 1 / 2)

theorem intervalIntegrable_besselIPoissonWeight {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) :
    IntervalIntegrable (besselIPoissonWeight ν) volume (-1) 1 := by
  change IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (ν - 1 / 2)) volume (-1) 1
  simpa only [mul_zero, pow_zero, one_mul] using intervalIntegrable_poisson_even_moment hν 0

private theorem poissonWeight_nonneg (ν : ℝ) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    0 ≤ besselIPoissonWeight ν s := by
  apply Real.rpow_nonneg
  nlinarith [hs.1, hs.2]

/-- Absolute dominated summation of the even exponential series against the
Poisson weight. The majorant sums to `cosh ‖z‖` times the integrable weight. -/
theorem hasSum_poisson_cosh_integral {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (z : ℂ) :
    HasSum (fun n : ℕ => z ^ (2 * n) / ((2 * n).factorial : ℂ) *
      Complex.ofReal (∫ s in (-1 : ℝ)..1, s ^ (2 * n) * besselIPoissonWeight ν s))
      (∫ s in (-1 : ℝ)..1, Complex.cosh (z * s) * (besselIPoissonWeight ν s : ℂ)) := by
  let F (n : ℕ) (s : ℝ) : ℂ := z ^ (2 * n) / ((2 * n).factorial : ℂ) *
    ((s ^ (2 * n) * besselIPoissonWeight ν s : ℝ) : ℂ)
  let B (n : ℕ) (s : ℝ) : ℝ := ‖z‖ ^ (2 * n) / ((2 * n).factorial : ℝ) * besselIPoissonWeight ν s
  have hW := intervalIntegrable_besselIPoissonWeight hν
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (-1 : ℝ)) (b := 1) (μ := volume) (F := F)
    (f := fun s => Complex.cosh (z * s) * (besselIPoissonWeight ν s : ℂ)) B
    (fun n => by
      have hw : Measurable (besselIPoissonWeight ν) := by unfold besselIPoissonWeight; fun_prop
      exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        ((measurable_id.pow_const _).mul hw))).aestronglyMeasurable)
    (fun n => ae_of_all _ fun s hs => by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      have hW₀ := poissonWeight_nonneg ν ⟨hs.1.le, hs.2⟩
      have hp₀ : 0 ≤ s ^ (2 * n) := by rw [pow_mul]; positivity
      have hp₁ : s ^ (2 * n) ≤ 1 := by
        rw [pow_mul]
        exact pow_le_one₀ (sq_nonneg s) (by nlinarith [hs.1, hs.2])
      dsimp only [F, B]
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hp₀ hW₀)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp₁ hW₀)
        (div_nonneg (pow_nonneg (norm_nonneg z) (2 * n)) (Nat.cast_nonneg (2 * n).factorial)))
    (ae_of_all _ fun s _ => (Real.hasSum_cosh ‖z‖).summable.mul_right _)
    (by
      have heq : (fun s => ∑' n, B n s) = fun s => Real.cosh ‖z‖ * besselIPoissonWeight ν s := by
        funext s
        exact ((Real.hasSum_cosh ‖z‖).mul_right _).tsum_eq
      rw [heq]
      exact hW.const_mul _)
    (ae_of_all _ fun s _ => by
      have h := (Complex.hasSum_cosh (z * (s : ℂ))).mul_right (besselIPoissonWeight ν s : ℂ)
      convert h using 1
      funext n
      simp only [F, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
      ring)
  convert hsum using 1
  funext n
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

theorem poisson_cosh_integral_eq_regular {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (z : ℂ) :
    (∫ s in (-1 : ℝ)..1, Complex.cosh (z * s) * (besselIPoissonWeight ν s : ℂ)) =
      (Real.sqrt Real.pi : ℂ) * Complex.Gamma ((ν : ℂ) + 1 / 2) *
        besselIRegular ((ν : ℂ) + 1) ((z / 2) ^ 2) := by
  rw [← (hasSum_poisson_cosh_integral hν z).tsum_eq, besselIRegular_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hm : Complex.ofReal (∫ s in (-1 : ℝ)..1, s ^ (2 * n) * besselIPoissonWeight ν s) =
      Complex.betaIntegral ((n : ℂ) + 1 / 2) ((ν : ℂ) + 1 / 2) := by
    change Complex.ofReal (∫ s in (-1 : ℝ)..1, s ^ (2 * n) * (1 - s ^ 2) ^ (ν - 1 / 2)) = _
    rw [poisson_even_moment_beta hν n]
    have h := betaIntegral_eq_poissonBetaKernel ((n : ℝ) + 1 / 2) (ν + 1 / 2)
    push_cast at h
    exact h.symm
  rw [hm]
  have hp : ((z / 2) ^ 2) ^ n = z ^ (2 * n) / (4 : ℂ) ^ n := by
    calc
      _ = (z ^ 2 / 4) ^ n := by congr 1; ring
      _ = (z ^ 2) ^ n / (4 : ℂ) ^ n := div_pow _ _ _
      _ = _ := by rw [pow_mul]
  have hg : (ν : ℂ) + 1 + n = (n : ℂ) + ν + 1 := by ring
  rw [hp, hg]
  calc
    _ = z ^ (2 * n) * (Complex.betaIntegral ((n : ℂ) + 1 / 2) ((ν : ℂ) + 1 / 2) /
        ((2 * n).factorial : ℂ)) := by ring
    _ = _ := by rw [poisson_beta_even_coefficient hν n]; ring

theorem intervalIntegrable_besselIPoisson {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (z : ℂ) :
    IntervalIntegrable (fun s : ℝ => Complex.exp (z * s) * (besselIPoissonWeight ν s : ℂ))
      volume (-1) 1 := by
  have h := intervalIntegrable_besselIPoissonWeight hν
  have hc : IntervalIntegrable (fun s => (besselIPoissonWeight ν s : ℂ)) volume (-1) 1 :=
    ⟨h.1.ofReal, h.2.ofReal⟩
  exact hc.continuousOn_mul (by fun_prop)

/-- Reflection removes the odd exponential part from the Poisson integral. -/
theorem poisson_exp_integral_eq_cosh {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (z : ℂ) :
    (∫ s in (-1 : ℝ)..1, Complex.exp (z * s) * (besselIPoissonWeight ν s : ℂ)) =
      ∫ s in (-1 : ℝ)..1, Complex.cosh (z * s) * (besselIPoissonWeight ν s : ℂ) := by
  have hp := intervalIntegrable_besselIPoisson hν z
  have hn := intervalIntegrable_besselIPoisson hν (-z)
  have he := intervalIntegral.integral_comp_neg
    (f := fun s : ℝ => Complex.exp (z * s) * (besselIPoissonWeight ν s : ℂ))
    (a := -1) (b := 1)
  have heq : (∫ s in (-1 : ℝ)..1, Complex.exp ((-z) * s) * (besselIPoissonWeight ν s : ℂ)) =
      ∫ s in (-1 : ℝ)..1, Complex.exp (z * s) * (besselIPoissonWeight ν s : ℂ) := by
    simpa only [neg_neg, besselIPoissonWeight, neg_sq, Complex.ofReal_neg, mul_neg, neg_mul] using he
  have hi : (∫ s in (-1 : ℝ)..1, Complex.cosh (z * s) * (besselIPoissonWeight ν s : ℂ)) =
      ((∫ s in (-1 : ℝ)..1, Complex.exp (z * s) * (besselIPoissonWeight ν s : ℂ)) +
        (∫ s in (-1 : ℝ)..1, Complex.exp ((-z) * s) * (besselIPoissonWeight ν s : ℂ))) / 2 := by
    rw [← intervalIntegral.integral_add hp hn, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [Complex.cosh, neg_mul]
    ring
  rw [hi, heq]
  ring

/-- Classical Poisson integral for the existing principal modified Bessel I.
The normalized integral is entire in `z`; the branch is wholly in `(z/2)^ν`. -/
theorem besselI_poisson_integral {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (z : ℂ) :
    besselI (ν : ℂ) z = (z / 2) ^ (ν : ℂ) /
      ((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((ν : ℂ) + 1 / 2)) *
        (∫ s in (-1 : ℝ)..1, Complex.exp (z * s) * (besselIPoissonWeight ν s : ℂ)) := by
  have hΓ : Complex.Gamma ((ν : ℂ) + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [poisson_exp_integral_eq_cosh hν z, poisson_cosh_integral_eq_regular hν z, besselI]
  have h := congrArg (fun w : ℂ => w * besselIRegular ((ν : ℂ) + 1) ((z / 2) ^ 2))
    (div_mul_cancel₀ ((z / 2) ^ (ν : ℂ)) (mul_ne_zero hπ hΓ))
  simpa only [mul_assoc] using h.symm

end
end PainleveOrthogonalSymplectic
