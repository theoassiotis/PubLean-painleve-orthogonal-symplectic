module

public import SineBetaBKT.FiniteCoordinates
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform large-time estimates in §4, equations (33)–(35), of
arXiv:2610.13484v1. Rank is N+1, as in `FiniteEnergy`. -/

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT.FiniteEnergy

open scoped BigOperators Topology
open Filter Set MeasureTheory

@[simp] theorem finiteNorm_sq (N : ℕ) (u : ℕ → ℂ) : (finiteNorm N u) ^ 2 = normSq N u :=
  Real.sq_sqrt (Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg (u k)))

/-- The finite ℓ² norm scales by the modulus of a complex scalar. -/
theorem finiteNorm_smul (N : ℕ) (c : ℂ) (u : ℕ → ℂ) :
    finiteNorm N (fun k => c * u k) = ‖c‖ * finiteNorm N u := by
  have hsum : normSq N (fun k => c * u k) = Complex.normSq c * normSq N u := by
    simp only [normSq, Complex.normSq_mul, Finset.mul_sum]
  unfold finiteNorm
  rw [hsum, Real.sqrt_mul (Complex.normSq_nonneg _)]
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The explicit zeroth-mode forcing, in zero-based finite coordinates. -/
noncomputable def singularForcing (ψ0 : ℂ) (k : ℕ) : ℂ := if k = 0 then -ψ0 else 0

/-- The leading forced term c from equation (33). -/
noncomputable def leadingVector (ψ0 : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then -Complex.I * ψ0 else 0

noncomputable def shiftedSource (a : ℂ) (N : ℕ) (ψ0 : ℂ) (k : ℕ) : ℂ :=
  hierarchy a N (leadingVector ψ0) k + leadingVector ψ0 k

noncomputable def subleadingTrajectory (ψ0 : ℂ) (z : ℝ → ℕ → ℂ) (x : ℝ) (k : ℕ) : ℂ :=
  z x k - (x : ℂ)⁻¹ * leadingVector ψ0 k

private theorem hierarchy_sub (a : ℂ) (N : ℕ) (u v : ℕ → ℂ) (k : ℕ) :
    hierarchy a N (fun j => u j - v j) k = hierarchy a N u k - hierarchy a N v k := by
  have hup : (∑ j ∈ Finset.range N, (if k = j then upper a j * (u (j + 1) - v (j + 1)) else 0)) =
      (∑ j ∈ Finset.range N, (if k = j then upper a j * u (j + 1) else 0)) -
      (∑ j ∈ Finset.range N, (if k = j then upper a j * v (j + 1) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> ring
  have hlo : (∑ j ∈ Finset.range N, (if k = j + 1 then lower a j * (u j - v j) else 0)) =
      (∑ j ∈ Finset.range N, (if k = j + 1 then lower a j * u j else 0)) -
      (∑ j ∈ Finset.range N, (if k = j + 1 then lower a j * v j else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> ring
  unfold hierarchy
  rw [hup, hlo]
  ring

private theorem hierarchy_smul (a : ℂ) (N : ℕ) (c : ℂ) (u : ℕ → ℂ) (k : ℕ) :
    hierarchy a N (fun j => c * u j) k = c * hierarchy a N u k := by
  have hup : (∑ j ∈ Finset.range N, (if k = j then upper a j * (c * u (j + 1)) else 0)) =
      c * ∑ j ∈ Finset.range N, (if k = j then upper a j * u (j + 1) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> ring
  have hlo : (∑ j ∈ Finset.range N, (if k = j + 1 then lower a j * (c * u j) else 0)) =
      c * ∑ j ∈ Finset.range N, (if k = j + 1 then lower a j * u j else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> ring
  unfold hierarchy
  rw [hup, hlo]
  ring

private theorem leading_cancellation (ψ0 : ℂ) (k : ℕ) :
    Complex.I * ((k : ℂ) + 1) * leadingVector ψ0 k + singularForcing ψ0 k = 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [leadingVector, singularForcing, ite_true, Nat.cast_zero, zero_add, mul_one]
    linear_combination -ψ0 * Complex.I_sq
  · simp [leadingVector, singularForcing, hk]

/-- Subtracting c/x removes the singular source and leaves the x⁻² forcing. -/
theorem hasDerivAt_subleadingTrajectory
    {a ψ0 : ℂ} {N : ℕ} {z : ℝ → ℕ → ℂ} {x : ℝ} (hx : 0 < x)
    (hz : HasInhomogeneousDerivAt a N
      (fun s k => (s : ℂ)⁻¹ * singularForcing ψ0 k) z x) :
    HasInhomogeneousDerivAt a N
      (fun s k => ((s : ℂ)⁻¹) ^ 2 * shiftedSource a N ψ0 k)
      (subleadingTrajectory ψ0 z) x := by
  intro k hk
  have hi : HasDerivAt (fun s : ℝ => (s : ℂ)⁻¹) (-((x : ℂ)⁻¹) ^ 2) x := by
    have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    simpa only [inv_pow, neg_div, one_div] using h.fun_inv (Complex.ofReal_ne_zero.mpr hx.ne')
  have hd := (hz k hk).sub (hi.mul_const (leadingVector ψ0 k))
  convert hd using 1
  · rfl
  · dsimp only [subleadingTrajectory, homogeneousSlope, shiftedSource]
    rw [show subleadingTrajectory ψ0 z x =
      (fun j => z x j - (x : ℂ)⁻¹ * leadingVector ψ0 j) from rfl,
      hierarchy_sub, hierarchy_smul]
    have hc := leading_cancellation ψ0 k
    linear_combination -(x : ℂ)⁻¹ * hc

/-- The shifted forcing is supported on the first two physical modes. -/
theorem shiftedSource_eq {N : ℕ} (hN : 2 ≤ N) (a ψ0 : ℂ) (k : ℕ) :
    shiftedSource a N ψ0 k =
      if k = 0 then (1 - 2 * a⁻¹) * (-Complex.I * ψ0)
      else if k = 1 then (2 * a⁻¹ - 2) * (-Complex.I * ψ0) else 0 := by
  have hu : (∑ j ∈ Finset.range N,
      if k = j then upper a j * leadingVector ψ0 (j + 1) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [leadingVector]
  have hl : (∑ j ∈ Finset.range N,
      if k = j + 1 then lower a j * leadingVector ψ0 j else 0) =
      if k = 1 then lower a 0 * (-Complex.I * ψ0) else 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [leadingVector]
    · intro j hj hj0
      simp [leadingVector, hj0]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  unfold shiftedSource hierarchy
  rw [hu, hl]
  by_cases hk0 : k = 0
  · subst k
    simp [leadingVector, diagonal, show (0 : ℕ) ≠ N by omega]
    ring
  · by_cases hk1 : k = 1
    · subst k
      simp [leadingVector, lower]
    · simp [leadingVector, hk0, hk1]

/-- A rank-independent source bound on the parameter range used in §4. -/
theorem finiteNorm_shiftedSource_le_five {N : ℕ} (hN : 2 ≤ N) {a ψ0 : ℂ}
    (ha : ‖a⁻¹‖ ≤ 1) (hψ : ‖ψ0‖ ≤ 1) :
    finiteNorm N (shiftedSource a N ψ0) ≤ 5 := by
  have hnorm : normSq N (shiftedSource a N ψ0) =
      ‖(1 - 2 * a⁻¹) * (-Complex.I * ψ0)‖ ^ 2 +
      ‖(2 * a⁻¹ - 2) * (-Complex.I * ψ0)‖ ^ 2 := by
    unfold normSq
    have hs : (∑ k ∈ Finset.range (N + 1), Complex.normSq (shiftedSource a N ψ0 k)) =
        ∑ k ∈ ({0, 1} : Finset ℕ), Complex.normSq (shiftedSource a N ψ0 k) := by
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_range]
        omega
      · intro k hk hknot
        rw [shiftedSource_eq hN]
        have h0 : k ≠ 0 := by simp_all
        have h1 : k ≠ 1 := by simp_all
        simp [h0, h1]
    rw [hs]
    simp [shiftedSource_eq hN, Complex.normSq_eq_norm_sq]
  simp only [norm_inv] at ha
  have hc : ‖-Complex.I * ψ0‖ ≤ 1 := by simpa using hψ
  have hfirst : ‖(1 - 2 * a⁻¹) * (-Complex.I * ψ0)‖ ≤ 3 := by
    rw [norm_mul]
    have h := norm_sub_le (1 : ℂ) (2 * a⁻¹)
    norm_num [norm_mul] at h
    have hm := mul_le_mul_of_nonneg_left hc (norm_nonneg ((1 : ℂ) - 2 * a⁻¹))
    nlinarith
  have hsecond : ‖(2 * a⁻¹ - 2) * (-Complex.I * ψ0)‖ ≤ 4 := by
    rw [norm_mul]
    have h := norm_sub_le (2 * a⁻¹) (2 : ℂ)
    norm_num [norm_mul] at h
    have hm := mul_le_mul_of_nonneg_left hc (norm_nonneg (2 * a⁻¹ - (2 : ℂ)))
    nlinarith
  have hs := finiteNorm_sq N (shiftedSource a N ψ0)
  rw [hnorm] at hs
  nlinarith [finiteNorm_nonneg N (shiftedSource a N ψ0),
    norm_nonneg ((1 - 2 * a⁻¹) * (-Complex.I * ψ0)),
    norm_nonneg ((2 * a⁻¹ - 2) * (-Complex.I * ψ0))]

/-- The logarithmic convolution estimate immediately following equation (34). -/
theorem power_convolution_le_log (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    x ^ κ * (∫ s in (1 : ℝ)..x, s ^ (-κ - 2)) ≤
      Real.log x * max (x ^ κ) (x⁻¹) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hnot : (0 : ℝ) ∉ Set.uIcc 1 x := notMem_uIcc_of_lt zero_lt_one hx0
  have hi := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (a := 1) (b := x) (r := -κ - 2) (Or.inr hnot)).const_mul (x ^ κ)
  have hj : IntervalIntegrable (fun s : ℝ => max (x ^ κ) x⁻¹ * s⁻¹) volume 1 x := by
    simpa only [Real.rpow_neg_one] using
      (intervalIntegral.intervalIntegrable_rpow (r := (-1 : ℝ)) (Or.inr hnot)).const_mul (max (x ^ κ) x⁻¹)
  have hb (s : ℝ) (hs : s ∈ Icc 1 x) :
      x ^ κ * s ^ (-κ - 2) ≤ max (x ^ κ) x⁻¹ * s⁻¹ := by
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    have hh : x ^ κ * s ^ (-κ - 1) ≤ max (x ^ κ) x⁻¹ := by
      by_cases hκ : -1 ≤ κ
      · have hpow := Real.rpow_le_one_of_one_le_of_nonpos hs.1 (by linarith : -κ - 1 ≤ 0)
        have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx0.le κ)
        have hmul' : x ^ κ * s ^ (-κ - 1) ≤ x ^ κ := by simpa using hmul
        exact hmul'.trans (le_max_left _ _)
      · have he : 0 ≤ -κ - 1 := by linarith
        have hpow := Real.rpow_le_rpow hs0.le hs.2 he
        have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx0.le κ)
        have heq : x ^ κ * x ^ (-κ - 1) = x⁻¹ := by
          rw [← Real.rpow_add hx0]
          rw [show κ + (-κ - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
        rw [heq] at hmul
        exact hmul.trans (le_max_right _ _)
    rw [show -κ - 2 = (-κ - 1) + (-1) by ring, Real.rpow_add hs0, Real.rpow_neg_one]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hs0.le)
  have h := intervalIntegral.integral_mono_on hx hi hj hb
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_of_pos zero_lt_one hx0] at h
  simpa [mul_comm] using h

private theorem inverseSquareSource_norm {s : ℝ} (hs : 0 < s) (N : ℕ) (v : ℕ → ℂ) :
    finiteNorm N (fun k => ((s : ℂ)⁻¹) ^ 2 * v k) = s ^ (-2 : ℝ) * finiteNorm N v := by
  rw [finiteNorm_smul]
  simp [Real.rpow_neg hs.le, Complex.norm_real, inv_pow]

/-- Equation (33), for an arbitrary fixed x⁻² source. -/
theorem inverseSquareSource_finiteNorm_le_integral
    {a : ℂ} {N : ℕ} {v : ℕ → ℂ} {w : ℝ → ℕ → ℂ} {x : ℝ}
    (hx : 1 ≤ x) (hσ0 : 0 ≤ a⁻¹.re) (hσ1 : a⁻¹.re ≤ 1)
    (hw : ∀ s ∈ Icc 1 x, HasInhomogeneousDerivAt a N
      (fun y k => ((y : ℂ)⁻¹) ^ 2 * v k) w s) :
    finiteNorm N (w x) ≤ x ^ kappa a * finiteNorm N (w 1) +
      finiteNorm N v * (x ^ kappa a * ∫ s in (1 : ℝ)..x, s ^ (-kappa a - 2)) := by
  let g : ℝ → ℝ := fun s => s ^ (-kappa a) *
    finiteNorm N (fun k => ((s : ℂ)⁻¹) ^ 2 * v k)
  have hg (s : ℝ) (hs : s ∈ Icc 1 x) :
      g s = finiteNorm N v * s ^ (-kappa a - 2) := by
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    dsimp [g]
    rw [inverseSquareSource_norm hs0]
    rw [show -kappa a - 2 = -kappa a + (-2) by ring, Real.rpow_add hs0]
    ring
  have hnot : (0 : ℝ) ∉ Set.uIcc 1 x :=
    notMem_uIcc_of_lt zero_lt_one (lt_of_lt_of_le zero_lt_one hx)
  have hiBase := (intervalIntegral.intervalIntegrable_rpow
    (μ := volume) (a := 1) (b := x) (r := -kappa a - 2) (Or.inr hnot)).const_mul (finiteNorm N v)
  have hi : IntegrableOn g (Icc 1 x) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp hiBase).congr_fun
      (fun s hs => (hg s hs).symm) measurableSet_Icc
  have h := inhomogeneous_finiteNorm_le zero_lt_one hx hσ0 hσ1 hw hi
  have hint : (∫ s in (1 : ℝ)..x, g s) =
      finiteNorm N v * ∫ s in (1 : ℝ)..x, s ^ (-kappa a - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    exact hg s (by simpa only [uIcc_of_le hx] using hs)
  change finiteNorm N (w x) ≤ _ + x ^ kappa a * ∫ s in (1 : ℝ)..x, g s at h
  rw [hint] at h
  simp only [div_one] at h
  nlinarith

/-- The logarithmic bound from equation (33), valid for every κ. -/
theorem inverseSquareSource_finiteNorm_le_log
    {a : ℂ} {N : ℕ} {v : ℕ → ℂ} {w : ℝ → ℕ → ℂ} {x : ℝ}
    (hx : 1 ≤ x) (hσ0 : 0 ≤ a⁻¹.re) (hσ1 : a⁻¹.re ≤ 1)
    (hw : ∀ s ∈ Icc 1 x, HasInhomogeneousDerivAt a N
      (fun y k => ((y : ℂ)⁻¹) ^ 2 * v k) w s) :
    finiteNorm N (w x) ≤ x ^ kappa a * finiteNorm N (w 1) +
      finiteNorm N v * Real.log x * max (x ^ kappa a) x⁻¹ := by
  have h := inverseSquareSource_finiteNorm_le_integral hx hσ0 hσ1 hw
  have hk := mul_le_mul_of_nonneg_left (power_convolution_le_log (kappa a) hx) (finiteNorm_nonneg N v)
  nlinarith

@[simp] theorem finiteNorm_leadingVector (N : ℕ) (ψ0 : ℂ) :
    finiteNorm N (leadingVector ψ0) = ‖ψ0‖ := by
  unfold finiteNorm normSq
  have hsum : (∑ k ∈ Finset.range (N + 1), Complex.normSq (leadingVector ψ0 k)) =
      Complex.normSq (-Complex.I * ψ0) := by
    simp only [leadingVector, apply_ite Complex.normSq, Complex.normSq_zero]
    simp
  rw [hsum, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  simp

/-- Recovering z from the subleading trajectory costs only the explicit x⁻¹ term. -/
theorem finiteNorm_le_subleading {ψ0 : ℂ} {z : ℝ → ℕ → ℂ} {N : ℕ} {x : ℝ} (hx : 0 < x) :
    finiteNorm N (z x) ≤ finiteNorm N (subleadingTrajectory ψ0 z x) + x⁻¹ * ‖ψ0‖ := by
  have he : z x = (fun k => subleadingTrajectory ψ0 z x k + (x : ℂ)⁻¹ * leadingVector ψ0 k) := by
    ext k
    simp [subleadingTrajectory]
  conv_lhs => rw [he]
  have h := finiteNorm_add_le N (subleadingTrajectory ψ0 z x)
    (fun k => (x : ℂ)⁻¹ * leadingVector ψ0 k)
  rw [finiteNorm_smul, finiteNorm_leadingVector] at h
  simpa only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] using h

/-- The pointwise logarithmic envelope in the proof of equation (35).
The constant is explicit and independent of rank. -/
theorem finiteNorm_z_le_log_envelope
    {a ψ0 : ℂ} {N : ℕ} {z : ℝ → ℕ → ℂ} {x B : ℝ}
    (hN : 2 ≤ N) (hx : 1 ≤ x) (hB : 0 ≤ B)
    (hσ0 : 0 ≤ a⁻¹.re) (hσ1 : a⁻¹.re ≤ 1)
    (ha : ‖a⁻¹‖ ≤ 1) (hψ : ‖ψ0‖ ≤ 1)
    (hz : ∀ s ∈ Icc 1 x, HasInhomogeneousDerivAt a N
      (fun y k => (y : ℂ)⁻¹ * singularForcing ψ0 k) z s)
    (hinit : finiteNorm N (subleadingTrajectory ψ0 z 1) ≤ B) :
    finiteNorm N (z x) ≤ (B + 6) * (1 + Real.log x) * (x ^ kappa a + x⁻¹) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hw := inverseSquareSource_finiteNorm_le_log hx hσ0 hσ1
    (fun s hs => hasDerivAt_subleadingTrajectory (lt_of_lt_of_le zero_lt_one hs.1) (hz s hs))
  have hsource := finiteNorm_shiftedSource_le_five hN ha hψ
  have hrec := finiteNorm_le_subleading (ψ0 := ψ0) (z := z) (N := N) hx0
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hA : 0 ≤ x ^ kappa a := Real.rpow_nonneg hx0.le _
  have hI : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have hmax : max (x ^ kappa a) x⁻¹ ≤ x ^ kappa a + x⁻¹ :=
    max_le (le_add_of_nonneg_right hI) (le_add_of_nonneg_left hA)
  have h0 := mul_le_mul_of_nonneg_left hinit hA
  have h1 := mul_le_mul_of_nonneg_right hsource
    (mul_nonneg hL (le_trans hA (le_max_left (x ^ kappa a) x⁻¹)))
  have h2 := mul_le_mul_of_nonneg_left hψ hI
  have h3 := mul_le_mul_of_nonneg_left hmax (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hL)
  have hBA := mul_nonneg hB hI
  have hBL := mul_nonneg (by linarith : 0 ≤ B + 1) hL
  have htotal : B * x ^ kappa a + 5 * Real.log x * (x ^ kappa a + x⁻¹) + x⁻¹ ≤
      (B + 6) * (1 + Real.log x) * (x ^ kappa a + x⁻¹) := by
    have hh := mul_nonneg (by linarith : 0 ≤ 5 + (B + 1) * Real.log x) (add_nonneg hA hI)
    nlinarith
  nlinarith

/-- The uniform integrable majorant before rank and parameter extrema are taken. -/
theorem weighted_finiteNorm_z_le_majorant
    {a ψ0 : ℂ} {N : ℕ} {z : ℝ → ℕ → ℂ} {x B m M : ℝ}
    (hN : 2 ≤ N) (hx : 1 ≤ x) (hB : 0 ≤ B)
    (hσ0 : 0 ≤ a⁻¹.re) (hσ1 : a⁻¹.re ≤ 1)
    (hm : m ≤ a⁻¹.re) (hM : a⁻¹.re ≤ M)
    (ha : ‖a⁻¹‖ ≤ 1) (hψ : ‖ψ0‖ ≤ 1)
    (hz : ∀ s ∈ Icc 1 x, HasInhomogeneousDerivAt a N
      (fun y k => (y : ℂ)⁻¹ * singularForcing ψ0 k) z s)
    (hinit : finiteNorm N (subleadingTrajectory ψ0 z 1) ≤ B) :
    x ^ (2 * a⁻¹.re - 2) * finiteNorm N (z x) ≤
      (B + 6) * (1 + Real.log x) * (x ^ (-1 - m / 16) + x ^ (-3 + 2 * M)) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h := mul_le_mul_of_nonneg_left
    (finiteNorm_z_le_log_envelope hN hx hB hσ0 hσ1 ha hψ hz hinit)
    (Real.rpow_nonneg hx0.le (2 * a⁻¹.re - 2))
  have hp : x ^ (2 * a⁻¹.re - 2) * (x ^ kappa a + x⁻¹) =
      x ^ (-1 - a⁻¹.re / 16) + x ^ (-3 + 2 * a⁻¹.re) := by
    rw [mul_add, ← Real.rpow_neg_one x, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    have he1 : 2 * a⁻¹.re - 2 + kappa a = -1 - a⁻¹.re / 16 := by
      unfold kappa
      ring
    have he2 : 2 * a⁻¹.re - 2 + (-1 : ℝ) = -3 + 2 * a⁻¹.re := by ring
    rw [he1, he2]
  have heq : x ^ (2 * a⁻¹.re - 2) *
      ((B + 6) * (1 + Real.log x) * (x ^ kappa a + x⁻¹)) =
      (B + 6) * (1 + Real.log x) *
        (x ^ (-1 - a⁻¹.re / 16) + x ^ (-3 + 2 * a⁻¹.re)) := by
    rw [← hp]
    ring
  rw [heq] at h
  have h1 := Real.rpow_le_rpow_of_exponent_le hx (show -1 - a⁻¹.re / 16 ≤ -1 - m / 16 by linarith)
  have h2 := Real.rpow_le_rpow_of_exponent_le hx (show -3 + 2 * a⁻¹.re ≤ -3 + 2 * M by linarith)
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (mul_nonneg (by linarith) (by linarith [Real.log_nonneg hx])))

/-- Every logarithmically weighted power strictly below -1 is integrable at infinity. -/
theorem integrableOn_one_add_log_mul_rpow {q : ℝ} (hq : q < -1) :
    IntegrableOn (fun x : ℝ => (1 + Real.log x) * x ^ q) (Ioi 1) := by
  let δ : ℝ := -(q + 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hexp : q + δ < -1 := by dsimp [δ]; linarith
  have hdom := (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul (1 + 1 / δ)
  have hcont : ContinuousOn (fun x : ℝ => (1 + Real.log x) * x ^ q) (Ioi 1) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
    exact ((continuousAt_const.add (Real.continuousAt_log hx0)).mul
      (Real.continuousAt_rpow_const x q (Or.inl hx0))).continuousWithinAt
  apply hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog := Real.log_le_rpow_div hx0.le hδ
  have hone := Real.one_le_rpow hx.le hδ.le
  have hcoeff : 1 + Real.log x ≤ (1 + 1 / δ) * x ^ δ := by
    nlinarith [show x ^ δ / δ = (1 / δ) * x ^ δ by ring]
  have hmul := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hx0.le q)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [Real.log_nonneg hx.le])
    (Real.rpow_nonneg hx0.le q))]
  calc
    (1 + Real.log x) * x ^ q ≤ ((1 + 1 / δ) * x ^ δ) * x ^ q := hmul
    _ = (1 + 1 / δ) * x ^ (q + δ) := by
      rw [mul_assoc, ← Real.rpow_add hx0, add_comm δ q]

noncomputable def largeTimeMajorant (m M x : ℝ) : ℝ :=
  (1 + Real.log x) * (x ^ (-1 - m / 16) + x ^ (-3 + 2 * M))

theorem largeTimeMajorant_integrable {m M : ℝ} (hm : 0 < m) (hM : M < 1) :
    IntegrableOn (largeTimeMajorant m M) (Ioi 1) := by
  have h1 := integrableOn_one_add_log_mul_rpow (q := -1 - m / 16) (by linarith)
  have h2 := integrableOn_one_add_log_mul_rpow (q := -3 + 2 * M) (by linarith)
  have hadd : IntegrableOn (fun x : ℝ =>
      (1 + Real.log x) * x ^ (-1 - m / 16) +
      (1 + Real.log x) * x ^ (-3 + 2 * M)) (Ioi 1) := h1.add h2
  exact hadd.congr_fun (fun x _ => by simp only [largeTimeMajorant, mul_add]) measurableSet_Ioi

/-- A common majorant gives equation (35) uniformly over any family of ranks
and parameters. The family can be indexed by a compact parameter set. -/
theorem uniform_largeTime_tails
    {ι : Type*} {g : ι → ℝ → ℝ} {m M C : ℝ}
    (hm : 0 < m) (hM : M < 1) (_hC : 0 ≤ C)
    (hgm : ∀ i, AEStronglyMeasurable (g i) (volume.restrict (Ioi 1)))
    (hg0 : ∀ i x, 1 < x → 0 ≤ g i x)
    (hg : ∀ i x, 1 < x → g i x ≤ C * largeTimeMajorant m M x) :
    (∀ i, IntegrableOn (g i) (Ioi 1)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
        ∀ i, |∫ x in Ioi L, g i x| < ε := by
  have hdom : IntegrableOn (fun x => C * largeTimeMajorant m M x) (Ioi 1) :=
    (largeTimeMajorant_integrable hm hM).const_mul C
  have hgi (i : ι) : IntegrableOn (g i) (Ioi 1) := by
    apply hdom.mono' (hgm i)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 i x hx)]
    exact hg i x hx
  refine ⟨hgi, ?_⟩
  intro ε hε
  have htail : Tendsto (fun L : ℝ => ∫ x in Ioi L, C * largeTimeMajorant m M x) atTop (nhds 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  filter_upwards [eventually_ge_atTop (1 : ℝ), htail.eventually (gt_mem_nhds hε)] with L hL htailL
  intro i
  have hsub : Ioi L ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi hL
  have hpos : 0 ≤ ∫ x in Ioi L, g i x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hg0 i x (lt_of_le_of_lt hL hx)
  rw [abs_of_nonneg hpos]
  apply lt_of_le_of_lt ?_ htailL
  apply integral_mono_ae ((hgi i).mono_set hsub) (hdom.mono_set hsub)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact hg i x (lt_of_le_of_lt hL hx)

/-- For nonnegative κ the inverse-square forcing has a bounded primitive. -/
theorem integral_inverseSquare_power_le_one {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 1 ≤ x) :
    (∫ s in (1 : ℝ)..x, s ^ (-κ - 2)) ≤ 1 := by
  have hx0 := lt_of_lt_of_le zero_lt_one hx
  have hnot : (0 : ℝ) ∉ uIcc 1 x := notMem_uIcc_of_lt zero_lt_one hx0
  have hi := intervalIntegral.intervalIntegrable_rpow
    (μ := volume) (a := 1) (b := x) (r := -κ - 2) (Or.inr hnot)
  have hj := intervalIntegral.intervalIntegrable_rpow
    (μ := volume) (a := 1) (b := x) (r := (-2 : ℝ)) (Or.inr hnot)
  have h := intervalIntegral.integral_mono_on hx hi hj (fun s hs =>
    Real.rpow_le_rpow_of_exponent_le hs.1 (by linarith : -κ - 2 ≤ -2))
  have he : (∫ s in (1 : ℝ)..x, s ^ (-2 : ℝ)) = 1 - x⁻¹ := by
    rw [integral_rpow (Or.inr ⟨by norm_num, hnot⟩)]
    norm_num
    rw [Real.rpow_neg_one]
    ring
  rw [he] at h
  linarith [inv_nonneg.mpr hx0.le]

/-- The sharper pointwise envelope on the polynomial-growth half-plane. -/
theorem finiteNorm_z_le_power_envelope
    {a ψ0 : ℂ} {N : ℕ} {z : ℝ → ℕ → ℂ} {x B : ℝ}
    (hN : 2 ≤ N) (hx : 1 ≤ x)
    (hσ0 : 0 ≤ a⁻¹.re) (hσ3 : a⁻¹.re ≤ 1 / 3)
    (ha : ‖a⁻¹‖ ≤ 1) (hψ : ‖ψ0‖ ≤ 1)
    (hz : ∀ s ∈ Icc 1 x, HasInhomogeneousDerivAt a N
      (fun y k => (y : ℂ)⁻¹ * singularForcing ψ0 k) z s)
    (hinit : finiteNorm N (subleadingTrajectory ψ0 z 1) ≤ B) :
    finiteNorm N (z x) ≤ (B + 5) * x ^ kappa a + x⁻¹ := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hσ1 : a⁻¹.re ≤ 1 := by linarith
  have hw := inverseSquareSource_finiteNorm_le_integral hx hσ0 hσ1
    (fun s hs => hasDerivAt_subleadingTrajectory (lt_of_lt_of_le zero_lt_one hs.1) (hz s hs))
  have hsource := finiteNorm_shiftedSource_le_five hN ha hψ
  have hrec := finiteNorm_le_subleading (ψ0 := ψ0) (z := z) (N := N) hx0
  have hκ : 0 ≤ kappa a := by unfold kappa; linarith
  have hprim := integral_inverseSquare_power_le_one hκ hx
  have hA : 0 ≤ x ^ kappa a := Real.rpow_nonneg hx0.le _
  have hI : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have h0 := mul_le_mul_of_nonneg_left hinit hA
  have h1 := mul_le_mul_of_nonneg_left hprim hA
  have h2 := mul_le_mul_of_nonneg_left h1 (finiteNorm_nonneg N (shiftedSource a N ψ0))
  have h3 := mul_le_mul_of_nonneg_right hsource hA
  have h4 := mul_le_mul_of_nonneg_left hψ hI
  nlinarith

noncomputable def polynomialMajorant (σ B x : ℝ) : ℝ :=
  (B + 5) * x ^ (-1 - σ / 16) + x ^ (-3 + 2 * σ)

/-- The no-log weighted estimate used on Re a > 3. -/
theorem weighted_finiteNorm_z_le_polynomialMajorant
    {a ψ0 : ℂ} {N : ℕ} {z : ℝ → ℕ → ℂ} {x B : ℝ}
    (hN : 2 ≤ N) (hx : 1 ≤ x)
    (hσ0 : 0 ≤ a⁻¹.re) (hσ3 : a⁻¹.re ≤ 1 / 3)
    (ha : ‖a⁻¹‖ ≤ 1) (hψ : ‖ψ0‖ ≤ 1)
    (hz : ∀ s ∈ Icc 1 x, HasInhomogeneousDerivAt a N
      (fun y k => (y : ℂ)⁻¹ * singularForcing ψ0 k) z s)
    (hinit : finiteNorm N (subleadingTrajectory ψ0 z 1) ≤ B) :
    x ^ (2 * a⁻¹.re - 2) * finiteNorm N (z x) ≤ polynomialMajorant a⁻¹.re B x := by
  have hx0 := lt_of_lt_of_le zero_lt_one hx
  have h := mul_le_mul_of_nonneg_left
    (finiteNorm_z_le_power_envelope hN hx hσ0 hσ3 ha hψ hz hinit)
    (Real.rpow_nonneg hx0.le (2 * a⁻¹.re - 2))
  have h1 : x ^ (2 * a⁻¹.re - 2) * x ^ kappa a = x ^ (-1 - a⁻¹.re / 16) := by
    rw [← Real.rpow_add hx0]
    congr 1
    unfold kappa
    ring
  have h2 : x ^ (2 * a⁻¹.re - 2) * x⁻¹ = x ^ (-3 + 2 * a⁻¹.re) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]
    congr 1
    ring
  have heq : x ^ (2 * a⁻¹.re - 2) * ((B + 5) * x ^ kappa a + x⁻¹) =
      polynomialMajorant a⁻¹.re B x := by
    unfold polynomialMajorant
    rw [mul_add, ← h1, ← h2]
    ring
  rwa [heq] at h

/-- Integrating the sharper power envelope gives an explicit bound. -/
theorem polynomialMajorant_integral {σ B : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IntegrableOn (polynomialMajorant σ B) (Ioi 1) ∧
    (∫ x in Ioi (1 : ℝ), polynomialMajorant σ B x) =
      16 * (B + 5) / σ + 1 / (2 - 2 * σ) := by
  have h1 : -1 - σ / 16 < -1 := by linarith
  have h2 : -3 + 2 * σ < -1 := by linarith
  have hi1 := (integrableOn_Ioi_rpow_of_lt h1 zero_lt_one).const_mul (B + 5)
  have hi2 := integrableOn_Ioi_rpow_of_lt h2 zero_lt_one
  have hi : IntegrableOn (polynomialMajorant σ B) (Ioi 1) := hi1.add hi2
  refine ⟨hi, ?_⟩
  unfold polynomialMajorant
  rw [integral_add hi1 hi2, integral_const_mul,
    integral_Ioi_rpow_of_lt h1 zero_lt_one, integral_Ioi_rpow_of_lt h2 zero_lt_one]
  simp only [Real.one_rpow]
  have hσ : σ ≠ 0 := hσ0.ne'
  have hd : 2 - 2 * σ ≠ 0 := by linarith
  rw [show -1 - σ / 16 + 1 = -σ / 16 by ring,
    show -3 + 2 * σ + 1 = -(2 - 2 * σ) by ring]
  field_simp [hσ, hd]

/-- Any measurable nonnegative quantity below the power envelope inherits its
integrability and the explicit integrated bound. -/
theorem integral_le_polynomialMajorant
    {g : ℝ → ℝ} {σ B : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 1)))
    (hg0 : ∀ x, 1 < x → 0 ≤ g x)
    (hg : ∀ x, 1 < x → g x ≤ polynomialMajorant σ B x) :
    IntegrableOn g (Ioi 1) ∧
      (∫ x in Ioi (1 : ℝ), g x) ≤ 16 * (B + 5) / σ + 1 / (2 - 2 * σ) := by
  obtain ⟨hi, heq⟩ := polynomialMajorant_integral (B := B) hσ0 hσ1
  have hgi : IntegrableOn g (Ioi 1) := by
    apply hi.mono' hgm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x hx)]
    exact hg x hx
  refine ⟨hgi, ?_⟩
  rw [← heq]
  apply integral_mono_ae hgi hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact hg x hx

/-- Elementary polynomial bookkeeping for the half-plane Re a > 3.
Here A is |a|, and σ⁻¹ ≤ A²/3 comes from Re a ≥ 3. -/
theorem polynomial_integrated_bound {σ A B : ℝ}
    (hσ0 : 0 < σ) (hσ3 : σ ≤ 1 / 3) (hA : 0 ≤ A)
    (hinv : σ⁻¹ ≤ A ^ 2 / 3) (hB : B ≤ 2 + A / σ) :
    16 * (B + 5) / σ + 1 / (2 - 2 * σ) ≤ 100 * (1 + A) ^ 5 := by
  have hq0 : 0 ≤ σ⁻¹ := inv_nonneg.mpr hσ0.le
  have hB' : B ≤ 2 + A * σ⁻¹ := by simpa only [div_eq_mul_inv] using hB
  have hmain : 16 * (B + 5) / σ ≤ 112 * σ⁻¹ + 16 * A * (σ⁻¹) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hB' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hq0)
    rw [div_eq_mul_inv]
    nlinarith
  have hsq := pow_le_pow_left₀ hq0 hinv 2
  have hlin := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 112)
  have hquad := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hA)
  have hden : 1 / (2 - 2 * σ) ≤ 1 := by
    apply (div_le_one₀ (by linarith : 0 < 2 - 2 * σ)).mpr
    linarith
  have hp : 112 / 3 * A ^ 2 + 16 / 9 * A ^ 5 + 1 ≤ 100 * (1 + A) ^ 5 := by
    nlinarith [pow_nonneg hA 2, pow_nonneg hA 3, pow_nonneg hA 4, pow_nonneg hA 5]
  nlinarith

/-- The actual finite trajectory inherits the explicit integrated power bound. -/
theorem integrated_finiteNorm_z_le
    {a ψ0 : ℂ} {N : ℕ} {z : ℝ → ℕ → ℂ} {B : ℝ}
    (hN : 2 ≤ N) (hσ0 : 0 < a⁻¹.re) (hσ3 : a⁻¹.re ≤ 1 / 3)
    (ha : ‖a⁻¹‖ ≤ 1) (hψ : ‖ψ0‖ ≤ 1)
    (hz : ∀ s : ℝ, 1 ≤ s → HasInhomogeneousDerivAt a N
      (fun y k => (y : ℂ)⁻¹ * singularForcing ψ0 k) z s)
    (hinit : finiteNorm N (subleadingTrajectory ψ0 z 1) ≤ B) :
    IntegrableOn (fun x : ℝ => x ^ (2 * a⁻¹.re - 2) * finiteNorm N (z x)) (Ioi 1) ∧
      (∫ x in Ioi (1 : ℝ), x ^ (2 * a⁻¹.re - 2) * finiteNorm N (z x)) ≤
        16 * (B + 5) / a⁻¹.re + 1 / (2 - 2 * a⁻¹.re) := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ (2 * a⁻¹.re - 2) * finiteNorm N (z x)) (Ioi 1) := by
    intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hd := hasDerivAt_normSq
      (dw := fun y k => homogeneousSlope a N y (z y) k + (y : ℂ)⁻¹ * singularForcing ψ0 k)
      (hz x hx.le)
    have hn : ContinuousAt (fun y => finiteNorm N (z y)) x := by
      exact Real.continuous_sqrt.continuousAt.comp hd.continuousAt
    exact ((Real.continuousAt_rpow_const x (2 * a⁻¹.re - 2) (Or.inl hx0.ne')).mul hn).continuousWithinAt
  apply integral_le_polynomialMajorant hσ0 (by linarith)
    (hcont.aestronglyMeasurable measurableSet_Ioi)
  · intro x hx
    exact mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hx).le _) (finiteNorm_nonneg N (z x))
  · intro x hx
    exact weighted_finiteNorm_z_le_polynomialMajorant hN hx.le hσ0.le hσ3 ha hψ
      (fun s hs => hz s hs.1) hinit

/-- Elementary reciprocal estimates on the source half-plane Re a > 3. -/
theorem reciprocal_bounds_of_three_lt_re {a : ℂ} (ha : 3 < a.re) :
    0 < a⁻¹.re ∧ a⁻¹.re ≤ 1 / 3 ∧ ‖a⁻¹‖ ≤ 1 ∧ (a⁻¹.re)⁻¹ ≤ ‖a‖ ^ 2 / 3 := by
  have ha0 : a ≠ 0 := by
    intro hz
    norm_num [hz] at ha
  have hpos : 0 < a⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr ha0)
  have hnorm : (3 : ℝ) ≤ ‖a‖ := ha.le.trans (Complex.re_le_norm a)
  have hrec : ‖a⁻¹‖ ≤ 1 / 3 := by
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hnorm
  refine ⟨hpos, (Complex.re_le_norm a⁻¹).trans hrec, hrec.trans (by norm_num), ?_⟩
  rw [Complex.inv_re, inv_div, Complex.normSq_eq_norm_sq]
  exact div_le_div_of_nonneg_left (sq_nonneg ‖a‖) (by norm_num) ha.le

/-- The degree-five integrated bound in equation (39), conditional only on the
initial estimate supplied by the finite entrance construction. -/
theorem integrated_finiteNorm_z_le_degree_five
    {a ψ0 : ℂ} {N : ℕ} {z : ℝ → ℕ → ℂ}
    (hN : 2 ≤ N) (ha : 3 < a.re) (hψ : ‖ψ0‖ ≤ 1)
    (hz : ∀ s : ℝ, 1 ≤ s → HasInhomogeneousDerivAt a N
      (fun y k => (y : ℂ)⁻¹ * singularForcing ψ0 k) z s)
    (hinit : finiteNorm N (subleadingTrajectory ψ0 z 1) ≤
      2 + ‖a‖ / (1 - kappa a)) :
    IntegrableOn (fun x : ℝ => x ^ (2 * a⁻¹.re - 2) * finiteNorm N (z x)) (Ioi 1) ∧
      (∫ x in Ioi (1 : ℝ), x ^ (2 * a⁻¹.re - 2) * finiteNorm N (z x)) ≤
        100 * (1 + ‖a‖) ^ 5 := by
  obtain ⟨hσ0, hσ3, hinv, hrec⟩ := reciprocal_bounds_of_three_lt_re ha
  obtain ⟨hint, hbound⟩ := integrated_finiteNorm_z_le hN hσ0 hσ3 hinv hψ hz hinit
  have hden : a⁻¹.re ≤ 1 - kappa a := by unfold kappa; linarith
  have hB : 2 + ‖a‖ / (1 - kappa a) ≤ 2 + ‖a‖ / a⁻¹.re := by
    have hdv := div_le_div_of_nonneg_left (norm_nonneg a) hσ0 hden
    linarith
  exact ⟨hint, hbound.trans (polynomial_integrated_bound hσ0 hσ3 (norm_nonneg a) hrec hB)⟩

end SineBetaBKT.FiniteEnergy
