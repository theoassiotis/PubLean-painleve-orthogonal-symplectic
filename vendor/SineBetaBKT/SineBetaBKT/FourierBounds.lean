module

public import SineBetaBKT.FourierModes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted estimates for the operators in arXiv:2610.13484v1, §3.2. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.Fourier

open Complex
open scoped BigOperators

noncomputable def modeWeight (n : ℤ) : ℝ := 1 + |(n : ℝ)|

theorem one_le_modeWeight (n : ℤ) : 1 ≤ modeWeight n := by
  simp [modeWeight]

private theorem modeWeight_pos (n : ℤ) : 0 < modeWeight n :=
  zero_lt_one.trans_le (one_le_modeWeight n)

private theorem shiftWeight (n e : ℤ) (he : |(e : ℝ)| ≤ 1) :
    modeWeight n ≤ 2 * modeWeight (n + e) := by
  have ht : |(n : ℝ)| ≤ |((n + e : ℤ) : ℝ)| + |(e : ℝ)| := by
    push_cast
    simpa only [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] using abs_sub_le ((n : ℝ) + e) 0 (e : ℝ)
  have hn := abs_nonneg (((n + e : ℤ) : ℝ))
  dsimp only [modeWeight]
  linarith

/-- A uniform bound at spatial power `γ` and integer Fourier weight `s`. -/
def HasPowerBound (u : ℝ → Modes) (s : ℕ) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ n : ℤ,
    modeWeight n ^ s * ‖u x n‖ ≤ C * x ^ (-γ)

theorem HasPowerBound.add {u v : ℝ → Modes} {s : ℕ} {γ : ℝ}
    (hu : HasPowerBound u s γ) (hv : HasPowerBound v s γ) :
    HasPowerBound (fun x => u x + v x) s γ := by
  obtain ⟨C, hC, hu⟩ := hu
  obtain ⟨D, hD, hv⟩ := hv
  refine ⟨C + D, add_nonneg hC hD, fun x hx n => ?_⟩
  simp only [Pi.add_apply]
  calc
    modeWeight n ^ s * ‖u x n + v x n‖ ≤
        modeWeight n ^ s * (‖u x n‖ + ‖v x n‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (modeWeight_pos n).le _)
    _ ≤ (C + D) * x ^ (-γ) := by rw [mul_add, add_mul]; exact add_le_add (hu x hx n) (hv x hx n)

theorem HasPowerBound.neg {u : ℝ → Modes} {s : ℕ} {γ : ℝ} (hu : HasPowerBound u s γ) :
    HasPowerBound (fun x => -u x) s γ := by
  obtain ⟨C, hC, hu⟩ := hu
  exact ⟨C, hC, fun x hx n => by simpa only [Pi.neg_apply, norm_neg] using hu x hx n⟩

theorem HasPowerBound.sub {u v : ℝ → Modes} {s : ℕ} {γ : ℝ}
    (hu : HasPowerBound u s γ) (hv : HasPowerBound v s γ) :
    HasPowerBound (fun x => u x - v x) s γ := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem HasPowerBound.mono_rate {u : ℝ → Modes} {s : ℕ} {γ δ : ℝ}
    (hu : HasPowerBound u s γ) (hδ : δ ≤ γ) : HasPowerBound u s δ := by
  obtain ⟨C, hC, hu⟩ := hu
  exact ⟨C, hC, fun x hx n => (hu x hx n).trans <|
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hδ)) hC⟩

theorem HasPowerBound.inv_power_smul {u : ℝ → Modes} {s : ℕ} {γ : ℝ}
    (hu : HasPowerBound u s γ) (k : ℕ) :
    HasPowerBound (fun x => ((x : ℂ)⁻¹) ^ k • u x) s (γ + k) := by
  obtain ⟨C, hC, hu⟩ := hu
  refine ⟨C, hC, fun x hx n => ?_⟩
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hi : ‖((x : ℂ)⁻¹) ^ k‖ = x ^ (-(k : ℝ)) := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxp.le,
      Real.rpow_neg hxp.le, Real.rpow_natCast, inv_pow]
  change modeWeight n ^ s * ‖((x : ℂ)⁻¹) ^ k • u x n‖ ≤ C * x ^ (-(γ + k))
  rw [norm_smul, hi, ← mul_assoc, mul_comm (modeWeight n ^ s), mul_assoc]
  calc
    x ^ (-(k : ℝ)) * (modeWeight n ^ s * ‖u x n‖) ≤
        x ^ (-(k : ℝ)) * (C * x ^ (-γ)) :=
      mul_le_mul_of_nonneg_left (hu x hx n) (Real.rpow_nonneg hxp.le _)
    _ = C * x ^ (-(γ + k)) := by
      rw [mul_comm C, ← mul_assoc, ← Real.rpow_add hxp, mul_comm C]
      ring_nf

theorem hasPowerBound_const_of_support (u : Modes) (s j : ℕ)
    (hu : ∀ n : ℤ, n < -(j : ℤ) ∨ (j : ℤ) < n → u n = 0) :
    HasPowerBound (fun _ => u) s 0 := by
  let indices := Finset.Icc (-(j : ℤ)) (j : ℤ)
  let term := fun n : ℤ => modeWeight n ^ s * ‖u n‖
  have hterm (n : ℤ) : 0 ≤ term n :=
    mul_nonneg (pow_nonneg (modeWeight_pos n).le _) (norm_nonneg _)
  have hC : 0 ≤ ∑ n ∈ indices, term n := Finset.sum_nonneg (fun n _ => hterm n)
  refine ⟨∑ n ∈ indices, term n, hC, fun x hx n => ?_⟩
  simp only [neg_zero, Real.rpow_zero, mul_one]
  change term n ≤ ∑ n ∈ indices, term n
  by_cases hn : n ∈ indices
  · exact Finset.single_le_sum (fun i _ => hterm i) hn
  · have ho : n < -(j : ℤ) ∨ (j : ℤ) < n := by
      simp only [indices, Finset.mem_Icc] at hn
      omega
    simpa [term, hu n ho] using hC

private noncomputable def neighborConstant (a : ℝ) : ℝ := |a|⁻¹ * (1 + |a|)

private theorem neighborConstant_nonneg (a : ℝ) : 0 ≤ neighborConstant a := by
  unfold neighborConstant
  positivity

private theorem norm_neighbor (a : ℝ) (n : ℤ) (c : ℂ) (hc : ‖c‖ ≤ |a|) :
    ‖(n : ℂ) * ((n : ℂ) + c) / a‖ ≤ neighborConstant a * modeWeight n ^ 2 := by
  rw [norm_div, norm_mul, Complex.norm_intCast, Complex.norm_real, div_eq_mul_inv]
  have hn : |(n : ℝ)| ≤ modeWeight n := by simp [modeWeight]
  have hb : ‖(n : ℂ) + c‖ ≤ (1 + |a|) * modeWeight n := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_intCast]
    have ha : 0 ≤ |a| := abs_nonneg a
    have hnn : 0 ≤ |(n : ℝ)| := abs_nonneg _
    unfold modeWeight
    nlinarith [mul_nonneg ha hnn]
  calc
    |(n : ℝ)| * ‖(n : ℂ) + c‖ * |a|⁻¹ ≤
        modeWeight n * ((1 + |a|) * modeWeight n) * |a|⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hn hb (norm_nonneg _) (modeWeight_pos n).le)
        (inv_nonneg.mpr (abs_nonneg _))
    _ = neighborConstant a * modeWeight n ^ 2 := by unfold neighborConstant; ring

private theorem norm_lower (a : ℝ) (n : ℤ) :
    ‖lower a n‖ ≤ neighborConstant a * modeWeight n ^ 2 :=
  norm_neighbor a n (a : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs])

private theorem norm_upper (a : ℝ) (n : ℤ) :
    ‖upper a n‖ ≤ neighborConstant a * modeWeight n ^ 2 := by
  simpa only [upper, sub_eq_add_neg] using
    norm_neighbor a n (-(a : ℂ)) (by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs])

private theorem norm_diagonalCoeff (a : ℝ) (n : ℤ) :
    ‖-(decay a : ℂ) * (n : ℂ) ^ 2‖ ≤ |decay a| * modeWeight n ^ 2 := by
  rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (by simp [modeWeight]) 2) (abs_nonneg _)

private theorem weightedTerm (s : ℕ) (n e : ℤ) (he : |(e : ℝ)| ≤ 1)
    {c v : ℂ} {A W : ℝ} (hA : 0 ≤ A) (hc : ‖c‖ ≤ A * modeWeight n ^ 2)
    (hv : modeWeight (n + e) ^ (s + 2) * ‖v‖ ≤ W) :
    modeWeight n ^ s * ‖c * v‖ ≤ A * (2 : ℝ) ^ (s + 2) * W := by
  rw [norm_mul]
  calc
    modeWeight n ^ s * (‖c‖ * ‖v‖) ≤ modeWeight n ^ s * (A * modeWeight n ^ 2 * ‖v‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        (pow_nonneg (modeWeight_pos n).le _)
    _ = A * modeWeight n ^ (s + 2) * ‖v‖ := by rw [pow_add]; ring
    _ ≤ A * (2 * modeWeight (n + e)) ^ (s + 2) * ‖v‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (modeWeight_pos n).le (shiftWeight n e he) _) hA) (norm_nonneg _)
    _ = A * (2 : ℝ) ^ (s + 2) * (modeWeight (n + e) ^ (s + 2) * ‖v‖) := by
      rw [mul_pow]
      ring
    _ ≤ A * (2 : ℝ) ^ (s + 2) * W := mul_le_mul_of_nonneg_left hv (by positivity)

theorem HasPowerBound.diagonal {u : ℝ → Modes} {s : ℕ} {γ : ℝ}
    (hu : HasPowerBound u (s + 2) γ) (a : ℝ) :
    HasPowerBound (fun x => diagonal a (u x)) s γ := by
  obtain ⟨C, hC, hu⟩ := hu
  refine ⟨|decay a| * (2 : ℝ) ^ (s + 2) * C, by positivity, fun x hx n => ?_⟩
  change modeWeight n ^ s * ‖(-(decay a : ℂ) * (n : ℂ) ^ 2) * u x n‖ ≤ _
  simpa only [add_zero, mul_assoc] using
    weightedTerm s n 0 (by norm_num) (abs_nonneg _) (norm_diagonalCoeff a n)
      (show modeWeight (n + 0) ^ (s + 2) * ‖u x n‖ ≤ C * x ^ (-γ) by simpa using hu x hx n)

private theorem hasPowerBound_neighbors {u : ℝ → Modes} {s : ℕ} {γ : ℝ}
    (hu : HasPowerBound u (s + 2) γ) {A : ℝ} (hA : 0 ≤ A) (c : ℤ → ℂ) (e : ℤ)
    (he : |(e : ℝ)| ≤ 1) (hc : ∀ n, ‖c n‖ ≤ A * modeWeight n ^ 2) :
    HasPowerBound (fun x n => c n * u x (n + e)) s γ := by
  obtain ⟨C, hC, hu⟩ := hu
  refine ⟨A * (2 : ℝ) ^ (s + 2) * C, by positivity, fun x hx n => ?_⟩
  simpa only [mul_assoc] using weightedTerm s n e he hA (hc n) (hu x hx (n + e))

theorem HasPowerBound.B {u : ℝ → Modes} {s : ℕ} {γ : ℝ}
    (hu : HasPowerBound u (s + 2) γ) (a : ℝ) : HasPowerBound (fun x => B a (u x)) s γ := by
  have hlo := hasPowerBound_neighbors hu (neighborConstant_nonneg a) (lower a) (-1)
    (by norm_num) (norm_lower a)
  have hhi := hasPowerBound_neighbors hu (neighborConstant_nonneg a) (upper a) 1
    (by norm_num) (norm_upper a)
  have hEq : (fun x => Fourier.B a (u x)) =
      fun x n => Fourier.diagonal a (u x) n + lower a n * u x (n + -1) + upper a n * u x (n + 1) := by
    funext x n
    simp only [B_apply, sub_eq_add_neg]
  rw [hEq]
  exact ((hu.diagonal a).add hlo).add hhi

theorem HasPowerBound.T {u : ℝ → Modes} {s : ℕ} {γ : ℝ}
    (hu : HasPowerBound u (s + 2) γ) (a : ℝ) : HasPowerBound (fun x => T a (u x)) s γ := by
  have hlo := hasPowerBound_neighbors hu (neighborConstant_nonneg a) (fun n => -I * lower a n)
    (-1) (by norm_num) (by simpa [norm_mul] using norm_lower a)
  have hhi := hasPowerBound_neighbors hu (neighborConstant_nonneg a) (fun n => I * upper a n)
    1 (by norm_num) (by simpa [norm_mul] using norm_upper a)
  have hEq : (fun x => Fourier.T a (u x)) =
      fun x n => -I * lower a n * u x (n + -1) + I * upper a n * u x (n + 1) := by
    funext x n
    simp only [T_apply, sub_eq_add_neg]
  rw [hEq]
  exact hlo.add hhi

theorem HasPowerBound.F {u : ℝ → Modes} {s : ℕ} {γ : ℝ}
    (hu : HasPowerBound u (s + 4) γ) (a : ℝ) : HasPowerBound (fun x => F a (u x)) s γ := by
  have h : HasPowerBound u (s + 2) γ := by
    obtain ⟨C, hC, hu⟩ := hu
    exact ⟨C, hC, fun x hx n => le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_modeWeight n) (by omega)) (norm_nonneg _)) (hu x hx n)⟩
  exact (((hu.B a).T a).sub (h.T a)).sub ((hu.T a).diagonal a)


/-- All nonnegative integer polynomial weights, with constants allowed to depend on the weight. -/
def HasAllPowerBounds (u : ℝ → Modes) (γ : ℝ) : Prop := ∀ s : ℕ, HasPowerBound u s γ

theorem hasPowerBound_approximation (a : ℝ) (s : ℕ) :
    HasPowerBound (approximation a) s 0 := by
  have h0 : HasPowerBound (fun _ => e0) s 0 :=
    hasPowerBound_const_of_support e0 s 0 (coefficient_support a 0)
  have h1 : HasPowerBound (fun _ => coefficient a 1) s 0 :=
    hasPowerBound_const_of_support (coefficient a 1) s 1 (coefficient_support a 1)
  have h2 : HasPowerBound (fun _ => coefficient a 2) s 0 :=
    hasPowerBound_const_of_support (coefficient a 2) s 2 (coefficient_support a 2)
  have h3 : HasPowerBound (fun _ => coefficient a 3) s 0 :=
    hasPowerBound_const_of_support (coefficient a 3) s 3 (coefficient_support a 3)
  change HasPowerBound (fun x => e0 + (x : ℂ)⁻¹ • coefficient a 1 +
    ((x : ℂ)⁻¹) ^ 2 • coefficient a 2 + ((x : ℂ)⁻¹) ^ 3 • coefficient a 3) s 0
  simpa only [pow_one] using
    ((h0.add ((h1.inv_power_smul 1).mono_rate (by norm_num))).add
      ((h2.inv_power_smul 2).mono_rate (by norm_num))).add
      ((h3.inv_power_smul 3).mono_rate (by norm_num))

theorem hasPowerBound_forcing (a : ℝ) (s : ℕ) :
    HasPowerBound (fun _ => forcing a) s 0 :=
  hasPowerBound_const_of_support (forcing a) s 4 (forcing_support a)

/-- The source terms in the diagonal equation (20). -/
noncomputable def correctionSource (a : ℝ) (r : ℝ → Modes) (x : ℝ) : Modes :=
  ((x : ℂ)⁻¹) ^ 2 • F a (r x) + ((x : ℂ)⁻¹) ^ 4 • forcing a +
    ((x : ℂ)⁻¹) ^ 5 • T a (forcing a)

theorem hasPowerBound_correctionSource (a : ℝ) {r : ℝ → Modes} {η b : ℝ}
    (hr : HasAllPowerBounds r η) (hbη : b ≤ η + 2) (hb4 : b ≤ 4) (s : ℕ) :
    HasPowerBound (correctionSource a r) s b := by
  have hr₂ : HasPowerBound (fun x => ((x : ℂ)⁻¹) ^ 2 • F a (r x)) s b :=
    (((hr (s + 4)).F a).inv_power_smul 2).mono_rate (by exact_mod_cast hbη)
  have hg₄ : HasPowerBound (fun x => ((x : ℂ)⁻¹) ^ 4 • forcing a) s b :=
    ((hasPowerBound_forcing a s).inv_power_smul 4).mono_rate (by simpa using hb4)
  have hT₅ : HasPowerBound (fun x => ((x : ℂ)⁻¹) ^ 5 • T a (forcing a)) s b :=
    (((hasPowerBound_forcing a (s + 2)).T a).inv_power_smul 5).mono_rate (by norm_num; linarith)
  exact (hr₂.add hg₄).add hT₅

theorem hasPowerBound_corrected (a : ℝ) {r : ℝ → Modes} {η : ℝ}
    (hr : HasAllPowerBounds r η) (s : ℕ) : HasPowerBound (corrected a r) s η := by
  have h := (((hr (s + 2)).T a).inv_power_smul 1).mono_rate (by linarith : η ≤ η + (1 : ℕ))
  exact (hr s).add (by simpa only [pow_one] using h)

end SineBetaBKT.Fourier
