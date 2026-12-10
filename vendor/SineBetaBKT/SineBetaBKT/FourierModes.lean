module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The coordinatewise correction in arXiv:2610.13484v1, §3.2. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.Fourier

open Complex

abbrev Modes := ℤ → ℂ

noncomputable def decay (a : ℝ) : ℝ := 2 / a

noncomputable def index : Modes →ₗ[ℂ] Modes where
  toFun u n := (n : ℂ) * u n
  map_add' u v := by ext n; simp [mul_add]
  map_smul' c u := by ext n; simp; ring

noncomputable def lower (a : ℝ) (n : ℤ) : ℂ := (n : ℂ) * ((n : ℂ) + a) / a

noncomputable def upper (a : ℝ) (n : ℤ) : ℂ := (n : ℂ) * ((n : ℂ) - a) / a

noncomputable def diagonal (a : ℝ) : Modes →ₗ[ℂ] Modes where
  toFun u n := -(decay a : ℂ) * (n : ℂ) ^ 2 * u n
  map_add' u v := by ext n; simp [mul_add]
  map_smul' c u := by ext n; simp; ring

/-- The tridiagonal operator `B` in the moment hierarchy. -/
noncomputable def B (a : ℝ) : Modes →ₗ[ℂ] Modes where
  toFun u n := diagonal a u n + lower a n * u (n - 1) + upper a n * u (n + 1)
  map_add' u v := by ext n; simp [map_add, Pi.add_apply]; ring
  map_smul' c u := by ext n; simp [map_smul, Pi.smul_apply]; ring

/-- The off-diagonal correction from equation (14). -/
noncomputable def T (a : ℝ) : Modes →ₗ[ℂ] Modes where
  toFun u n := (-I * lower a n) * u (n - 1) + (I * upper a n) * u (n + 1)
  map_add' u v := by ext n; simp [Pi.add_apply]; ring
  map_smul' c u := by ext n; simp [Pi.smul_apply]; ring

theorem B_apply (a : ℝ) (u : Modes) (n : ℤ) :
    B a u n = diagonal a u n + lower a n * u (n - 1) + upper a n * u (n + 1) := rfl

theorem T_apply (a : ℝ) (u : Modes) (n : ℤ) :
    T a u n = (-I * lower a n) * u (n - 1) + (I * upper a n) * u (n + 1) := rfl

/-- The order-two operator in equation (15), with `diagonal = -p N²`. -/
noncomputable def F (a : ℝ) : Modes →ₗ[ℂ] Modes :=
  (T a).comp (B a) - T a - (diagonal a).comp (T a)

theorem correction_cancels (a : ℝ) (u : Modes) :
    B a u + I • (T a (index u) - index (T a u)) = diagonal a u := by
  ext n
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change diagonal a u n + lower a n * u (n - 1) + upper a n * u (n + 1) +
    I * ((-I * lower a n) * (((n - 1 : ℤ) : ℂ) * u (n - 1)) +
      (I * upper a n) * (((n + 1 : ℤ) : ℂ) * u (n + 1)) -
      (n : ℂ) * ((-I * lower a n) * u (n - 1) + (I * upper a n) * u (n + 1))) = _
  push_cast
  linear_combination (lower a n * u (n - 1) + upper a n * u (n + 1)) * Complex.I_sq

@[simp] theorem B_at_zero (a : ℝ) (u : Modes) : B a u 0 = 0 := by
  simp [B, diagonal, lower, upper]

@[simp] theorem T_at_zero (a : ℝ) (u : Modes) : T a u 0 = 0 := by
  simp [T, lower, upper]

noncomputable def momentSlope (a x : ℝ) (u : Modes) : Modes :=
  I • index u + (x : ℂ)⁻¹ • B a u

noncomputable def diagonalSlope (a x : ℝ) (u : Modes) : Modes :=
  I • index u + (x : ℂ)⁻¹ • diagonal a u

/-- The moment hierarchy (8), stated coordinatewise on the positive half-line. -/
def HasMomentHierarchy (a : ℝ) (q : ℝ → Modes) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ n : ℤ, HasDerivAt (fun y => q y n) (momentSlope a x (q x) n) x

noncomputable def e0 : Modes := fun n => if n = 0 then 1 else 0

/-- The finite coefficient recurrence in equation (19). -/
noncomputable def coefficient (a : ℝ) : ℕ → Modes
  | 0 => e0
  | j + 1 => fun n => I * (B a (coefficient a j) n + (j : ℂ) * coefficient a j n) / (n : ℂ)

@[simp] theorem coefficient_succ_at_zero (a : ℝ) (j : ℕ) : coefficient a (j + 1) 0 = 0 := by
  simp [coefficient]

theorem coefficient_support (a : ℝ) (j : ℕ) (n : ℤ)
    (hn : n < -(j : ℤ) ∨ (j : ℤ) < n) : coefficient a j n = 0 := by
  induction j generalizing n with
  | zero =>
      simp [coefficient, e0, show n ≠ 0 by omega]
  | succ j ih =>
      have hmid := ih n (by omega)
      have hlo := ih (n - 1) (by omega)
      have hhi := ih (n + 1) (by omega)
      simp [coefficient, B, diagonal, hmid, hlo, hhi]

theorem coefficient_recurrence (a : ℝ) (j : ℕ) :
    I • index (coefficient a (j + 1)) = -(B a (coefficient a j) + (j : ℂ) • coefficient a j) := by
  ext n
  by_cases hn : n = 0
  · subst n
    cases j <;> simp [index]
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  change I * ((n : ℂ) * (I * (B a (coefficient a j) n + (j : ℂ) * coefficient a j n) /
    (n : ℂ))) = -(B a (coefficient a j) n + (j : ℂ) * coefficient a j n)
  field_simp
  linear_combination (B a (coefficient a j) n + (j : ℂ) * coefficient a j n) * Complex.I_sq

/-- The explicit inverse-power approximation used before the correction. -/
noncomputable def approximation (a x : ℝ) : Modes :=
  e0 + (x : ℂ)⁻¹ • coefficient a 1 + ((x : ℂ)⁻¹) ^ 2 • coefficient a 2 +
    ((x : ℂ)⁻¹) ^ 3 • coefficient a 3

noncomputable def forcing (a : ℝ) : Modes := B a (coefficient a 3) + (3 : ℂ) • coefficient a 3

noncomputable def residual (a : ℝ) (q : ℝ → Modes) (x : ℝ) : Modes := q x - approximation a x

noncomputable def corrected (a : ℝ) (r : ℝ → Modes) (x : ℝ) : Modes :=
  r x + (x : ℂ)⁻¹ • T a (r x)

@[simp] theorem approximation_at_zero (a x : ℝ) : approximation a x 0 = 1 := by
  simp [approximation, e0]

@[simp] theorem forcing_at_zero (a : ℝ) : forcing a 0 = 0 := by
  simp [forcing]

theorem forcing_support (a : ℝ) (n : ℤ) (hn : n < -4 ∨ 4 < n) : forcing a n = 0 := by
  have hmid := coefficient_support a 3 n (by omega)
  have hlo := coefficient_support a 3 (n - 1) (by omega)
  have hhi := coefficient_support a 3 (n + 1) (by omega)
  simp [forcing, B, diagonal, hmid, hlo, hhi]

theorem corrected_at_zero (a : ℝ) (r : ℝ → Modes) (x : ℝ) : corrected a r x 0 = r x 0 := by
  simp [corrected]

private theorem hasDerivAt_inverse_realCast {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y : ℂ)⁻¹) (-((x : ℂ)⁻¹) ^ 2) x := by
  have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  simpa only [inv_pow, neg_div, one_div] using (h.fun_inv (ofReal_ne_zero.mpr hx))

private theorem approximationSlope (a x : ℝ) (n : ℤ) :
    momentSlope a x (approximation a x) n - ((x : ℂ)⁻¹) ^ 4 * forcing a n =
      -((x : ℂ)⁻¹) ^ 2 * coefficient a 1 n - 2 * ((x : ℂ)⁻¹) ^ 3 * coefficient a 2 n -
        3 * ((x : ℂ)⁻¹) ^ 4 * coefficient a 3 n := by
  have hz : I * index e0 n = 0 := by
    by_cases hn : n = 0 <;> simp [hn, index, e0]
  have h0 := congrFun (coefficient_recurrence a 0) n
  have h1 := congrFun (coefficient_recurrence a 1) n
  have h2 := congrFun (coefficient_recurrence a 2) n
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_zero, zero_mul,
    Nat.cast_one, one_mul, Nat.cast_ofNat, add_zero] at h0 h1 h2
  change I * index (coefficient a 1) n = -B a e0 n at h0
  simp only [momentSlope, approximation, forcing, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  -- The recurrence cancels all but the three differentiated terms and the final forcing.
  linear_combination hz + (x : ℂ)⁻¹ * h0 + ((x : ℂ)⁻¹) ^ 2 * h1 + ((x : ℂ)⁻¹) ^ 3 * h2

theorem hasDerivAt_approximation (a : ℝ) {x : ℝ} (hx : x ≠ 0) (n : ℤ) :
    HasDerivAt (fun y => approximation a y n)
      (momentSlope a x (approximation a x) n - ((x : ℂ)⁻¹) ^ 4 * forcing a n) x := by
  rw [approximationSlope]
  have hi := hasDerivAt_inverse_realCast hx
  convert (((hasDerivAt_const x (e0 n)).add (hi.mul_const (coefficient a 1 n))).add
    ((hi.fun_pow 2).mul_const (coefficient a 2 n))).add
      ((hi.fun_pow 3).mul_const (coefficient a 3 n)) using 1
  · rfl
  · norm_num
    ring

private theorem momentSlope_sub (a x : ℝ) (u v : Modes) (n : ℤ) :
    momentSlope a x (u - v) n = momentSlope a x u n - momentSlope a x v n := by
  simp only [momentSlope, map_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem hasDerivAt_residual {a : ℝ} {q : ℝ → Modes} (hq : HasMomentHierarchy a q)
    {x : ℝ} (hx : 0 < x) (n : ℤ) :
    HasDerivAt (fun y => residual a q y n)
      ((momentSlope a x (residual a q x) + ((x : ℂ)⁻¹) ^ 4 • forcing a) n) x := by
  have h : ((momentSlope a x (residual a q x) + ((x : ℂ)⁻¹) ^ 4 • forcing a) n) =
      momentSlope a x (q x) n -
        (momentSlope a x (approximation a x) n - ((x : ℂ)⁻¹) ^ 4 * forcing a n) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, residual, momentSlope_sub]
    ring
  rw [h]
  exact (hq x hx n).sub (hasDerivAt_approximation a hx.ne' n)

private theorem hasDerivAt_T (a : ℝ) {u : ℝ → Modes} {x : ℝ} {du : Modes} (n : ℤ)
    (h : ∀ k, HasDerivAt (fun y => u y k) (du k) x) :
    HasDerivAt (fun y => T a (u y) n) (T a du n) x :=
  ((h (n - 1)).const_mul (-I * lower a n)).add ((h (n + 1)).const_mul (I * upper a n))

private theorem correctedSlope (a x : ℝ) (u g : Modes) (n : ℤ) :
    let z := (x : ℂ)⁻¹
    let du := momentSlope a x u + z ^ 4 • g
    du n + (-z ^ 2 * T a u n + z * T a du n) =
      diagonalSlope a x (u + z • T a u) n + z ^ 2 * F a u n + z ^ 4 * g n +
        z ^ 5 * T a g n := by
  have hc := congrFun (correction_cancels a u) n
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
  dsimp only
  simp only [momentSlope, diagonalSlope, F, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (x : ℂ)⁻¹ * hc

/-- Equation (20), with the residual `r=q-Q` and its corrected version `w`. -/
theorem hasDerivAt_corrected {a : ℝ} {q : ℝ → Modes} (hq : HasMomentHierarchy a q)
    {x : ℝ} (hx : 0 < x) (n : ℤ) :
    HasDerivAt (fun y => corrected a (residual a q) y n)
      (diagonalSlope a x (corrected a (residual a q) x) n +
        ((x : ℂ)⁻¹) ^ 2 * F a (residual a q x) n + ((x : ℂ)⁻¹) ^ 4 * forcing a n +
        ((x : ℂ)⁻¹) ^ 5 * T a (forcing a) n) x := by
  have hr := hasDerivAt_residual hq hx
  have hT := hasDerivAt_T a n hr
  rw [show corrected a (residual a q) x =
    residual a q x + (x : ℂ)⁻¹ • T a (residual a q x) from rfl, ← correctedSlope]
  exact (hr n).add ((hasDerivAt_inverse_realCast hx.ne').mul hT)

end SineBetaBKT.Fourier
