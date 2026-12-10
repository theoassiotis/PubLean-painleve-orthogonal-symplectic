module

public import SineBetaBKT.FiniteEvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite vectors for the positive-mode truncation of the weighted hierarchy. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.FiniteEnergy

open scoped BigOperators

abbrev Coordinates (N : ℕ) := Fin (N + 1) → ℂ

/-- Extend the finite list by zero, for use with the coordinatewise estimates. -/
def extend {N : ℕ} (u : Coordinates N) (k : ℕ) : ℂ :=
  if h : k < N + 1 then u ⟨k, h⟩ else 0

@[simp] theorem extend_apply {N : ℕ} (u : Coordinates N) (i : Fin (N + 1)) :
    extend u i.val = u i := dite_eq_left i.isLt

@[simp] theorem extend_zero (N : ℕ) : extend (0 : Coordinates N) = 0 := by
  funext k
  by_cases hk : k < N + 1 <;> simp [extend, hk]

theorem normSq_nonneg (N : ℕ) (u : ℕ → ℂ) : 0 ≤ normSq N u :=
  Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg (u k))

theorem finiteNorm_nonneg (N : ℕ) (u : ℕ → ℂ) : 0 ≤ finiteNorm N u :=
  Real.sqrt_nonneg _

theorem sq_finiteNorm (N : ℕ) (u : ℕ → ℂ) : finiteNorm N u ^ 2 = normSq N u :=
  Real.sq_sqrt (normSq_nonneg N u)

theorem norm_le_finiteNorm {N k : ℕ} (hk : k ≤ N) (u : ℕ → ℂ) :
    ‖u k‖ ≤ finiteNorm N u := by
  have h := Finset.single_le_sum (f := fun i => Complex.normSq (u i))
    (fun i _ => Complex.normSq_nonneg (u i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h' : ‖u k‖ ^ 2 ≤ normSq N u := by
    simpa only [Complex.sq_norm, normSq] using h
  rw [← sq_finiteNorm] at h'
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (finiteNorm_nonneg _ _) h'

theorem finiteNorm_congr {N : ℕ} {u v : ℕ → ℂ} (h : ∀ k, k ≤ N → u k = v k) :
    finiteNorm N u = finiteNorm N v := by
  unfold finiteNorm normSq
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

theorem finiteNorm_eq_euclidean (N : ℕ) (u : ℕ → ℂ) :
    finiteNorm N u = ‖WithLp.toLp 2 (fun i : Fin (N + 1) => u i.val)‖ := by
  rw [EuclideanSpace.norm_eq, finiteNorm, normSq]
  simp only [Complex.sq_norm]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun k => Complex.normSq (u k)) (N + 1)).symm

theorem finiteNorm_add_le (N : ℕ) (u v : ℕ → ℂ) :
    finiteNorm N (fun k => u k + v k) ≤ finiteNorm N u + finiteNorm N v := by
  simp only [finiteNorm_eq_euclidean]
  exact norm_add_le (WithLp.toLp 2 (fun i : Fin (N + 1) => u i.val))
    (WithLp.toLp 2 (fun i : Fin (N + 1) => v i.val))

theorem finiteNorm_const_mul (N : ℕ) (c : ℂ) (u : ℕ → ℂ) :
    finiteNorm N (fun k => c * u k) = ‖c‖ * finiteNorm N u := by
  simp only [finiteNorm_eq_euclidean]
  exact norm_smul c (WithLp.toLp 2 (fun i : Fin (N + 1) => u i.val))

theorem continuousOn_finiteNorm {N : ℕ} {s : Set ℝ} {u : ℝ → ℕ → ℂ}
    (hu : ∀ k : ℕ, k ≤ N → ContinuousOn (fun x => u x k) s) :
    ContinuousOn (fun x => finiteNorm N (u x)) s := by
  unfold finiteNorm normSq
  apply Real.continuous_sqrt.comp_continuousOn
  apply continuousOn_finsetSum
  intro k hk
  exact Complex.continuous_normSq.comp_continuousOn
    (hu k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- On the continuation half-plane, the real part of the reciprocal lies in (0,1). -/
theorem inv_re_bounds {a : ℂ} (ha : 1 < a.re) :
    0 < a⁻¹.re ∧ a⁻¹.re < 1 := by
  rw [Complex.inv_re, Complex.normSq_apply]
  have hre : 0 < a.re := by linarith
  have hden : 0 < a.re * a.re + a.im * a.im :=
    add_pos_of_pos_of_nonneg (mul_pos hre hre) (mul_self_nonneg _)
  refine ⟨div_pos hre hden, (div_lt_iff₀ hden).2 ?_⟩
  have hsq : a.re < a.re * a.re := by simpa using mul_lt_mul_of_pos_right ha hre
  nlinarith [sq_nonneg a.im]

end SineBetaBKT.FiniteEnergy
