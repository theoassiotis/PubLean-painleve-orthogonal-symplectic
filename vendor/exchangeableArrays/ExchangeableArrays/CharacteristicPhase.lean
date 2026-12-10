module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! The complex phase and ordinary Leibniz formula used in Proposition 3.1. -/

public section

open Finset
open scoped BigOperators

namespace ExchangeableArrays

theorem iteratedDeriv_complex_exp_affine (a b : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Complex.exp (a * (t : ℂ) + b)) =
      fun t : ℝ => a ^ n * Complex.exp (a * (t : ℂ) + b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hcast : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
      change HasDerivAt (⇑Complex.ofRealCLM) 1 t
      simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
    have haff : HasDerivAt (fun u : ℝ => a * (u : ℂ) + b) a t := by
      simpa using (hcast.const_mul a).add_const b
    rw [(haff.cexp.const_mul (a ^ n)).deriv, pow_succ]
    ring

theorem iteratedDeriv_real_to_complex {f : ℝ → ℝ} {n : ℕ} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) :
    iteratedDeriv n (fun u : ℝ => (f u : ℂ)) t =
      (↑(iteratedDeriv n f t : ℝ) : ℂ) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact DFunLike.congr_fun (Complex.ofRealCLM.iteratedFDeriv_comp_left hf le_rfl) (fun _ => 1)

/-- The finite convolution for multiplying the real characteristic polynomial
by its affine phase. The derivative is with respect to the real source angle. -/
theorem iteratedDeriv_complex_phase_zero {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ n f) (a b : ℂ) :
    iteratedDeriv n (fun t : ℝ => Complex.exp (a * (t : ℂ) + b) * (f t : ℂ)) 0 =
      Complex.exp b * ∑ j ∈ range (n + 1), (n.choose j : ℂ) * a ^ j *
        (↑(iteratedDeriv (n - j) f (0 : ℝ) : ℝ) : ℂ) := by
  have hreal : ContDiff ℝ n (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hphase : ContDiff ℝ n (fun t : ℝ => Complex.exp (a * (t : ℂ) + b)) :=
    ((contDiff_const.mul hreal).add contDiff_const).cexp
  have hcast : ContDiff ℝ n (fun t => (f t : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  rw [iteratedDeriv_fun_mul hphase.contDiffAt hcast.contDiffAt, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjn : n - j ≤ n := Nat.sub_le _ _
  rw [iteratedDeriv_complex_exp_affine, iteratedDeriv_real_to_complex
    (hf.contDiffAt.of_le (mod_cast hjn))]
  simp only [Complex.ofReal_zero, mul_zero, zero_add]
  ring

end ExchangeableArrays
