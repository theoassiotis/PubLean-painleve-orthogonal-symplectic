module

public import SymplecticOrthogonal.JacobiHankelHookInitial
public import ExchangeableArrays.HankelHookExpansions
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! The rank-scaled initial conditions (67) for empty and small Jacobi hooks. -/

open ExchangeableArrays Finset MvPowerSeries
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The empty-partition mixed jet, with every time scaled by `N⁻²`. -/
def jacobiScaledEmptyJet {k : ℕ} (N : ℕ) (a b : ℝ) (n : Fin k → ℕ) (t : ℝ) : ℝ :=
  jacobiHankelFactorialCoeff n
    (shiftedHankelDet (jacobiHankelEntrySeries k N a b (t / (N : ℝ) ^ 2)) N emptyHankelPartition) /
    ((N : ℝ) ^ 2) ^ (∑ q, n q)

/-- The mixed jet of a nonempty hook, with an additional normalization by `N²`. -/
def jacobiScaledHookJet {k : ℕ} (N : ℕ) (a b : ℝ) (n : Fin k → ℕ)
    (l : ℕ) (i : Fin l) (t : ℝ) : ℝ :=
  jacobiHankelFactorialCoeff n
    (hankelHookDet (jacobiHankelEntrySeries k N a b (t / (N : ℝ) ^ 2)) N l i) /
    ((N : ℝ) ^ 2) ^ (∑ q, n q) / (N : ℝ) ^ 2

/-- The empty jet equals the mixed numerator of Proposition 4.1
with its finite-rank normalization. -/
theorem jacobiScaledEmptyJet_eq_mixedHankel {k : ℕ} (N : ℕ) (a b : ℝ)
    (n : Fin k → ℕ) (t : ℝ) :
    jacobiScaledEmptyJet N a b n t =
      jacobiMixedHankel N a b (t / (N : ℝ) ^ 2) n / (N : ℝ) ^ (2 * ∑ q, n q) := by
  have hlen : emptyHankelPartition.length ≤ N := by simp [HankelPartition.length, emptyHankelPartition]
  unfold jacobiScaledEmptyJet
  rw [← jacobiHankelSeriesDet_eq_partition k N a b _ emptyHankelPartition hlen]
  simp only [HankelPartition.part, emptyHankelPartition, List.getElem?_nil, Option.getD_none]
  rw [jacobiHankelFactorialCoeff_seriesDet_unshifted, pow_mul]

private theorem iteratedDeriv_scaledTime (F : ℝ → ℝ) (c : ℝ) (m : ℕ) :
    iteratedDeriv m (fun t => F (t / c)) = fun t => (c⁻¹) ^ m * iteratedDeriv m F (t / c) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [iteratedDeriv_succ, ih, deriv_const_mul_field']
      have hf : (fun t => iteratedDeriv m F (t / c)) =
          (iteratedDeriv m F <| c⁻¹ * ·) := by
        funext t
        exact congrArg (iteratedDeriv m F) (div_eq_inv_mul t c)
      funext t
      rw [hf, iteratedDeriv_succ, deriv_comp_mul_left, smul_eq_mul, pow_succ, mul_assoc,
        div_eq_inv_mul]

private theorem deriv_jacobiHankelFactorialCoeff_empty {k N : ℕ} (a : ℝ) {b s : ℝ}
    (n : Fin k → ℕ) (hb : -1 < b) (hs : 0 < s) :
    deriv (fun t => jacobiHankelFactorialCoeff n (shiftedHankelDet
      (jacobiHankelEntrySeries k N a b t) N emptyHankelPartition)) s =
      -jacobiHankelFactorialCoeff n (hankelHookDet (jacobiHankelEntrySeries k N a b s) N 1 0) := by
  have h := (hasDerivAt_coeff_shiftedHankelDet_jacobiHankelEntrySeries k N a emptyHankelPartition
    (jacobiHankelMultiIndex n) hb hs).const_mul (∏ q, ((n q).factorial : ℝ))
  simpa only [jacobiHankelFactorialCoeff, shiftedHankelTrace_empty_one_eq_hook, hankelHookDet,
    Fin.val_zero, zero_add, mul_neg] using h.deriv

/-- The scaled size-one hook is minus the first real time derivative. -/
theorem jacobiScaledHookJet_one {k N : ℕ} (hN : 0 < N) (a : ℝ) {b t : ℝ}
    (n : Fin k → ℕ) (hb : -1 < b) (ht : 0 < t) :
    jacobiScaledHookJet N a b n 1 0 t = -deriv (jacobiScaledEmptyJet N a b n) t := by
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hs := div_pos ht (pow_pos hn 2)
  let U (s : ℝ) := jacobiHankelFactorialCoeff n (shiftedHankelDet
    (jacobiHankelEntrySeries k N a b s) N emptyHankelPartition)
  let c := (N : ℝ) ^ 2
  have hG : jacobiScaledEmptyJet N a b n = fun u => U (u / c) / c ^ (∑ q, n q) := rfl
  have hD : deriv U (t / c) = -jacobiHankelFactorialCoeff n
      (hankelHookDet (jacobiHankelEntrySeries k N a b (t / c)) N 1 0) :=
    deriv_jacobiHankelFactorialCoeff_empty a n hb hs
  rw [hG, deriv_div_const, ← iteratedDeriv_one, iteratedDeriv_scaledTime U c 1]
  simp only [pow_one, iteratedDeriv_one]
  rw [hD, jacobiScaledHookJet]
  change jacobiHankelFactorialCoeff n (hankelHookDet
      (jacobiHankelEntrySeries k N a b (t / c)) N 1 0) / c ^ (∑ q, n q) / c = _
  ring

private theorem sum_hankelMarks_inc {k : ℕ} (n : Fin k → ℕ) (q : Fin k) :
    (∑ i, (n i + if i = q then 1 else 0)) = (∑ i, n i) + 1 := by
  rw [sum_add_distrib]
  simp

/-- The two size-two scaled hooks in (67). The second Jacobi time is
coordinate zero of the higher-time jet. -/
theorem jacobiScaledHookJet_two {k N : ℕ} (hN : 0 < N) (a : ℝ) {b t : ℝ}
    (n : Fin (k + 1) → ℕ) (hb : -1 < b) (ht : 0 < t) :
    let inc := fun i => n i + if i = 0 then 1 else 0
    let G := jacobiScaledEmptyJet N a b
    let A := (N : ℝ) ^ 2 * iteratedDeriv 2 (G n) t
    jacobiScaledHookJet N a b n 2 0 t = (A + G inc t) / 2 ∧
    jacobiScaledHookJet N a b n 2 1 t = (A - G inc t) / 2 := by
  dsimp only
  let c := (N : ℝ) ^ 2
  let s := t / c
  let D (u : ℝ) := shiftedHankelDet (jacobiHankelEntrySeries (k + 1) N a b u) N emptyHankelPartition
  let U (u : ℝ) := jacobiHankelFactorialCoeff n (D u)
  let inc : Fin (k + 1) → ℕ := fun i => n i + if i = 0 then 1 else 0
  let W := ∑ i, n i
  have hc : 0 < c := pow_pos (by exact_mod_cast hN) 2
  have hs : 0 < s := div_pos ht hc
  have hG : jacobiScaledEmptyJet N a b n = fun u => U (u / c) / c ^ W := rfl
  have hSecond : c * iteratedDeriv 2 (jacobiScaledEmptyJet N a b n) t =
      iteratedDeriv 2 U s / c ^ W / c := by
    rw [hG, iteratedDeriv_div_const, iteratedDeriv_scaledTime]
    change c * (c⁻¹ ^ 2 * iteratedDeriv 2 U s / c ^ W) = iteratedDeriv 2 U s / c ^ W / c
    field_simp
  have hInc : jacobiScaledEmptyJet N a b inc t =
      jacobiHankelFactorialCoeff n (pderiv 0 (D s)) / c ^ W / c := by
    rw [jacobiHankelFactorialCoeff_pderiv]
    change jacobiHankelFactorialCoeff inc (D s) / c ^ (∑ i, inc i) = _
    rw [show (∑ i, inc i) = W + 1 from sum_hankelMarks_inc n 0, pow_succ, div_div]
  have h := jacobiHankel_sizeTwoHook_coeff (k+1) N a 0 (by rfl)
    (jacobiHankelMultiIndex n) hb hs
  dsimp only at h
  change _ = (c * iteratedDeriv 2 (jacobiScaledEmptyJet N a b n) t +
      jacobiScaledEmptyJet N a b inc t) / 2 ∧
    _ = (c * iteratedDeriv 2 (jacobiScaledEmptyJet N a b n) t -
      jacobiScaledEmptyJet N a b inc t) / 2
  rw [hSecond, hInc]
  constructor
  · change jacobiHankelFactorialCoeff n (hankelHookDet
        (jacobiHankelEntrySeries (k+1) N a b s) N 2 0) / c ^ W / c = _
    unfold U jacobiHankelFactorialCoeff
    rw [iteratedDeriv_const_mul_field]
    simp only [hankelHookDet, Fin.val_zero, zero_add]
    rw [h.1]
    ring
  · change jacobiHankelFactorialCoeff n (hankelHookDet
        (jacobiHankelEntrySeries (k+1) N a b s) N 2 1) / c ^ W / c = _
    unfold U jacobiHankelFactorialCoeff
    rw [iteratedDeriv_const_mul_field]
    simp only [hankelHookDet, Fin.val_one, Nat.one_add]
    rw [h.2]
    ring

end SymplecticOrthogonal
