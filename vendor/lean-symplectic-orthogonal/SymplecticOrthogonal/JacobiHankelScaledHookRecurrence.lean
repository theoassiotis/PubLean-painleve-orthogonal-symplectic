import SymplecticOrthogonal.JacobiHankelHookJets
import SymplecticOrthogonal.JacobiHankelScaledHookInitial

/-! Rank-scaled Jacobi hook recurrence, with a common factor of `N²`
removed from the nonempty hook jets. -/

open Finset Matrix ExchangeableArrays
open ExchangeableArrays.HankelAppendix
open SymplecticOrthogonal.JacobiHankelAppendix

namespace SymplecticOrthogonal

noncomputable section

/-- The rank-scaled hook numerator, with the same higher-time derivatives
as the individual determinants. Division by the first-time denominator
is accounted for separately in (66). -/
def jacobiScaledHookNumerator {k : ℕ} (N l : ℕ) (a b : ℝ)
    (n : Fin (k+1) → ℕ) (t : ℝ) (i : Fin l) : ℝ :=
  jacobiHankelFactorialCoeff n (jacobiHankelHookNumerator k N l a b (t/(N:ℝ)^2) i) /
    ((N:ℝ)^2)^(∑ q, n q)

/-- The consecutive hook block in scaled time, followed by a zero. -/
def jacobiScaledPaddedHookJet {k : ℕ} (N l d : ℕ) (a b : ℝ)
    (n : Fin k → ℕ) (t : ℝ) (i : Fin l) : ℝ :=
  jacobiHankelFactorialCoeff n (jacobiHankelPaddedHookDet
    (jacobiHankelEntrySeries k N a b (t/(N:ℝ)^2)) N l d i) /
      ((N:ℝ)^2)^(∑ q, n q) / (N:ℝ)^2

theorem jacobiScaledPaddedHookJet_eq {k : ℕ} (N l d : ℕ) (a b : ℝ)
    (n : Fin k → ℕ) (t : ℝ) (i : Fin l) :
    jacobiScaledPaddedHookJet N l d a b n t i =
      if hi : i.val+1 < l then jacobiScaledHookJet N a b n (l-1+d) ⟨i.val+d, by omega⟩ t
      else 0 := by
  unfold jacobiScaledPaddedHookJet jacobiScaledHookJet jacobiHankelPaddedHookDet
  split_ifs with hi
  · rfl
  · simp [jacobiHankelFactorialCoeff]

private theorem sum_update_sub_add {k : ℕ} (n : Fin k → ℕ) (q : Fin k) (d : ℕ) (h : d ≤ n q) :
    (∑ j, Function.update n q (n q-d) j) + d = ∑ j, n j := by
  classical
  rw [← sum_erase_add _ _ (mem_univ q), ← sum_erase_add _ n (mem_univ q), Function.update_self]
  have hS : (∑ i ∈ univ.erase q, Function.update n q (n q-d) i) = ∑ i ∈ univ.erase q, n i := by
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [hS]
  omega

set_option maxHeartbeats 1000000 in
/-- The rank-scaled form of (66), on the normalized nonempty hooks. The
powers of rank from lower higher-time orders cancel the corresponding
rank powers in inverse times in each overshoot term. -/
theorem jacobiScaledHookJet_recurrence (k N l : ℕ) (hN : 0 < N) (hl : 3 ≤ l)
    (a : ℝ) {b t : ℝ} (hb : -1 < b) (ht : 0 < t) (n : Fin (k+1) → ℕ) (i : Fin l) :
    jacobiScaledHookJet N a b n l i t =
      (N:ℝ)^2 * ((BAlgebra ℝ l).mulVec (fun j => deriv
        (fun u => jacobiScaledPaddedHookJet N l 0 a b n u j) t)) i +
      ∑ d ∈ range (n 0+1), ((-2 : ℝ)^d * ((n 0).descFactorial d : ℝ) / t^(d+1)) *
        jacobiScaledHookNumerator N l a b (Function.update n 0 (n 0-d)) t i := by
  let c := (N:ℝ)^2
  have hc : 0 < c := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  let m := ∑ q, n q
  let P (j : Fin l) (u : ℝ) := jacobiHankelFactorialCoeff n
    (jacobiHankelPaddedHookDet (jacobiHankelEntrySeries (k+1) N a b u) N l 0 j)
  have hs : 0 < t/c := div_pos ht hc
  have hlin : HasDerivAt (fun u : ℝ => u/c) (1/c) t := (hasDerivAt_id t).div_const c
  have hD : (fun j => deriv (P j) (t/c)) = (c^(m+2)) • fun j =>
      deriv (fun u => jacobiScaledPaddedHookJet N l 0 a b n u j) t := by
    funext j
    have hP := hasDerivAt_jacobiHankelFactorialCoeff_paddedHookDet (k+1) N l 0 a n j hb hs
    have hP' : HasDerivAt (P j) (deriv (P j) (t/c)) (t/c) := by
      rw [hP.deriv]
      exact hP
    have h := (((hP'.comp t hlin).div_const (c^m)).div_const c)
    change HasDerivAt (fun u => jacobiScaledPaddedHookJet N l 0 a b n u j)
      (deriv (P j) (t/c) * (1/c) / c^m / c) t at h
    rw [Pi.smul_apply, smul_eq_mul, h.deriv, pow_add, pow_two c]
    field_simp
  have hu := jacobiHankelHookVectorFactorial_recurrence k N l hN hl a hb hs n i
  dsimp only at hu
  change _ = ((BAlgebra ℝ l).mulVec (fun j => deriv (P j) (t/c))) i + _ at hu
  have h := congrArg (fun x : ℝ => x/c^m/c) hu
  change jacobiScaledHookJet N a b n l i t = (_ + _)/c^m/c at h
  rw [add_div, add_div, Finset.sum_div, Finset.sum_div] at h
  rw [h]
  apply congrArg₂ (· + ·)
  · rw [hD, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, pow_add, pow_two c]
    change _ = c * _
    field_simp
  · apply sum_congr rfl
    intro d hd
    let β := Function.update n 0 (n 0-d)
    have hdm : d ≤ n 0 := Nat.le_of_lt_succ (mem_range.mp hd)
    have hM : (∑ j, β j) + d = m := sum_update_sub_add n 0 d hdm
    unfold jacobiScaledHookNumerator
    change _ / (t/c)^(d+1) * _ / c^m / c = _ / t^(d+1) * (_ / c^(∑ j, β j))
    rw [← hM, pow_add c, div_pow, pow_succ c d]
    field_simp
    ring

end
end SymplecticOrthogonal
