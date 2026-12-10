import SymplecticOrthogonal.JacobiHankelHookEvolution
import SymplecticOrthogonal.JacobiHankelHookMatrices
import SymplecticOrthogonal.JacobiHankelJetOperators

/-! The coefficient form of the shifted-Hankel recurrence in §4.3. -/

open Finset Matrix ExchangeableArrays MvPowerSeries
open ExchangeableArrays.HankelAppendix
open SymplecticOrthogonal.JacobiHankelAppendix

namespace SymplecticOrthogonal

noncomputable section

/-- The consecutive hook determinant vector with one final zero. -/
def jacobiHankelPaddedHookDet {R : Type*} [CommRing R]
    (E : ℕ → R) (N l d : ℕ) (i : Fin l) : R :=
  if hi : i.val+1 < l then hankelHookDet E N (l-1+d) ⟨i.val+d, by omega⟩
  else 0

/-- The first-time derivative of a padded hook coefficient gives the
translated trace, with the Laplace sign. -/
theorem hasDerivAt_jacobiHankelFactorialCoeff_paddedHookDet (k N l d : ℕ)
    (a : ℝ) {b t : ℝ} (n : Fin k → ℕ) (i : Fin l) (hb : -1 < b) (ht : 0 < t) :
    HasDerivAt (fun u => jacobiHankelFactorialCoeff n
      (jacobiHankelPaddedHookDet (jacobiHankelEntrySeries k N a b u) N l d i))
      (-jacobiHankelFactorialCoeff n (paddedHookTrace (jacobiHankelEntrySeries k N a b t)
        N l d 1 i)) t := by
  by_cases hi : i.val+1 < l
  · simpa only [jacobiHankelPaddedHookDet, paddedHookTrace, dite_eq_left hi, hankelHookDet,
      hankelHookTrace, jacobiHankelFactorialCoeff, mul_neg] using
      (hasDerivAt_coeff_shiftedHankelDet_jacobiHankelEntrySeries k N a
        (hookHankelPartition (l-1+d) (i.val+d+1) (by omega) (by omega))
        (jacobiHankelMultiIndex n) hb ht).const_mul (∏ q, ((n q).factorial : ℝ))
  · simp only [jacobiHankelPaddedHookDet, paddedHookTrace, dite_eq_right hi,
      jacobiHankelFactorialCoeff, map_zero, mul_zero, neg_zero]
    exact hasDerivAt_const t _

/-- Formal partial differentiation of a padded hook determinant gives
the corresponding padded higher shifted trace. -/
theorem pderiv_jacobiHankelPaddedHookDet (k N l d : ℕ) (a b t : ℝ)
    (q : Fin k) (i : Fin l) :
    let E := jacobiHankelEntrySeries k N a b t
    pderiv q (jacobiHankelPaddedHookDet E N l d i) = paddedHookTrace E N l d (q.val+2) i := by
  dsimp only
  by_cases hi : i.val+1 < l
  · simpa only [jacobiHankelPaddedHookDet, paddedHookTrace, dite_eq_left hi, hankelHookDet,
      hankelHookTrace] using pderiv_shiftedHankelDet_jacobiHankelEntrySeries k N a b t
        (hookHankelPartition (l-1+d) (i.val+d+1) (by omega) (by omega)) q
  · simp only [jacobiHankelPaddedHookDet, paddedHookTrace, dite_eq_right hi, map_zero]

/-- The numerator in Proposition 4.9, using the paper's two lower
Jacobi matrices and collecting adjacent higher translations by time. -/
def jacobiHankelHookNumerator (k N l : ℕ) (a b t : ℝ) :
    Fin l → MvPowerSeries (Fin (k+1)) ℝ :=
  let S := MvPowerSeries (Fin (k+1)) ℝ
  let E := jacobiHankelEntrySeries (k+1) N a b t
  let H := hankelHookDet E N
  let V := jacobiHankelHigherHookVector E N l
  (jacobiHankelP2 S l N (C a) (C b)).mulVec (H (l-2)) +
    ((C t : S) • Q1Algebra S l + jacobiHankelP0 S l (C a)).mulVec (H (l-1)) +
    ((C 2 * X 0) : S) • V 1 +
    ∑ q : Fin k, (C ((q.val+3 : ℕ) : ℝ) * X q.succ) • (V (q.val+2) - V (q.val+1))

set_option maxHeartbeats 1000000 in
theorem jacobiHankelHookNumerator_eq (k N l : ℕ) (hN : 0 < N) (hl : 3 ≤ l)
    (a : ℝ) {b t : ℝ} (hb : -1 < b) (ht : 0 < t) :
    let S := MvPowerSeries (Fin (k+1)) ℝ
    let E := jacobiHankelEntrySeries (k+1) N a b t
    (C t + C 2 * X 0 : S) • (hankelHookDet E N l + (BAlgebra S l).mulVec
      (paddedHookTrace E N l 0 1)) = jacobiHankelHookNumerator k N l a b t := by
  dsimp only
  unfold jacobiHankelHookNumerator
  dsimp only
  rw [jacobiHankelP0_add_time, jacobiHankelP2,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  have h := jacobiHankelHookVector_recurrence k N l hN hl a hb ht
  dsimp only at h
  have hMap : algebraMap ℚ (MvPowerSeries (Fin (k+1)) ℝ) (2*(N : ℚ)) =
      C (2*(N : ℝ)) := by rw [map_mul, map_ofNat, map_natCast, map_mul, map_ofNat, map_natCast]
  have h₂ : (C (a + 2*(N : ℝ) + b - 1) : MvPowerSeries (Fin (k+1)) ℝ) =
      C a + C (2*(N : ℝ)) + C b - 1 := by simp only [map_add, map_sub, map_one]
  have h₁ : (C (t-a-2*(N : ℝ)+1) : MvPowerSeries (Fin (k+1)) ℝ) =
      C t - C a - C (2*(N : ℝ)) + 1 := by simp only [map_add, map_sub, map_one]
  rw [hMap, ← h₂, ← h₁]
  simpa only [add_assoc] using h

private theorem jacobiHankelFactorialCoeff_rat_mulVec {k m n : ℕ}
    (α : Fin k → ℕ) (M : Matrix (Fin m) (Fin n) ℚ)
    (v : Fin n → MvPowerSeries (Fin k) ℝ) (i : Fin m) :
    jacobiHankelFactorialCoeff α (((M.map (algebraMap ℚ (MvPowerSeries (Fin k) ℝ))).mulVec v) i) =
      ((M.map (algebraMap ℚ ℝ)).mulVec (fun j => jacobiHankelFactorialCoeff α (v j))) i := by
  rw [← jacobiHankelFactorialCoeffLinearMap_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
    MvPowerSeries.algebraMap_apply, jacobiHankelFactorialCoeffLinearMap_apply,
    jacobiHankelFactorialCoeff_C_mul]

/-- Equation (66) in unscaled time. The overshoot coefficients are the
falling factorials from the Leibniz rule, and the first derivative acts
on the entire lower hook vector with its final zero. -/
theorem jacobiHankelHookVectorFactorial_recurrence (k N l : ℕ) (hN : 0 < N) (hl : 3 ≤ l)
    (a : ℝ) {b t : ℝ} (hb : -1 < b) (ht : 0 < t) (n : Fin (k+1) → ℕ) (i : Fin l) :
    let E := jacobiHankelEntrySeries (k+1) N a b t
    jacobiHankelFactorialCoeff n (hankelHookDet E N l i) =
      ((BAlgebra ℝ l).mulVec (fun j => deriv (fun u => jacobiHankelFactorialCoeff n
        (jacobiHankelPaddedHookDet (jacobiHankelEntrySeries (k+1) N a b u) N l 0 j)) t)) i +
      ∑ d ∈ range (n 0 + 1), ((-2 : ℝ)^d * ((n 0).descFactorial d : ℝ) / t^(d+1)) *
        jacobiHankelFactorialCoeff (Function.update n 0 (n 0-d))
          (jacobiHankelHookNumerator k N l a b t i) := by
  dsimp only
  have h := congrFun (jacobiHankelHookNumerator_eq k N l hN hl a hb ht) i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h
  have hc := jacobiHankelFactorialCoeff_linearDenominator n 0 t 2 ht.ne' _ _ h
  rw [← jacobiHankelFactorialCoeffLinearMap_apply n, map_add] at hc
  simp only [jacobiHankelFactorialCoeffLinearMap_apply] at hc
  rw [BAlgebra, jacobiHankelFactorialCoeff_rat_mulVec, ← BAlgebra] at hc
  have hv : (fun j => jacobiHankelFactorialCoeff n (paddedHookTrace
      (jacobiHankelEntrySeries (k+1) N a b t) N l 0 1 j)) = -fun j => deriv
        (fun u => jacobiHankelFactorialCoeff n
          (jacobiHankelPaddedHookDet (jacobiHankelEntrySeries (k+1) N a b u) N l 0 j)) t := by
    funext j
    rw [Pi.neg_apply, (hasDerivAt_jacobiHankelFactorialCoeff_paddedHookDet (k+1) N l 0
      a n j hb ht).deriv, neg_neg]
  rw [hv, Matrix.mulVec_neg, Pi.neg_apply] at hc
  rw [← sub_eq_add_neg] at hc
  exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)

end
end SymplecticOrthogonal
