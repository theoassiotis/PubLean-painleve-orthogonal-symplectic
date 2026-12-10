import ExchangeableArrays.HankelHookVectorRecurrence
import ExchangeableArrays.HankelHookCoefficientRecurrence
import ExchangeableArrays.HankelWeightedAppendixTraceProducts
import ExchangeableArrays.HankelHookAnalyticDerivatives

/-! Transport of the analytic hook recurrence to its higher-time coefficients. -/

noncomputable section

open Finset MvPowerSeries
open scoped BigOperators

namespace ExchangeableArrays.HankelAppendix

private def ringHankelStepCoefficient {R : Type*} [CommRing R] (k : ℕ)
    (z : Fin (k+1) → R) : FormalHankelStep k → R :=
  Sum.elim
    (fun j => ((j.castSucc.val+2 : ℕ) : R)*z j.castSucc -
      ((j.succ.val+2 : ℕ) : R)*z j.succ)
    (fun _ => ((k+2 : ℕ) : R)*z (Fin.last k))

private theorem map_ringHankelStepCoefficient {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k : ℕ) (z : Fin (k+1) → R) (j : FormalHankelStep k) :
    f (ringHankelStepCoefficient k z j) = ringHankelStepCoefficient k (fun q => f (z q)) j := by
  cases j <;> simp [ringHankelStepCoefficient, map_ofNat]

private theorem ringHankelStepCoefficient_formal (k : ℕ) :
    ringHankelStepCoefficient k (X : Fin (k+1) → MvPowerSeries (Fin (k+1)) ℂ) =
      formalHankelStepCoefficient k := by
  funext j
  cases j <;> simp [ringHankelStepCoefficient, formalHankelStepCoefficient, formalTimeMonomial]

/-- Transfer a globally cleared analytic hook recurrence to the formal
Laguerre expansion, with the same Appendix matrices. -/
theorem integerLaguerreFormalHookVector_cleared_of_analytic (k N d l : ℕ) (hN : 0 < N) (t : ℂ)
    (h : ∀ z : Fin (k+1) → ℂ,
      let ψ := fun m => integerLaguerreSeries (k+1) N d m t z
      let s := (d : ℂ)+1-(N : ℂ)
      (2*(t+z 0)) • (hankelHookDet ψ N l + appendixMulVec (B l) (paddedHookTrace ψ N l 0 1)) =
        hookVectorNumerator ψ N l s t (formalHankelStepShift k) (analyticHankelStepCoefficient k z)) :
    let ψ := fun m => integerLaguerreJet (k+1) N d m t
    let s := (d : ℂ)+1-(N : ℂ)
    formalHankelTimeDenominator k t •
      (hankelHookDet ψ N l + appendixMulVec (B l) (paddedHookTrace ψ N l 0 1)) =
      hookVectorNumerator ψ N l s t (formalHankelStepShift k) (formalHankelStepCoefficient k) := by
  dsimp only
  funext i
  let s := (d : ℂ)+1-(N : ℂ)
  let a : LaguerreTimePolynomial (k+1) := MvPolynomial.C (2*t)+2*laguerreTimeVariable 0
  let P := a*(hankelHookDet (laguerreTimeEntry) N l i +
    appendixMulVec (B l) (paddedHookTrace laguerreTimeEntry N l 0 1) i)
  let Q := hookVectorNumerator laguerreTimeEntry N l s t (formalHankelStepShift k)
    (ringHankelStepCoefficient k laguerreTimeVariable) i
  have hA (z : Fin (k+1) → ℂ) (c : ℂ) :
      laguerreTimeAnalyticEval (k+1) N d t z (algebraMap ℂ (LaguerreTimePolynomial (k+1)) c) =
        algebraMap ℂ ℂ c := by
    simp
  let E := (laguerreTimeFormalEval (k+1) N d t).toRingHom
  have hF (c : ℂ) : E (algebraMap ℂ (LaguerreTimePolynomial (k+1)) c) = algebraMap ℂ _ c :=
    (laguerreTimeFormalEval (k+1) N d t).commutes c
  have hC (c : ℂ) : E (MvPolynomial.C c) = C c := laguerreTimeFormalEval_C _ _ _ _ _
  have hEntry (m : ℕ) : E (laguerreTimeEntry m) = integerLaguerreJet (k+1) N d m t :=
    laguerreTimeFormalEval_entry _ _ _ _ _
  have hVar (j : Fin (k+1)) : E (laguerreTimeVariable j) = X j :=
    laguerreTimeFormalEval_variable _ _ _ _ _
  have hPQ : ∀ z, laguerreTimeAnalyticEval (k+1) N d t z P =
      laguerreTimeAnalyticEval (k+1) N d t z Q := by
    intro z
    have hz := congrFun (h z) i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hz
    simp only [P, Q, a, map_add, map_mul, map_ofNat, laguerreTimeAnalyticEval_C,
      laguerreTimeAnalyticEval_entry, laguerreTimeAnalyticEval_variable, map_hankelHookDet,
      map_appendixMulVec _ (hA z), map_paddedHookTrace, map_hookVectorNumerator _ (hA z),
      map_ringHankelStepCoefficient]
    rw [show 2*t+2*z 0 = 2*(t+z 0) by ring]
    exact hz
  have hEq := formalEval_eq_of_forall_analyticEval (k+1) N d hN t P Q hPQ
  change E P = E Q at hEq
  simp only [P, Q, a, map_add, map_mul, map_ofNat, hC, hEntry, hVar,
    map_hankelHookDet, map_appendixMulVec E hF, map_paddedHookTrace, map_hookVectorNumerator E hF,
    map_ringHankelStepCoefficient, ringHankelStepCoefficient_formal] at hEq
  simpa only [formalHankelTimeDenominator, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, map_ofNat] using hEq

/-- Proposition 4.11 on the actual analytic entries. The denominator is
cleared, so the identity also holds when `t+z 0=0`. -/
theorem integerLaguerreAnalyticHookVector_cleared (k N d l : ℕ) (hN : 0 < N)
    (hl : 3 ≤ l) (t : ℂ) (z : Fin (k+1) → ℂ) :
    let ψ := fun m => integerLaguerreSeries (k+1) N d m t z
    let s := (d : ℂ)+1-(N : ℂ)
    (2*(t+z 0)) • (hankelHookDet ψ N l + appendixMulVec (B l) (paddedHookTrace ψ N l 0 1)) =
      hookVectorNumerator ψ N l s t (formalHankelStepShift k) (analyticHankelStepCoefficient k z) := by
  let ψ := fun m => integerLaguerreSeries (k+1) N d m t z
  simpa only [appendixMulVec_complex] using
    shiftedHankelHookVector_cleared_of_weightedProducts ψ N l hl (2*(t+z 0))
      ((d : ℂ)+1-(N : ℂ)) t (formalHankelStepShift k) (analyticHankelStepCoefficient k z)
      (fun lam r => integerLaguerreAnalyticTrace_recurrence k N d r hN lam t z)
      (B_mulVec_weightedRLower_one_eq_tildeQ1 ψ N hN l (by omega))
      (B_mulVec_weightedRLower_two_eq_tildeQ2 ψ N hN l hl)

/-- The derivative form of Proposition 4.11. The step sum contains one
term for each adjacent difference and one for the final time. -/
theorem integerLaguerreAnalyticHookVector_eq_partials (k N d l : ℕ) (hN : 0 < N)
    (hl : 3 ≤ l) (t : ℂ) (z : Fin (k+1) → ℂ) (htz : t+z 0 ≠ 0) :
    let ψ := fun m => integerLaguerreSeries (k+1) N d m t z
    let s := (d : ℂ)+1-(N : ℂ)
    let A := 2*(t+z 0)
    let U r := (-(N : ℂ)/2) • analyticPaddedHookFirstPartial (k+2) N d l r t z +
      ((N : ℂ)/2) • analyticPaddedHookVector (k+2) N d l r t z
    let W r h := analyticPaddedHookHigherPartial (k+2) N d l r h t z
    let V r := (-1 : ℂ)^r • U r + (N : ℂ) • W 0 (r+1) +
      (N : ℂ) • ∑ h ∈ Icc 2 r, (-1 : ℂ)^(h+r+1) • W (r+1-h) h
    hankelHookDet ψ N l = -(B l).mulVec (U 0) + A⁻¹ • (
      (2*t) • (Q1 l).mulVec (hankelHookDet ψ N (l-1)) +
      (N : ℂ) • (Q0 l s).mulVec (hankelHookDet ψ N (l-1)) +
      (N : ℂ) • (Q2 l N s).mulVec (hankelHookDet ψ N (l-2)) +
      ∑ j : FormalHankelStep k, analyticHankelStepCoefficient k z j •
        ((-1 : ℂ)^(formalHankelStepShift k j) •
          (higherQ l (formalHankelStepShift k j)).mulVec
            (hankelHookDet ψ N (l+formalHankelStepShift k j)) +
          (B l).mulVec (V (formalHankelStepShift k j)))) := by
  dsimp only
  let a : ℂ := 2*(t+z 0)
  have ha : a ≠ 0 := mul_ne_zero (by norm_num) htz
  have h := integerLaguerreAnalyticHookVector_cleared k N d l hN hl t z
  dsimp only at h
  have h' := congrArg (fun v : Fin l → ℂ => a⁻¹ • v) h
  change a⁻¹ • (a • _) = _ at h'
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h'
  have hT := paddedHookTrace_one_eq_analyticPartial (k+2) N d l 0 hN t z
  have hStar (j : FormalHankelStep k) :=
    RStar_eq_analyticPartials (k+2) N d l (formalHankelStepShift k j) hN
      (by cases j <;> simp [formalHankelStepShift])
      (by cases j <;> simp [formalHankelStepShift]) t z
  dsimp only at hT hStar
  change paddedHookTrace (fun m => integerLaguerreSeries (k+1) N d m t z) N l 0 1 = _ at hT
  have hStar' (j : FormalHankelStep k) :
      RStar (fun m => integerLaguerreSeries (k+1) N d m t z) N l (formalHankelStepShift k j) = _ := hStar j
  simp only [appendixMulVec_complex, hookVectorNumerator, Algebra.algebraMap_self,
    RingHom.id_apply, hT] at h'
  simp_rw [hStar'] at h'
  simpa only [sub_eq_add_neg, add_comm] using eq_sub_of_add_eq h'

/-- Proposition 4.11 on the formal higher-time expansion of the actual
Laguerre determinants. -/
theorem integerLaguerreFormalHookVector_cleared (k N d l : ℕ) (hN : 0 < N)
    (hl : 3 ≤ l) (t : ℂ) :
    let ψ := fun m => integerLaguerreJet (k+1) N d m t
    let s := (d : ℂ)+1-(N : ℂ)
    formalHankelTimeDenominator k t •
      (hankelHookDet ψ N l + appendixMulVec (B l) (paddedHookTrace ψ N l 0 1)) =
      hookVectorNumerator ψ N l s t (formalHankelStepShift k) (formalHankelStepCoefficient k) :=
  integerLaguerreFormalHookVector_cleared_of_analytic k N d l hN t
    (fun z => integerLaguerreAnalyticHookVector_cleared k N d l hN hl t z)

/-- Equation (54) on each hook coordinate, with the numerator of the source
recurrence and its factorial-normalized coefficient. -/
theorem integerLaguerreFormalHookCoefficients_eq (k N d l : ℕ) (hN : 0 < N)
    (hl : 3 ≤ l) (t : ℂ) (ht : t ≠ 0) (α : Fin (k+1) →₀ ℕ) (i : Fin l) :
    let ψ := fun m => integerLaguerreJet (k+1) N d m t
    let s := (d : ℂ)+1-(N : ℂ)
    let V := hookVectorNumerator ψ N l s t (formalHankelStepShift k) (formalHankelStepCoefficient k) i
    factorialNormalizedCoeff α (hankelHookDet ψ N l i) =
      -factorialNormalizedCoeff α (appendixMulVec (B l) (paddedHookTrace ψ N l 0 1) i) +
        ∑ n₂ ∈ range (α 0 + 1),
          (-1 : ℂ)^(α 0-n₂) * ((α 0).choose (α 0-n₂) : ℂ) *
          ((α 0-n₂).factorial : ℂ) / (2*t^(α 0-n₂+1)) *
            factorialNormalizedCoeff (α.erase 0 + Finsupp.single 0 n₂) V := by
  let ψ := fun m => integerLaguerreJet (k+1) N d m t
  let s := (d : ℂ)+1-(N : ℂ)
  let V := hookVectorNumerator ψ N l s t (formalHankelStepShift k) (formalHankelStepCoefficient k) i
  let A := -(appendixMulVec (B l) (paddedHookTrace ψ N l 0 1) i)
  have h := congrFun (integerLaguerreFormalHookVector_cleared k N d l hN hl t) i
  have hv : (C (2*t) + 2*X 0)*(hankelHookDet ψ N l i-A) = V := by
    simpa only [formalHankelTimeDenominator, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      A, sub_neg_eq_add, ψ, s, V] using h
  simpa only [A, map_neg, ψ, s, V] using
    factorialNormalizedCoeff_hookRecurrence 0 t ht α (hankelHookDet ψ N l i) A V hv

end ExchangeableArrays.HankelAppendix
