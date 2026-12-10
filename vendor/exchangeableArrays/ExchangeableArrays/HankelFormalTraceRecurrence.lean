module

public import ExchangeableArrays.HankelTraceUnrolling
public import ExchangeableArrays.HankelHookInitialConditions
public import ExchangeableArrays.LaguerreFormalJets

/-! The exact cleared trace recurrence and its iteration on the formal
integer Laguerre series. Higher times are formal coordinates throughout. -/

@[expose] public section

open Finset MvPowerSeries
open scoped BigOperators

namespace ExchangeableArrays

noncomputable section

/-- An entry recurrence with its common coefficient cleared lifts over
any commutative ring by applying the trace-adjugate linear functional. -/
theorem shiftedHankelTrace_cleared_of_entryRecurrence {J R : Type*}
    [Fintype J] [CommRing R] (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition)
    (a s t₁ : R) (δ : J → ℕ) (c : J → R)
    (hrec : ∀ m : ℕ, a*ψ (m+2) =
      ((N : R)*((N : R)+s-1-(m : R)))*ψ m +
      ((N : R)*(2-2*(N : R)-2*s+(m : R))+2*t₁)*ψ (m+1) +
      ∑ j, c j*ψ (m+2+δ j)) (r : ℕ) :
    a*shiftedHankelTrace ψ N lam (r+2) =
      hankelTraceForcing ψ N lam s t₁ r +
        ∑ j, c j*shiftedHankelTrace ψ N lam (r+2+δ j) := by
  let M := shiftedHankelMatrix ψ N lam
  let W := weightedShiftedHankelMatrix ψ N lam
  have hm : a • M (r+2) =
      ((N : R)*((N : R)+s-1)) • M r - (N : R) • W r +
      ((N : R)*(1-2*(N : R)-2*s)+2*t₁) • M (r+1) + (N : R) • W (r+1) +
      ∑ j, c j • M (r+2+δ j) := by
    dsimp only [M, W, shiftedHankelMatrix, weightedShiftedHankelMatrix]
    split_ifs
    · ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, smul_eq_mul, Nat.add_assoc, Nat.cast_add]
      have h := hrec (shiftedHankelIndex N lam i j+r)
      simp only [Nat.add_assoc, Nat.cast_add] at h
      linear_combination h
    · simp
  have h := congrArg (adjugateTraceLinearMap (M 0)) hm
  simp only [map_smul, map_add, map_sub, map_sum, smul_eq_mul] at h
  simpa only [adjugateTraceLinearMap_apply, shiftedHankelTrace, weightedShiftedHankelTrace,
    hankelTraceForcing, M, W] using h

/-- The adjacent letters and the final-time letter, in a formal series
with `l+1` higher times (so the last time is `k=l+2`). -/
abbrev FormalHankelStep (l : ℕ) := Fin l ⊕ Unit

/-- Each formal letter shifts by its position plus one. -/
def formalHankelStepShift (l : ℕ) : FormalHankelStep l → ℕ :=
  Sum.elim (fun j => j.val+1) (fun _ => l+1)

/-- The order-weighted time variable for one formal time. -/
def formalTimeMonomial (l : ℕ) (j : Fin (l+1)) : MvPowerSeries (Fin (l+1)) ℂ :=
  ((j.val+2 : ℕ) : MvPowerSeries (Fin (l+1)) ℂ)*X j

/-- The adjacent differences and final-time coefficient from (47). -/
def formalHankelStepCoefficient (l : ℕ) : FormalHankelStep l → MvPowerSeries (Fin (l+1)) ℂ :=
  Sum.elim (fun j => formalTimeMonomial l j.castSucc - formalTimeMonomial l j.succ)
    (fun _ => formalTimeMonomial l (Fin.last l))

/-- The cleared factor `2(t₁+t₂)`; `X 0` is the second-time variable. -/
def formalHankelTimeDenominator (l : ℕ) (t : ℂ) : MvPowerSeries (Fin (l+1)) ℂ :=
  C (2*t) + 2*X 0

private theorem sum_formalHankelSteps (l m : ℕ) (ψ : ℕ → MvPowerSeries (Fin (l+1)) ℂ) :
    (∑ j : Fin (l+1), formalTimeMonomial l j *
      (ψ (m+1+(j.val+2)) - ψ (m+(j.val+2)))) +
    (2*X 0)*ψ (m+2) =
      ∑ u : FormalHankelStep l, formalHankelStepCoefficient l u *
        ψ (m+2+formalHankelStepShift l u) := by
  let P (j : Fin (l+1)) := formalTimeMonomial l j*ψ (m+1+(j.val+2))
  let Q (j : Fin (l+1)) := formalTimeMonomial l j*ψ (m+(j.val+2))
  have hz : (2*X 0)*ψ (m+2) = Q 0 := by simp [Q, formalTimeMonomial]
  simp only [mul_sub, Finset.sum_sub_distrib]
  change (∑ j, P j) - (∑ j, Q j) + (2*X 0)*ψ (m+2) = _
  rw [hz, Fin.sum_univ_castSucc P, Fin.sum_univ_succ Q, Fintype.sum_sum_type]
  simp only [formalHankelStepCoefficient, formalHankelStepShift, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique]
  have hp (j : Fin l) : P j.castSucc = formalTimeMonomial l j.castSucc*ψ (m+2+(j.val+1)) := by
    simp only [P, Fin.val_castSucc]
    rw [show m+1+(j.val+2) = m+2+(j.val+1) by omega]
  have hq (j : Fin l) : Q j.succ = formalTimeMonomial l j.succ*ψ (m+2+(j.val+1)) := by
    simp only [Q, Fin.val_succ]
    rw [show m+(j.val+1+2) = m+2+(j.val+1) by omega]
  have hLast : P (Fin.last l) = formalTimeMonomial l (Fin.last l)*ψ (m+2+(l+1)) := by
    simp only [P, Fin.val_last]
    rw [show m+1+(l+2) = m+2+(l+1) by omega]
  rw [hLast]
  simp only [sub_mul, Finset.sum_sub_distrib, ← hp, ← hq]
  ring

/-- The actual formal integer Laguerre entries satisfy (47) with its
denominator cleared and its shifts indexed by adjacent and final letters. -/
theorem integerLaguerreFormalEntry_recurrence (l N d m : ℕ) (hN : 0 < N) (t : ℂ) :
    let ψ := fun r => integerLaguerreJet (l+1) N d r t
    let s : MvPowerSeries (Fin (l+1)) ℂ := C ((d : ℂ)+1-(N : ℂ))
    let t₁ : MvPowerSeries (Fin (l+1)) ℂ := C t
    let P := formalHankelTimeDenominator l t
    P*ψ (m+2) =
      ((N : MvPowerSeries (Fin (l+1)) ℂ)*((N : MvPowerSeries (Fin (l+1)) ℂ)+s-1-(m : MvPowerSeries (Fin (l+1)) ℂ)))*ψ m +
      ((N : MvPowerSeries (Fin (l+1)) ℂ)*(2-2*(N : MvPowerSeries (Fin (l+1)) ℂ)-2*s+(m : MvPowerSeries (Fin (l+1)) ℂ))+
        2*t₁)*ψ (m+1) +
      ∑ u : FormalHankelStep l, formalHankelStepCoefficient l u *
        ψ (m+2+formalHankelStepShift l u) := by
  let R := MvPowerSeries (Fin (l+1)) ℂ
  let ψ := fun r => integerLaguerreJet (l+1) N d r t
  have h := integerLaguerreJet_contiguous (l+1) N d m hN t
  change C (2*t) * ψ (m+2) =
    C ((N : ℂ) * ((d : ℂ) - (m : ℂ))) * ψ m +
    C ((N : ℂ) * ((m : ℂ) - 2*(d : ℂ)) + 2*t) * ψ (m+1) +
    ∑ j : Fin (l+1), C ((j.val+2 : ℕ) : ℂ) *
      (X j * (ψ (m+1+(j.val+2)) - ψ (m+(j.val+2)))) at h
  have hC : (∑ j : Fin (l+1), C ((j.val+2 : ℕ) : ℂ) *
      (X j * (ψ (m+1+(j.val+2)) - ψ (m+(j.val+2))))) =
      ∑ j : Fin (l+1), formalTimeMonomial l j *
        (ψ (m+1+(j.val+2)) - ψ (m+(j.val+2))) := by
    simp only [formalTimeMonomial, map_natCast, mul_assoc]
  rw [hC] at h
  have hA : (N : R)*((N : R)+C ((d : ℂ)+1-(N : ℂ))-1-(m : R)) =
      C ((N : ℂ)*((d : ℂ)-(m : ℂ))) := by
    simp only [map_mul, map_add, map_sub, map_natCast, map_one]
    ring
  have hB : (N : R)*(2-2*(N : R)-2*C ((d : ℂ)+1-(N : ℂ))+(m : R))+2*C t =
      C ((N : ℂ)*((m : ℂ)-2*(d : ℂ))+2*t) := by
    simp only [map_mul, map_add, map_sub, map_natCast, map_one, map_ofNat]
    ring
  dsimp only
  rw [hA, hB, ← sum_formalHankelSteps l m ψ, formalHankelTimeDenominator, add_mul, h]
  ring

/-- The denominator-cleared recurrence for the actual formal shifted
Hankel traces, including the partition cutoff. -/
theorem integerLaguerreFormalTrace_recurrence (l N d r : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) :
    let ψ := fun i => integerLaguerreJet (l+1) N d i t
    let P := formalHankelTimeDenominator l t
    let D := hankelTraceForcing ψ N lam (C ((d : ℂ)+1-(N : ℂ))) (C t)
    P*shiftedHankelTrace ψ N lam (r+2) = D r +
      ∑ j : FormalHankelStep l, formalHankelStepCoefficient l j *
        shiftedHankelTrace ψ N lam (r+2+formalHankelStepShift l j) := by
  apply shiftedHankelTrace_cleared_of_entryRecurrence
  intro m
  exact integerLaguerreFormalEntry_recurrence l N d m hN t

/-- The formal word expansion at any finite depth. No evaluation or
convergence of the higher-time series is needed. -/
theorem integerLaguerreFormalTrace_unroll (l N d m r : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) :
    let ψ := fun i => integerLaguerreJet (l+1) N d i t
    let T := shiftedHankelTrace ψ N lam
    let D := hankelTraceForcing ψ N lam (C ((d : ℂ)+1-(N : ℂ))) (C t)
    let δ := formalHankelStepShift l
    let c := formalHankelStepCoefficient l
    let P := formalHankelTimeDenominator l t
    P^m*T (r+2) =
      (∑ i ∈ range m, P^(m-1-i)*hankelShiftWordSum δ c D i r) +
        hankelShiftWordSum δ c (fun j => T (j+2)) m r := by
  exact hankelTrace_unroll_cleared _ _ _ _ _
    (fun j => integerLaguerreFormalTrace_recurrence l N d j hN lam t) m r


/-- Grouping final-time letters in the actual formal word expansion. -/
theorem integerLaguerreFormalTrace_unroll_grouped (l N d m r : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) :
    let ψ := fun i => integerLaguerreJet (l+1) N d i t
    let T := shiftedHankelTrace ψ N lam
    let D := hankelTraceForcing ψ N lam (C ((d : ℂ)+1-(N : ℂ))) (C t)
    let a := formalHankelTimeDenominator l t
    let δ (j : Fin l) := j.val+1
    let c (j : Fin l) := formalHankelStepCoefficient l (.inl j)
    let b := formalHankelStepCoefficient l (.inr ())
    a^m*T (r+2) =
      (∑ i ∈ range m, a^(m-1-i)*
        ∑ j ∈ range (i+1), (i.choose j : MvPowerSeries (Fin (l+1)) ℂ)*b^j*
          hankelShiftWordSum δ c D (i-j) (r+j*(l+1))) +
      ∑ j ∈ range (m+1), (m.choose j : MvPowerSeries (Fin (l+1)) ℂ)*b^j*
        hankelShiftWordSum δ c (fun u => T (u+2)) (m-j) (r+j*(l+1)) := by
  have h := integerLaguerreFormalTrace_unroll l N d m r hN lam t
  dsimp only at h ⊢
  simp only [formalHankelStepShift, formalHankelStepCoefficient, hankelShiftWordSum_groupLast,
    Sum.elim_inl, Sum.elim_inr] at h ⊢
  exact h

/-- The actual one-variable formal specialization of (58), with the common
power of the time denominator cleared. -/
theorem integerLaguerreFormalTrace_unroll_two (N d m r : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) :
    let ψ := fun i => integerLaguerreJet 1 N d i t
    let T := shiftedHankelTrace ψ N lam
    let D := hankelTraceForcing ψ N lam (C ((d : ℂ)+1-(N : ℂ))) (C t)
    let a := formalHankelTimeDenominator 0 t
    let b : MvPowerSeries (Fin 1) ℂ := 2*X 0
    a^m*T (r+2) =
      (∑ i ∈ range m, a^(m-1-i)*(b^i*D (r+i))) +
        b^m*T (r+m+2) := by
  let ψ := fun i => integerLaguerreJet 1 N d i t
  let T := shiftedHankelTrace ψ N lam
  let D := hankelTraceForcing ψ N lam (C ((d : ℂ)+1-(N : ℂ))) (C t)
  let a := formalHankelTimeDenominator 0 t
  let b : MvPowerSeries (Fin 1) ℂ := 2*X 0
  have hrec (u : ℕ) : a*T (u+2) = D u +
      ∑ _ : Unit, b*T (u+2+1) := by
    have h := integerLaguerreFormalTrace_recurrence 0 N d u hN lam t
    dsimp only at h
    simp only [Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, formalHankelStepShift,
      formalHankelStepCoefficient, Sum.elim_inr, Fintype.sum_unique, formalTimeMonomial,
      Fin.val_last, zero_add, Nat.cast_ofNat] at h
    simpa [a, T, ψ, D, b, Fin.last_zero] using h
  have h := hankelTrace_unroll_cleared (fun _ : Unit => 1) (fun _ => b) a D T hrec m r
  simpa [hankelShiftWordSum, a, T, D, b, ψ] using h


/-- The actual formal higher-time derivative of the shifted determinant,
with the rank scaled as in Lemma 4.9. -/
theorem integerLaguerreFormalDet_pderiv (l N d : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (j : Fin l) :
    let ψ := fun i => integerLaguerreJet l N d i t
    C (N : ℂ) * pderiv j (shiftedHankelDet ψ N lam) =
      shiftedHankelTrace ψ N lam (j.val+2) := by
  dsimp only
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [pderiv_integerLaguerreHankelJet l N d hN lam t j, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hNc, map_one, one_mul]

/-- The actual formal version of the cleared one-variable derivative
expansion (58) for the empty partition. -/
theorem integerLaguerreFormalHigherDerivative_unroll_two (N d m : ℕ) (hN : 0 < N) (t : ℂ) :
    let ψ := fun i => integerLaguerreJet 1 N d i t
    let T := shiftedHankelTrace ψ N emptyHankelPartition
    let D := hankelTraceForcing ψ N emptyHankelPartition (C ((d : ℂ)+1-(N : ℂ))) (C t)
    let a := formalHankelTimeDenominator 0 t
    let b : MvPowerSeries (Fin 1) ℂ := 2*X 0
    a^m*(C (N : ℂ)*pderiv 0 (shiftedHankelDet ψ N emptyHankelPartition)) =
      (∑ i ∈ range m, a^(m-1-i)*(b^i*D i)) + b^m*T (m+2) := by
  dsimp only
  rw [integerLaguerreFormalDet_pderiv 1 N d hN emptyHankelPartition t 0]
  have h := integerLaguerreFormalTrace_unroll_two N d m 0 hN emptyHankelPartition t
  simpa only [Fin.val_zero, zero_add] using h

end

end ExchangeableArrays
