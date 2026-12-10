module

public import ExchangeableArrays.LaguerreAnalyticHankel
public import ExchangeableArrays.HankelFormalTraceRecurrence

/-! The analytic Laguerre trace recurrence and its finite iteration. -/

@[expose] public section

noncomputable section

open Finset MvPowerSeries
open scoped BigOperators

namespace ExchangeableArrays

private def seriesTermAt {l : ℕ} (z : Fin l → ℂ) (f : MvPowerSeries (Fin l) ℂ)
    (α : Fin l →₀ ℕ) : ℂ :=
  coeff α f * ∏ j, z j ^ (α j)

private theorem hasSum_seriesTermAt_add {l : ℕ} {z : Fin l → ℂ} {f g : MvPowerSeries (Fin l) ℂ}
    {a b : ℂ} (hf : HasSum (seriesTermAt z f) a) (hg : HasSum (seriesTermAt z g) b) :
    HasSum (seriesTermAt z (f + g)) (a + b) := by
  convert hf.add hg using 1
  funext α
  simp only [seriesTermAt, map_add, add_mul]

private theorem hasSum_seriesTermAt_sub {l : ℕ} {z : Fin l → ℂ} {f g : MvPowerSeries (Fin l) ℂ}
    {a b : ℂ} (hf : HasSum (seriesTermAt z f) a) (hg : HasSum (seriesTermAt z g) b) :
    HasSum (seriesTermAt z (f - g)) (a - b) := by
  convert hf.sub hg using 1
  funext α
  simp only [seriesTermAt, map_sub, sub_mul]

private theorem hasSum_seriesTermAt_sum {l : ℕ} {z : Fin l → ℂ} {J : Type*} [Fintype J]
    {f : J → MvPowerSeries (Fin l) ℂ} {a : J → ℂ}
    (h : ∀ j, HasSum (seriesTermAt z (f j)) (a j)) :
    HasSum (seriesTermAt z (∑ j, f j)) (∑ j, a j) := by
  convert hasSum_sum (s := Finset.univ) (fun j _ => h j) using 1
  funext α
  simp only [seriesTermAt, map_sum, Finset.sum_mul]

private theorem hasSum_seriesTermAt_C_mul {l : ℕ} {z : Fin l → ℂ} {f : MvPowerSeries (Fin l) ℂ}
    {a : ℂ} (c : ℂ) (h : HasSum (seriesTermAt z f) a) :
    HasSum (seriesTermAt z (C c * f)) (c * a) := by
  convert h.mul_left c using 1
  funext α
  simp only [seriesTermAt, coeff_C_mul, mul_assoc]

private theorem hasSum_seriesTermAt_X_mul {l : ℕ} {z : Fin l → ℂ} {f : MvPowerSeries (Fin l) ℂ}
    {a : ℂ} (j : Fin l) (h : HasSum (seriesTermAt z f) a) :
    HasSum (seriesTermAt z (X j * f)) (z j * a) := by
  let up (β : Fin l →₀ ℕ) := β + Finsupp.single j 1
  have hi : Function.Injective up := fun _ _ he => add_right_cancel he
  apply (hi.hasSum_iff ?_).mp
  · have hterm (β : Fin l →₀ ℕ) : seriesTermAt z (X j * f) (up β) =
        z j * seriesTermAt z f β := by
      have hle : Finsupp.single j 1 ≤ up β := le_add_self
      have hprod : (∏ i, z i ^ (Finsupp.single j 1 i)) = z j := by
        rw [Finset.prod_eq_single j, Finsupp.single_eq_same, pow_one]
        · intro i _ hi'
          rw [Finsupp.single_eq_of_ne hi', pow_zero]
        · simp
      simp only [seriesTermAt, X_def, coeff_monomial_mul, ite_eq_left hle,
        show up β - Finsupp.single j 1 = β from add_tsub_cancel_right _ _, one_mul]
      simp only [up, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, hprod]
      ring
    change HasSum (fun β => seriesTermAt z (X j * f) (up β)) _
    simp_rw [hterm]
    exact h.mul_left (z j)
  · intro α hα
    have hlt : ¬ Finsupp.single j 1 ≤ α := fun hle =>
      hα ⟨α - Finsupp.single j 1, tsub_add_cancel_of_le hle⟩
    simp only [seriesTermAt, X_def, coeff_monomial_mul, ite_eq_right hlt, zero_mul]

private theorem hasSum_integerLaguerreSeries (l N d m : ℕ) (hN : 0 < N)
    (t : ℂ) (z : Fin l → ℂ) :
    HasSum (seriesTermAt z (integerLaguerreJet l N d m t)) (integerLaguerreSeries l N d m t z) :=
  (summable_norm_integerLaguerreJet l N d m hN t z).of_norm.hasSum

/-- The adjacent coefficients and the final-time coefficient at actual higher times. -/
def analyticHankelStepCoefficient (l : ℕ) (z : Fin (l + 1) → ℂ) : FormalHankelStep l → ℂ :=
  Sum.elim
    (fun j => ((j.castSucc.val + 2 : ℕ) : ℂ) * z j.castSucc -
      ((j.succ.val + 2 : ℕ) : ℂ) * z j.succ)
    (fun _ => ((l + 2 : ℕ) : ℂ) * z (Fin.last l))

private theorem hasSum_seriesTermAt_formalTimeMonomial_mul {l : ℕ} {z : Fin (l + 1) → ℂ}
    {f : MvPowerSeries (Fin (l + 1)) ℂ} {a : ℂ} (j : Fin (l + 1))
    (h : HasSum (seriesTermAt z f) a) :
    HasSum (seriesTermAt z (formalTimeMonomial l j * f))
      ((((j.val + 2 : ℕ) : ℂ) * z j) * a) := by
  simp only [formalTimeMonomial, ← map_natCast (C (σ := Fin (l + 1)) (R := ℂ)), mul_assoc]
  exact hasSum_seriesTermAt_C_mul _ (hasSum_seriesTermAt_X_mul j h)

private theorem hasSum_seriesTermAt_formalHankelStepCoefficient_mul
    {l : ℕ} {z : Fin (l + 1) → ℂ} {f : MvPowerSeries (Fin (l + 1)) ℂ} {a : ℂ}
    (j : FormalHankelStep l) (h : HasSum (seriesTermAt z f) a) :
    HasSum (seriesTermAt z (formalHankelStepCoefficient l j * f))
      (analyticHankelStepCoefficient l z j * a) := by
  cases j with
  | inl j =>
    simp only [formalHankelStepCoefficient, analyticHankelStepCoefficient, Sum.elim_inl, sub_mul]
    exact hasSum_seriesTermAt_sub (hasSum_seriesTermAt_formalTimeMonomial_mul j.castSucc h)
      (hasSum_seriesTermAt_formalTimeMonomial_mul j.succ h)
  | inr j =>
    simpa only [formalHankelStepCoefficient, analyticHankelStepCoefficient, Sum.elim_inr,
      Fin.val_last] using hasSum_seriesTermAt_formalTimeMonomial_mul (Fin.last l) h

private theorem hasSum_seriesTermAt_timeDenominator_mul
    {l : ℕ} {z : Fin (l + 1) → ℂ} {f : MvPowerSeries (Fin (l + 1)) ℂ} {a : ℂ}
    (t : ℂ) (h : HasSum (seriesTermAt z f) a) :
    HasSum (seriesTermAt z (formalHankelTimeDenominator l t * f)) (2 * (t + z 0) * a) := by
  rw [formalHankelTimeDenominator, add_mul, mul_assoc, ← map_ofNat (C (σ := Fin (l + 1)) (R := ℂ))]
  rw [show 2 * (t + z 0) * a = (2 * t) * a + 2 * (z 0 * a) by ring]
  exact hasSum_seriesTermAt_add (hasSum_seriesTermAt_C_mul _ h)
    (hasSum_seriesTermAt_C_mul _ (hasSum_seriesTermAt_X_mul 0 h))

/-- The denominator-cleared scalar recurrence (47) for the actual summed entries. -/
theorem integerLaguerreAnalyticEntry_recurrence (l N d m : ℕ) (hN : 0 < N)
    (t : ℂ) (z : Fin (l + 1) → ℂ) :
    let ψ := fun r => integerLaguerreSeries (l + 1) N d r t z
    let s := (d : ℂ) + 1 - (N : ℂ)
    2 * (t + z 0) * ψ (m + 2) =
      ((N : ℂ) * ((N : ℂ) + s - 1 - (m : ℂ))) * ψ m +
      ((N : ℂ) * (2 - 2 * (N : ℂ) - 2 * s + (m : ℂ)) + 2 * t) * ψ (m + 1) +
      ∑ j : FormalHankelStep l, analyticHankelStepCoefficient l z j *
        ψ (m + 2 + formalHankelStepShift l j) := by
  let R := MvPowerSeries (Fin (l + 1)) ℂ
  let s : ℂ := (d : ℂ) + 1 - (N : ℂ)
  let A : ℂ := (N : ℂ) * ((N : ℂ) + s - 1 - (m : ℂ))
  let B : ℂ := (N : ℂ) * (2 - 2 * (N : ℂ) - 2 * s + (m : ℂ)) + 2 * t
  have hA : (N : R) * ((N : R) + C s - 1 - (m : R)) = C A := by
    simp only [A, map_mul, map_add, map_sub, map_natCast, map_one]
  have hB : (N : R) * (2 - 2 * (N : R) - 2 * C s + (m : R)) + 2 * C t = C B := by
    simp only [B, map_mul, map_add, map_sub, map_natCast, map_ofNat]
  have hformal := integerLaguerreFormalEntry_recurrence l N d m hN t
  dsimp only at hformal
  rw [hA, hB] at hformal
  have hψ (r : ℕ) := hasSum_integerLaguerreSeries (l + 1) N d r hN t z
  have hleft := hasSum_seriesTermAt_timeDenominator_mul t (hψ (m + 2))
  have hright := hasSum_seriesTermAt_add
    (hasSum_seriesTermAt_add (hasSum_seriesTermAt_C_mul A (hψ m))
      (hasSum_seriesTermAt_C_mul B (hψ (m + 1))))
    (hasSum_seriesTermAt_sum (fun j : FormalHankelStep l =>
      hasSum_seriesTermAt_formalHankelStepCoefficient_mul j
        (hψ (m + 2 + formalHankelStepShift l j))))
  rw [hformal] at hleft
  exact hleft.unique hright

/-- Equation (50) for the actual summed Hankel traces, with its denominator cleared. -/
theorem integerLaguerreAnalyticTrace_recurrence (l N d r : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (z : Fin (l + 1) → ℂ) :
    let ψ := fun i => integerLaguerreSeries (l + 1) N d i t z
    let T := shiftedHankelTrace ψ N lam
    let D := hankelTraceForcing ψ N lam ((d : ℂ) + 1 - (N : ℂ)) t
    2 * (t + z 0) * T (r + 2) = D r +
      ∑ j : FormalHankelStep l, analyticHankelStepCoefficient l z j *
        T (r + 2 + formalHankelStepShift l j) :=
  shiftedHankelTrace_cleared_of_entryRecurrence _ _ _ _ _ _ _ _
    (fun m => integerLaguerreAnalyticEntry_recurrence l N d m hN t z) r

/-- Finite trace expansion for the summed entries, at any depth and time tuple. -/
theorem integerLaguerreAnalyticTrace_unroll (l N d m r : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (z : Fin (l + 1) → ℂ) :
    let ψ := fun i => integerLaguerreSeries (l + 1) N d i t z
    let T := shiftedHankelTrace ψ N lam
    let D := hankelTraceForcing ψ N lam ((d : ℂ) + 1 - (N : ℂ)) t
    let δ := formalHankelStepShift l
    let c := analyticHankelStepCoefficient l z
    let a := 2 * (t + z 0)
    a ^ m * T (r + 2) =
      (∑ i ∈ range m, a ^ (m - 1 - i) * hankelShiftWordSum δ c D i r) +
        hankelShiftWordSum δ c (fun q => T (q + 2)) m r :=
  hankelTrace_unroll_cleared _ _ _ _ _
    (fun j => integerLaguerreAnalyticTrace_recurrence l N d j hN lam t z) m r

/-- The same finite expansion for an actual higher-time derivative of the determinant. -/
theorem integerLaguerreAnalyticHigherDerivative_unroll (l N d m : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (z : Fin (l + 1) → ℂ) (j : Fin (l + 1)) :
    let ψ := fun i => integerLaguerreSeries (l + 1) N d i t z
    let T := shiftedHankelTrace ψ N lam
    let D := hankelTraceForcing ψ N lam ((d : ℂ) + 1 - (N : ℂ)) t
    let δ := formalHankelStepShift l
    let c := analyticHankelStepCoefficient l z
    let a := 2 * (t + z 0)
    a ^ m * ((N : ℂ) * deriv
      (fun u => integerLaguerreAnalyticHankel (l + 1) N d lam t (Function.update z j u)) (z j)) =
      (∑ i ∈ range m, a ^ (m - 1 - i) * hankelShiftWordSum δ c D i j.val) +
        hankelShiftWordSum δ c (fun q => T (q + 2)) m j.val := by
  dsimp only
  rw [← integerLaguerreAnalyticHankelTrace_higher_eq_deriv (l + 1) N d hN lam t z j]
  exact integerLaguerreAnalyticTrace_unroll l N d m j.val hN lam t z

private theorem integerLaguerreAnalyticTrace_recurrence_two (N d r : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t₁ t₂ : ℂ) :
    let ψ := fun i => integerLaguerreSeries 1 N d i t₁ (fun _ => t₂)
    let T := shiftedHankelTrace ψ N lam
    let D := hankelTraceForcing ψ N lam ((d : ℂ) + 1 - (N : ℂ)) t₁
    2 * (t₁ + t₂) * T (r + 2) = D r + 2 * t₂ * T (r + 3) := by
  have h := integerLaguerreAnalyticTrace_recurrence 0 N d r hN lam t₁ (fun _ => t₂)
  dsimp only at h ⊢
  simpa only [Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, analyticHankelStepCoefficient,
    formalHankelStepShift, Sum.elim_inr, Fintype.sum_unique, Nat.reduceAdd, Nat.cast_ofNat,
    Nat.add_assoc] using h

/-- Equation (58) for the analytic shifted trace at actual first and second times. -/
theorem integerLaguerreAnalyticTrace_unroll_two (N d m : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t₁ t₂ : ℂ) (hA : t₁ + t₂ ≠ 0) (hm : 0 < m) :
    let ψ := fun i => integerLaguerreSeries 1 N d i t₁ (fun _ => t₂)
    let T := shiftedHankelTrace ψ N lam
    let D := hankelTraceForcing ψ N lam ((d : ℂ) + 1 - (N : ℂ)) t₁
    let A := t₁ + t₂
    T 2 = D 0 / (2 * A) +
      (∑ i ∈ Icc 2 m, D (i - 1) * t₂ ^ (i - 1) / (2 * A ^ i)) +
      t₂ ^ m / A ^ m * T (m + 2) :=
  hankelTrace_unroll_two (t₁ + t₂) t₂ hA _ _
    (fun r => integerLaguerreAnalyticTrace_recurrence_two N d r hN lam t₁ t₂) m hm

/-- The actual second-time derivative formula in (58), with its remainder at depth `m`. -/
theorem integerLaguerreAnalyticHigherDerivative_unroll_two (N d m : ℕ) (hN : 0 < N)
    (t₁ t₂ : ℂ) (hA : t₁ + t₂ ≠ 0) (hm : 0 < m) :
    let ψ := fun i => integerLaguerreSeries 1 N d i t₁ (fun _ => t₂)
    let T := shiftedHankelTrace ψ N emptyHankelPartition
    let D := hankelTraceForcing ψ N emptyHankelPartition ((d : ℂ) + 1 - (N : ℂ)) t₁
    let A := t₁ + t₂
    (N : ℂ) * deriv (fun u => integerLaguerreAnalyticHankel 1 N d emptyHankelPartition t₁
      (fun _ => u)) t₂ = D 0 / (2 * A) +
      (∑ i ∈ Icc 2 m, D (i - 1) * t₂ ^ (i - 1) / (2 * A ^ i)) +
      t₂ ^ m / A ^ m * T (m + 2) := by
  have h := integerLaguerreAnalyticHankelTrace_higher_eq_deriv 1 N d hN
    emptyHankelPartition t₁ (fun _ => t₂) 0
  have hz (u : ℂ) : Function.update (fun _ : Fin 1 => t₂) 0 u = fun _ => u := by
    funext j
    rw [Subsingleton.elim j 0, Function.update_self]
  simp only [Fin.val_zero, zero_add, hz] at h
  dsimp only
  rw [← h]
  exact integerLaguerreAnalyticTrace_unroll_two N d m hN emptyHankelPartition t₁ t₂ hA hm

end ExchangeableArrays
