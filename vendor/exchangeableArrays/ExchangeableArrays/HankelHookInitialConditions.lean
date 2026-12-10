module

public import ExchangeableArrays.LaguerreSecondTime
public import ExchangeableArrays.LaguerreFormalJets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! The size-one and size-two hook identities underlying Lemma 4.12. -/

@[expose] public section

noncomputable section
open scoped BigOperators
open Matrix

namespace ExchangeableArrays

local notation "hookOne" => hookHankelPartition 1 1 (by decide) (by decide)
local notation "hookTwo" => hookHankelPartition 2 1 (by decide) (by decide)
local notation "hookTwoColumn" => hookHankelPartition 2 2 (by decide) (by decide)

private theorem sum_fin_last_of_zero {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : Fin (n+1) → R) (hf : ∀ j, j.val < n → f j = 0) :
    (∑ j, f j) = f (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  have he : (∑ j : Fin n, f j.castSucc) = 0 := by
    exact Finset.sum_eq_zero fun j _ => hf j.castSucc j.isLt
  rw [he, zero_add]

private theorem sum_fin_last_two_of_zero {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : Fin (n+2) → R) (hf : ∀ j, j.val < n → f j = 0) :
    (∑ j, f j) = f (Fin.last n).castSucc + f (Fin.last (n+1)) := by
  rw [Fin.sum_univ_castSucc, sum_fin_last_of_zero n (fun j => f j.castSucc)]
  exact fun j h => hf j.castSucc h

private theorem emptyHankelColumnDet_last_eq_hook {R : Type*} [CommRing R] (ψ : ℕ → R)
    (n h : ℕ) (hh : 1 ≤ h) :
    emptyHankelColumnDet ψ h (Fin.last n) =
      shiftedHankelDet ψ (n+1) (hookHankelPartition h 1 (by decide) hh) := by
  have hj : n+1 ≤ (Fin.last n).val+h := by simp; omega
  simpa only [Fin.val_last, Nat.add_sub_cancel_left, Nat.add_sub_cancel, Nat.sub_self,
    pow_zero, one_mul] using emptyHankelColumnDet_eq_signed_hook ψ h (Fin.last n) hj

private theorem emptyHankelColumnDet_secondLast_eq_neg_hook {R : Type*} [CommRing R] (ψ : ℕ → R)
    (n : ℕ) :
    emptyHankelColumnDet ψ 2 (Fin.last n).castSucc =
      -shiftedHankelDet ψ (n+2) hookTwoColumn := by
  have hj : n+2 ≤ ((Fin.last n).castSucc : Fin (n+2)).val+2 := by simp
  simpa only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left, Nat.add_sub_cancel,
    show n+1+1-n = 2 by omega, pow_one, neg_one_mul] using
      emptyHankelColumnDet_eq_signed_hook ψ 2 (Fin.last n).castSucc hj

/-- A shift by one of the empty determinant gives its size-one hook. -/
theorem shiftedHankelTrace_empty_one_eq_hook {R : Type*} [CommRing R] (ψ : ℕ → R) (N : ℕ) :
    shiftedHankelTrace ψ N emptyHankelPartition 1 = shiftedHankelDet ψ N hookOne := by
  cases N with
  | zero =>
    rw [shiftedHankelTrace_rank_zero, shiftedHankelDet_eq_zero_of_length_lt ψ 0 _ (by simp)]
  | succ n =>
    rw [shiftedHankelTrace_empty_eq_sum, sum_fin_last_of_zero n]
    · exact emptyHankelColumnDet_last_eq_hook ψ n 1 (by decide)
    · intro j hj
      exact emptyHankelColumnDet_eq_zero_of_add_lt ψ 1 (by decide) j (by omega)

/-- A shift by two of the empty determinant gives the difference of the two size-two hooks. -/
theorem shiftedHankelTrace_empty_two_eq_hooks {R : Type*} [CommRing R] (ψ : ℕ → R) (N : ℕ) :
    shiftedHankelTrace ψ N emptyHankelPartition 2 =
      shiftedHankelDet ψ N hookTwo - shiftedHankelDet ψ N hookTwoColumn := by
  cases N with
  | zero =>
    rw [shiftedHankelTrace_rank_zero, shiftedHankelDet_eq_zero_of_length_lt ψ 0 hookTwo (by simp),
      shiftedHankelDet_eq_zero_of_length_lt ψ 0 hookTwoColumn (by simp), sub_zero]
  | succ N =>
    cases N with
    | zero =>
      rw [shiftedHankelDet_eq_zero_of_length_lt ψ 1 hookTwoColumn (by simp), sub_zero,
        shiftedHankelTrace_empty_eq_sum, Fin.sum_univ_one]
      exact emptyHankelColumnDet_last_eq_hook ψ 0 2 (by decide)
    | succ n =>
      rw [shiftedHankelTrace_empty_eq_sum, sum_fin_last_two_of_zero n]
      · rw [emptyHankelColumnDet_secondLast_eq_neg_hook ψ n,
          emptyHankelColumnDet_last_eq_hook ψ (n+1) 2 (by decide)]
        exact neg_add_eq_sub _ _
      · intro j hj
        exact emptyHankelColumnDet_eq_zero_of_add_lt ψ 2 (by decide) j (by omega)

private theorem shiftedHankelMatrix_singleRow_apply {R : Type*} [CommRing R]
    (ψ : ℕ → R) {N r : ℕ} (hN : 0 < N) (hr : 1 ≤ r) (h : ℕ) (i j : Fin N) :
    shiftedHankelMatrix ψ N (hookHankelPartition r 1 (by decide) hr) h i j =
      ψ (i.val+j.val+(if j.val+1 = N then r else 0)+h) := by
  have he : (N-1-j.val = 0) ↔ j.val+1 = N := by omega
  simp only [shiftedHankelMatrix, hookHankelPartition_length, ite_eq_left (Nat.succ_le_of_lt hN),
    Matrix.of_apply, shiftedHankelIndex, hookHankelPartition_part, Nat.sub_add_cancel hr,
    Nat.lt_one_iff, he]
  split_ifs <;> rfl

private theorem shiftedHankelMatrix_twoColumn_apply {R : Type*} [CommRing R]
    (ψ : ℕ → R) {N : ℕ} (hN : 2 ≤ N) (h : ℕ) (i j : Fin N) :
    shiftedHankelMatrix ψ N hookTwoColumn h i j =
      ψ (i.val+j.val+(if N ≤ j.val+2 then 1 else 0)+h) := by
  have he : N-1-j.val < 2 ↔ N ≤ j.val+2 := by omega
  simp only [shiftedHankelMatrix, hookHankelPartition_length, hN, ite_true, Matrix.of_apply,
    shiftedHankelIndex, hookHankelPartition_part, Nat.reduceSub, Nat.zero_add, he]
  by_cases hz : N-1-j.val = 0
  · have hh : N ≤ j.val+2 := by omega
    simp [hz, hh]
  · simp [hz]

private def oneHookColumnDet {R : Type*} [CommRing R] (ψ : ℕ → R) {N : ℕ} (j : Fin N) : R :=
  ((shiftedHankelMatrix ψ N hookOne 0).updateCol j
    (fun i => shiftedHankelMatrix ψ N hookOne 1 i j)).det

private theorem oneHookColumn_apply {R : Type*} [CommRing R] (ψ : ℕ → R) {N : ℕ}
    (hN : 0 < N) (j i k : Fin N) :
    (shiftedHankelMatrix ψ N hookOne 0).updateCol j
        (fun i => shiftedHankelMatrix ψ N hookOne 1 i j) i k =
      ψ (i.val+k.val+(if k.val+1=N then 1 else 0)+(if k=j then 1 else 0)) := by
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateCol_apply, ite_true]
    exact shiftedHankelMatrix_singleRow_apply ψ (r := 1) hN (by decide) 1 i j
  · simp only [Matrix.updateCol_apply, ite_eq_right hk]
    exact shiftedHankelMatrix_singleRow_apply ψ (r := 1) hN (by decide) 0 i k

private theorem oneHookColumnDet_eq_zero {R : Type*} [CommRing R] (ψ : ℕ → R) {N : ℕ}
    (j : Fin N) (hj : j.val+2 < N) : oneHookColumnDet ψ j = 0 := by
  let k : Fin N := ⟨j.val+1, by omega⟩
  have hkj : k ≠ j := fun he => by
    have h := congrArg Fin.val he
    dsimp [k] at h
    omega
  have hN : 0 < N := by omega
  have hcol : (fun i => shiftedHankelMatrix ψ N hookOne 1 i j) =
      fun i => shiftedHankelMatrix ψ N hookOne 0 i k := by
    funext i
    rw [shiftedHankelMatrix_singleRow_apply ψ (r := 1) hN (by decide) 1 i j,
      shiftedHankelMatrix_singleRow_apply ψ (r := 1) hN (by decide) 0 i k]
    have hj' : j.val+1 ≠ N := by omega
    have hk' : k.val+1 ≠ N := by dsimp [k]; omega
    simp [hj', hk', k, add_assoc]
  unfold oneHookColumnDet
  rw [hcol]
  exact Matrix.det_updateCol_eq_zero hkj

private theorem oneHookColumnDet_last_eq_hook {R : Type*} [CommRing R] (ψ : ℕ → R) {N : ℕ}
    (j : Fin N) (hj : j.val+1=N) : oneHookColumnDet ψ j = shiftedHankelDet ψ N hookTwo := by
  have hN : 0 < N := by omega
  unfold oneHookColumnDet
  rw [shiftedHankelDet_eq_det_matrix_of_pos ψ N hN]
  congr 1
  ext i k
  rw [oneHookColumn_apply ψ hN, shiftedHankelMatrix_singleRow_apply ψ (r := 2) hN (by decide)]
  by_cases hk : k=j
  · subst k
    simp [hj]
  · have hk' : k.val+1 ≠ N := fun he => hk (Fin.ext (by omega))
    simp [hk, hk']

private theorem oneHookColumnDet_secondLast_eq_hook {R : Type*} [CommRing R] (ψ : ℕ → R)
    {N : ℕ} (j : Fin N) (hj : j.val+2=N) :
    oneHookColumnDet ψ j = shiftedHankelDet ψ N hookTwoColumn := by
  have hN : 0 < N := by omega
  unfold oneHookColumnDet
  rw [shiftedHankelDet_eq_det_matrix_of_pos ψ N hN]
  congr 1
  ext i k
  rw [oneHookColumn_apply ψ hN, shiftedHankelMatrix_twoColumn_apply ψ (by omega)]
  by_cases hk : k=j
  · subst k
    have hj' : j.val+1 ≠ N := by omega
    simp [hj, hj']
  · by_cases hl : k.val+1=N
    · have hh : N ≤ k.val+2 := by omega
      simp [hk, hl, hh]
    · have hh : ¬ N ≤ k.val+2 := by
        have hv : k.val ≠ j.val := fun he => hk (Fin.ext he)
        omega
      simp [hk, hl, hh]

/-- A shift by one of the size-one hook gives the sum of the two size-two hooks. -/
theorem shiftedHankelTrace_hook_one_eq_hooks {R : Type*} [CommRing R] (ψ : ℕ → R) (N : ℕ) :
    shiftedHankelTrace ψ N hookOne 1 =
      shiftedHankelDet ψ N hookTwo + shiftedHankelDet ψ N hookTwoColumn := by
  cases N with
  | zero =>
    rw [shiftedHankelTrace_rank_zero, shiftedHankelDet_eq_zero_of_length_lt ψ 0 hookTwo (by simp),
      shiftedHankelDet_eq_zero_of_length_lt ψ 0 hookTwoColumn (by simp), add_zero]
  | succ N =>
    rw [shiftedHankelTrace_eq_sum_columns]
    change (∑ j : Fin (N+1), oneHookColumnDet ψ j) = _
    cases N with
    | zero =>
      rw [shiftedHankelDet_eq_zero_of_length_lt ψ 1 hookTwoColumn (by simp), add_zero,
        Fin.sum_univ_one]
      exact oneHookColumnDet_last_eq_hook ψ 0 (by decide)
    | succ n =>
      rw [sum_fin_last_two_of_zero n]
      · rw [oneHookColumnDet_last_eq_hook ψ (Fin.last (n+1)) (by simp),
          oneHookColumnDet_secondLast_eq_hook ψ (Fin.last n).castSucc (by simp), add_comm]
      · intro j hj
        exact oneHookColumnDet_eq_zero ψ j (by omega)

private theorem differentiableAt_integerLaguerreHankel_partition (N d : ℕ)
    (lam : HankelPartition) (t : ℝ) :
    DifferentiableAt ℝ (fun u : ℝ =>
      shiftedHankelDet (fun m => integerLaguerreEntry N d m (u : ℂ)) N lam) t := by
  exact (hasDerivAt_shiftedHankelDet_of_entry_jets
    (fun (u : ℝ) m => integerLaguerreEntry N d m (u : ℂ))
    (fun m => (integerLaguerreEntry N d m (t : ℂ) -
      2 * integerLaguerreEntry N d (m+1) (t : ℂ))/(N : ℂ))
    N lam t (fun m => (hasDerivAt_integerLaguerreEntry N d m (t : ℂ)).comp_ofReal)).differentiableAt

/-- The first-time derivative gives the size-one hook at zero higher times. -/
theorem integerLaguerreHankel_size_one_initialCondition (N d : ℕ) (t : ℝ) :
    shiftedHankelDet (fun m => integerLaguerreEntry N d m (t : ℂ)) N hookOne =
      -(N : ℂ)/2 * deriv (integerLaguerreHankel N d) t +
        (N : ℂ)/2 * integerLaguerreHankel N d t := by
  have h := integerLaguerreHankelTrace_one_eq_deriv N d emptyHankelPartition t
  rwa [shiftedHankelTrace_empty_one_eq_hook] at h

/-- The two formulas of Lemma 4.12 at zero higher times. The second-time
derivative uses its first Taylor polynomial at the higher-time origin. -/
theorem integerLaguerreHankel_size_two_initialConditions (N d : ℕ) (hN : 0 < N) (t : ℝ) :
    let H := integerLaguerreHankel N d
    let G (u : ℝ) := shiftedHankelDet
      (fun m => (integerLaguerreHigherJetPolynomial N d 2 1 m (t : ℂ)).eval (u : ℂ))
      N emptyHankelPartition
    let ψ (u : ℝ) m := integerLaguerreEntry N d m (u : ℂ)
    shiftedHankelDet (ψ t) N hookTwo =
      (N : ℂ)^2/8 * iteratedDeriv 2 H t - (N : ℂ)^2/4 * deriv H t +
        (N : ℂ)^2/8 * H t + (N : ℂ)/2 * deriv G 0 ∧
    shiftedHankelDet (ψ t) N hookTwoColumn =
      (N : ℂ)^2/8 * iteratedDeriv 2 H t - (N : ℂ)^2/4 * deriv H t +
        (N : ℂ)^2/8 * H t - (N : ℂ)/2 * deriv G 0 := by
  dsimp only
  let H := integerLaguerreHankel N d
  let K (u : ℝ) := shiftedHankelDet (fun m => integerLaguerreEntry N d m (u : ℂ)) N hookOne
  let G (u : ℝ) := shiftedHankelDet
    (fun m => (integerLaguerreHigherJetPolynomial N d 2 1 m (t : ℂ)).eval (u : ℂ))
    N emptyHankelPartition
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hK : K = fun u => (N : ℂ)/2 * (H u - deriv H u) := by
    funext u
    have h := integerLaguerreHankel_size_one_initialCondition N d u
    change K u = -(N : ℂ)/2 * deriv H u + (N : ℂ)/2 * H u at h
    linear_combination h
  have hH : deriv H = fun u => H u - (2/(N : ℂ)) * K u := by
    funext u
    rw [congrFun hK u]
    field_simp [hNc]
    ring
  have hHd : DifferentiableAt ℝ H t :=
    differentiableAt_integerLaguerreHankel_partition N d emptyHankelPartition t
  have hKd : DifferentiableAt ℝ K t :=
    differentiableAt_integerLaguerreHankel_partition N d hookOne t
  have hHdd : DifferentiableAt ℝ (deriv H) t := by
    rw [hH]
    exact hHd.sub (hKd.const_mul _)
  have hK' : deriv K t = (N : ℂ)/2 * (deriv H t - iteratedDeriv 2 H t) := by
    rw [hK]
    have h := (hHd.hasDerivAt.sub hHdd.hasDerivAt).const_mul ((N : ℂ)/2)
    simpa only [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero,
      Pi.sub_apply] using h.deriv
  let ψ (m : ℕ) := integerLaguerreEntry N d m (t : ℂ)
  have hsum := integerLaguerreHankelTrace_one_eq_deriv N d hookOne t
  rw [shiftedHankelTrace_hook_one_eq_hooks] at hsum
  change shiftedHankelDet ψ N hookTwo + shiftedHankelDet ψ N hookTwoColumn =
    -(N : ℂ)/2 * deriv K t + (N : ℂ)/2 * K t at hsum
  rw [hK', congrFun hK t] at hsum
  have hdiff := (hasDerivAt_integerLaguerreHankelHigherJet
    N d 2 1 (by decide) emptyHankelPartition (t : ℂ)).deriv
  rw [shiftedHankelTrace_empty_two_eq_hooks] at hdiff
  change deriv G 0 = (N : ℂ)⁻¹ *
    (shiftedHankelDet ψ N hookTwo - shiftedHankelDet ψ N hookTwoColumn) at hdiff
  field_simp [hNc] at hdiff
  change shiftedHankelDet ψ N hookTwo =
      (N : ℂ)^2/8 * iteratedDeriv 2 H t - (N : ℂ)^2/4 * deriv H t +
        (N : ℂ)^2/8 * H t + (N : ℂ)/2 * deriv G 0 ∧
    shiftedHankelDet ψ N hookTwoColumn =
      (N : ℂ)^2/8 * iteratedDeriv 2 H t - (N : ℂ)^2/4 * deriv H t +
        (N : ℂ)^2/8 * H t - (N : ℂ)/2 * deriv G 0
  constructor
  · linear_combination (hsum - hdiff) / 2
  · linear_combination (hsum + hdiff) / 2

private abbrev HigherTimeSeries (l : ℕ) := MvPowerSeries (Fin l) ℂ

private theorem hasDerivAt_coeff_finsetProd {l : ℕ} {J : Type*} [DecidableEq J]
    (s : Finset J) (f : J → ℝ → HigherTimeSeries l) (g : J → HigherTimeSeries l)
    (t : ℝ) (α : Fin l →₀ ℕ)
    (hf : ∀ j ∈ s, ∀ β, HasDerivAt (fun u => MvPowerSeries.coeff β (f j u))
      (MvPowerSeries.coeff β (g j)) t) :
    HasDerivAt (fun u => MvPowerSeries.coeff α (∏ j ∈ s, f j u))
      (MvPowerSeries.coeff α (∑ k ∈ s,
        ∏ j ∈ s, Function.update (fun j => f j t) k (g k) j)) t := by
  have h := HasDerivAt.fun_sum (fun β (_ : β ∈ s.finsuppAntidiag α) =>
    HasDerivAt.fun_finsetProd (fun j (hj : j ∈ s) => hf j hj (β j)))
  convert h using 1
  · funext u
    apply MvPowerSeries.coeff_prod
  · simp only [map_sum, MvPowerSeries.coeff_prod, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    apply Finset.sum_congr rfl
    intro k hk
    rw [← Finset.prod_erase_mul _ _ hk, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem coeff_det_expansion {l N : ℕ} (A : Matrix (Fin N) (Fin N) (HigherTimeSeries l))
    (α : Fin l →₀ ℕ) :
    MvPowerSeries.coeff α A.det =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        MvPowerSeries.coeff α (∏ j, A (σ j) j) := by
  rw [Matrix.det_apply', map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← map_intCast (MvPowerSeries.C (σ := Fin l) (R := ℂ)), MvPowerSeries.coeff_C_mul]

private theorem hasDerivAt_coeff_matrix_det {l N : ℕ}
    (A : ℝ → Matrix (Fin N) (Fin N) (HigherTimeSeries l))
    (B : Matrix (Fin N) (Fin N) (HigherTimeSeries l)) (t : ℝ) (α : Fin l →₀ ℕ)
    (hA : ∀ i j β, HasDerivAt (fun u => MvPowerSeries.coeff β (A u i j))
      (MvPowerSeries.coeff β (B i j)) t) :
    HasDerivAt (fun u => MvPowerSeries.coeff α (A u).det)
      (MvPowerSeries.coeff α (((A t).adjugate * B).trace)) t := by
  classical
  have h := HasDerivAt.fun_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N)))) =>
    (hasDerivAt_coeff_finsetProd Finset.univ (fun j u => A u (σ j) j) (fun j => B (σ j) j)
      t α (fun j _ β => hA (σ j) j β)).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ))
  convert h using 1
  · funext u
    exact coeff_det_expansion (A u) α
  · rw [trace_adjugate_mul_eq_sum_det_updateCol, map_sum]
    simp only [coeff_det_expansion, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = k <;> simp [hj]

/-- First-time differentiation of every coefficient of the formal determinant. -/
theorem hasDerivAt_coeff_integerLaguerreHankelJet (l N d : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℝ) (α : Fin l →₀ ℕ) :
    let ψ (u : ℝ) m := integerLaguerreJet l N d m (u : ℂ)
    HasDerivAt (fun u => MvPowerSeries.coeff α (shiftedHankelDet (ψ u) N lam))
      (MvPowerSeries.coeff α (shiftedHankelDet (ψ t) N lam) -
        (2 * (N : ℂ)⁻¹) * MvPowerSeries.coeff α (shiftedHankelTrace (ψ t) N lam 1)) t := by
  let ψ (u : ℝ) m := integerLaguerreJet l N d m (u : ℂ)
  let A (u : ℝ) := shiftedHankelMatrix (ψ u) N lam 0
  let B := shiftedHankelMatrix (fun m => MvPowerSeries.C ((N : ℂ)⁻¹) *
    (ψ t m - MvPowerSeries.C 2 * ψ t (m+1))) N lam 0
  by_cases hlam : lam.length ≤ N
  · have hA (i j : Fin N) (β : Fin l →₀ ℕ) :
        HasDerivAt (fun u => MvPowerSeries.coeff β (A u i j))
          (MvPowerSeries.coeff β (B i j)) t := by
      simpa only [A, B, ψ, shiftedHankelMatrix, ite_eq_left hlam, Matrix.of_apply, add_zero] using
        (hasDerivAt_coeff_integerLaguerreJet l N d (shiftedHankelIndex N lam i j) (t : ℂ) β).comp_ofReal
    have h := hasDerivAt_coeff_matrix_det A B t α hA
    have hB : B = MvPowerSeries.C (σ := Fin l) ((N : ℂ)⁻¹) • A t -
        MvPowerSeries.C (σ := Fin l) (2 * (N : ℂ)⁻¹) • shiftedHankelMatrix (ψ t) N lam 1 := by
      apply Matrix.ext
      intro i j
      simp only [B, A, shiftedHankelMatrix, ite_eq_left hlam, Matrix.of_apply, add_zero,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, map_mul]
      ring
    rw [hB, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul] at h
    have hh : HasDerivAt (fun u => MvPowerSeries.coeff α (shiftedHankelDet (ψ u) N lam))
        ((N : ℂ)⁻¹ * MvPowerSeries.coeff α (shiftedHankelTrace (ψ t) N lam 0) -
          (2 * (N : ℂ)⁻¹) * MvPowerSeries.coeff α (shiftedHankelTrace (ψ t) N lam 1)) t := by
      simpa only [A, shiftedHankelDet, ite_eq_left hlam, shiftedHankelTrace, map_sub,
        smul_eq_mul, MvPowerSeries.coeff_C_mul] using h
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hc : (N : HigherTimeSeries l) = MvPowerSeries.C (N : ℂ) := (map_natCast _ _).symm
    rw [shiftedHankelTrace_zero, hc, MvPowerSeries.coeff_C_mul, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul] at hh
    exact hh
  · simp only [shiftedHankelDet_eq_zero_of_length_lt _ _ _ (Nat.lt_of_not_ge hlam),
      shiftedHankelTrace_eq_zero_of_length_lt _ _ _ _ (Nat.lt_of_not_ge hlam), map_zero,
      mul_zero, sub_zero]
    exact hasDerivAt_const t 0

private theorem derivation_finsetProd_update {R J : Type*} [CommRing R] [Algebra ℂ R]
    [DecidableEq J] (D : Derivation ℂ R R) (s : Finset J) (f : J → R) :
    D (∏ j ∈ s, f j) = ∑ k ∈ s, ∏ j ∈ s, Function.update f k (D (f k)) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.sum_insert ha, Finset.mul_sum]
    simp only [Finset.prod_insert ha, Function.update_self, Finset.prod_update_of_notMem ha]
    rw [add_comm]
    apply congrArg₂ (· + ·) (mul_comm _ _) ?_
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (show a ≠ k from fun h => ha (h ▸ hk))]

private theorem derivation_det_trace {R : Type*} [CommRing R] [Algebra ℂ R] {N : ℕ}
    (D : Derivation ℂ R R) (A : Matrix (Fin N) (Fin N) R) :
    D A.det = (A.adjugate * A.map D).trace := by
  classical
  rw [trace_adjugate_mul_eq_sum_det_updateCol]
  simp only [Matrix.det_apply', map_sum, Derivation.leibniz, smul_eq_mul,
    Derivation.map_intCast, mul_zero, add_zero, derivation_finsetProd_update, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = k <;> simp [hj, Matrix.map_apply]

/-- A formal higher-time derivative gives the corresponding shifted trace. -/
theorem pderiv_integerLaguerreHankelJet (l N d : ℕ) (hN : 0 < N)
    (lam : HankelPartition) (t : ℂ) (j : Fin l) :
    let ψ := fun m => integerLaguerreJet l N d m t
    MvPowerSeries.pderiv j (shiftedHankelDet ψ N lam) =
      MvPowerSeries.C ((N : ℂ)⁻¹) * shiftedHankelTrace ψ N lam (j.val+2) := by
  let ψ := fun m => integerLaguerreJet l N d m t
  let A := shiftedHankelMatrix ψ N lam 0
  by_cases hlam : lam.length ≤ N
  · have hm : A.map (MvPowerSeries.pderiv j) = MvPowerSeries.C (σ := Fin l) ((N : ℂ)⁻¹) •
        shiftedHankelMatrix ψ N lam (j.val+2) := by
      apply Matrix.ext
      intro i k
      simp only [A, Matrix.map_apply, shiftedHankelMatrix, ite_eq_left hlam, Matrix.of_apply,
        add_zero, Matrix.smul_apply, smul_eq_mul, ψ]
      exact pderiv_integerLaguerreJet l N d (shiftedHankelIndex N lam i k) hN t j
    change MvPowerSeries.pderiv j (shiftedHankelDet ψ N lam) = _
    rw [shiftedHankelDet_eq_det_matrix_of_pos ψ N hN]
    change MvPowerSeries.pderiv j A.det = _
    rw [derivation_det_trace, hm, Matrix.mul_smul, Matrix.trace_smul]
    rfl
  · simp [shiftedHankelDet_eq_zero_of_length_lt _ _ _ (Nat.lt_of_not_ge hlam),
      shiftedHankelTrace_eq_zero_of_length_lt _ _ _ _ (Nat.lt_of_not_ge hlam)]

/-- The size-one initial condition on every coefficient of the formal expansion. -/
theorem integerLaguerreHankelJet_size_one_initialCondition (l N d : ℕ) (hN : 0 < N)
    (t : ℝ) (α : Fin l →₀ ℕ) :
    let ψ (u : ℝ) m := integerLaguerreJet l N d m (u : ℂ)
    let H (u : ℝ) := MvPowerSeries.coeff α (shiftedHankelDet (ψ u) N emptyHankelPartition)
    MvPowerSeries.coeff α (shiftedHankelDet (ψ t) N hookOne) =
      -(N : ℂ)/2 * deriv H t + (N : ℂ)/2 * H t := by
  dsimp only
  have h := (hasDerivAt_coeff_integerLaguerreHankelJet l N d hN emptyHankelPartition t α).deriv
  rw [shiftedHankelTrace_empty_one_eq_hook] at h
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNc] at h
  linear_combination h / 2

/-- Lemma 4.12 on every coefficient of the formal higher-time expansion.
The first formal variable is the second time. -/
theorem integerLaguerreHankelJet_size_two_initialConditions (l N d : ℕ) (hN : 0 < N)
    (t : ℝ) (α : Fin (l+1) →₀ ℕ) :
    let ψ (u : ℝ) m := integerLaguerreJet (l+1) N d m (u : ℂ)
    let F (lam : HankelPartition) (u : ℝ) := MvPowerSeries.coeff α (shiftedHankelDet (ψ u) N lam)
    let H := F emptyHankelPartition
    let G := MvPowerSeries.coeff α (MvPowerSeries.pderiv (0 : Fin (l+1))
      (shiftedHankelDet (ψ t) N emptyHankelPartition))
    F hookTwo t =
      (N : ℂ)^2/8 * iteratedDeriv 2 H t - (N : ℂ)^2/4 * deriv H t +
        (N : ℂ)^2/8 * H t + (N : ℂ)/2 * G ∧
    F hookTwoColumn t =
      (N : ℂ)^2/8 * iteratedDeriv 2 H t - (N : ℂ)^2/4 * deriv H t +
        (N : ℂ)^2/8 * H t - (N : ℂ)/2 * G := by
  dsimp only
  let ψ (u : ℝ) m := integerLaguerreJet (l+1) N d m (u : ℂ)
  let F (lam : HankelPartition) (u : ℝ) := MvPowerSeries.coeff α (shiftedHankelDet (ψ u) N lam)
  let H := F emptyHankelPartition
  let K := F hookOne
  let L := F hookTwo t
  let M := F hookTwoColumn t
  let G := MvPowerSeries.coeff α (MvPowerSeries.pderiv (0 : Fin (l+1))
    (shiftedHankelDet (ψ t) N emptyHankelPartition))
  let c : ℂ := 2*(N : ℂ)⁻¹
  have h1 (u : ℝ) : HasDerivAt H (H u - c*K u) u := by
    have h := hasDerivAt_coeff_integerLaguerreHankelJet (l+1) N d hN emptyHankelPartition u α
    dsimp only at h
    rw [shiftedHankelTrace_empty_one_eq_hook] at h
    exact h
  have h2 : HasDerivAt K (K t - c*(L+M)) t := by
    have h := hasDerivAt_coeff_integerLaguerreHankelJet (l+1) N d hN hookOne t α
    dsimp only at h
    rw [shiftedHankelTrace_hook_one_eq_hooks, map_add] at h
    exact h
  have h1f : deriv H = fun u => H u - c*K u := funext fun u => (h1 u).deriv
  have h1d := (h1 t).deriv
  have hdd : iteratedDeriv 2 H t = (H t - c*K t) - c*(K t - c*(L+M)) := by
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, h1f]
    have hfun : (H - fun y => c * K y) = (fun y => H y - c*K y) := rfl
    rw [← hfun]
    exact ((h1 t).sub (h2.const_mul c)).deriv
  have hg :
      MvPowerSeries.pderiv (0 : Fin (l+1)) (shiftedHankelDet (ψ t) N emptyHankelPartition) =
        MvPowerSeries.C ((N : ℂ)⁻¹) *
          (shiftedHankelDet (ψ t) N hookTwo - shiftedHankelDet (ψ t) N hookTwoColumn) := by
    have h := pderiv_integerLaguerreHankelJet (l+1) N d hN emptyHankelPartition (t : ℂ) 0
    simp only [Fin.val_zero, zero_add, shiftedHankelTrace_empty_two_eq_hooks] at h
    exact h
  have hgd := congrArg (MvPowerSeries.coeff α) hg
  simp only [MvPowerSeries.coeff_C_mul, map_sub] at hgd
  change G = (N : ℂ)⁻¹ * (L-M) at hgd
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  dsimp only [c] at h1d hdd
  field_simp [hNc] at h1d hdd hgd
  change L = (N : ℂ)^2/8 * iteratedDeriv 2 H t - (N : ℂ)^2/4 * deriv H t +
      (N : ℂ)^2/8 * H t + (N : ℂ)/2 * G ∧
    M = (N : ℂ)^2/8 * iteratedDeriv 2 H t - (N : ℂ)^2/4 * deriv H t +
      (N : ℂ)^2/8 * H t - (N : ℂ)/2 * G
  constructor
  · linear_combination ((2*(N : ℂ)*h1d - hdd)/4 - hgd)/2
  · linear_combination ((2*(N : ℂ)*h1d - hdd)/4 + hgd)/2

end ExchangeableArrays
