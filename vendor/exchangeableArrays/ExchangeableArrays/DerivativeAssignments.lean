module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Fin

/-! The higher Leibniz rule for (34), with derivative slots assigned to factors.
Collecting assignments with the same fibre sizes gives the multinomial weights. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace ExchangeableArrays

/-- The number of derivative slots assigned to factor `i`. -/
def derivativeOrder {ι : Type*} [DecidableEq ι] {n : ℕ} (a : Fin n → ι) (i : ι) : ℕ :=
  (univ.filter (fun k => a k = i)).card

theorem sum_derivativeOrder {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : Fin n → ι) : ∑ i, derivativeOrder a i = n := by
  simpa [derivativeOrder] using sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n))
    (univ : Finset ι) a

private theorem derivativeOrder_cons {ι : Type*} [DecidableEq ι] {n : ℕ}
    (i : ι) (a : Fin n → ι) (j : ι) :
    derivativeOrder (Fin.cons i a) j =
      if i = j then derivativeOrder a j + 1 else derivativeOrder a j := by
  simp only [derivativeOrder, Fin.card_filter_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The iterated product derivative sums over all ways to assign its labelled
derivative slots. The formula includes an empty product and order zero. -/
theorem iteratedDeriv_finsetProd_assignments {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField R] (f : ι → R → R) (hf : ∀ i, ContDiff R ⊤ (f i)) (n : ℕ) :
    iteratedDeriv n (fun t => ∏ i, f i t) =
      fun t => ∑ a : Fin n → ι, ∏ i, iteratedDeriv (derivativeOrder a i) (f i) t := by
  classical
  induction n with
  | zero =>
    funext t
    simp [derivativeOrder]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hFactor (a : Fin n → ι) (i : ι) :
        HasDerivAt (iteratedDeriv (derivativeOrder a i) (f i))
          (iteratedDeriv (derivativeOrder a i + 1) (f i) t) t := by
      rw [iteratedDeriv_succ]
      exact ((hf i).differentiable_iteratedDeriv _ (by simp) t).hasDerivAt
    have hProduct (a : Fin n → ι) :=
      HasDerivAt.fun_finsetProd (u := univ) (fun i _ => hFactor a i)
    calc
      _ = ∑ a : Fin n → ι, ∑ i : ι,
          (∏ j ∈ univ.erase i, iteratedDeriv (derivativeOrder a j) (f j) t) *
            iteratedDeriv (derivativeOrder a i + 1) (f i) t := by
        simpa only [smul_eq_mul] using (HasDerivAt.fun_sum (u := univ) (fun a _ => hProduct a)).deriv
      _ = ∑ a : Fin n → ι, ∑ i : ι,
            ∏ j, iteratedDeriv (derivativeOrder (Fin.cons i a) j) (f j) t := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
        let g (j : ι) := iteratedDeriv (derivativeOrder (Fin.cons i a) j) (f j) t
        change _ = ∏ j, g j
        rw [← prod_erase_mul univ g (mem_univ i)]
        congr 1
        · refine prod_congr rfl fun j hj => ?_
          dsimp only [g]
          rw [derivativeOrder_cons, ite_eq_right (ne_of_mem_erase hj).symm]
        · dsimp only [g]
          rw [derivativeOrder_cons, ite_eq_left rfl]
      _ = ∑ a : Fin (n + 1) → ι, ∏ j, iteratedDeriv (derivativeOrder a j) (f j) t := by
        rw [sum_comm, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (Fin.consEquiv (fun _ => ι)) _ _ (fun _ => rfl)

end ExchangeableArrays
