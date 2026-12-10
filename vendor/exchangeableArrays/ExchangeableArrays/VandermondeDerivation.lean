module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-! Polynomial derivations for the shifted Hankel recurrence. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace ExchangeableArrays

/-- The power sum of the formal eigenvalue coordinates. -/
def mvPowerSum (N r : ℕ) : MvPolynomial (Fin N) ℂ :=
  ∑ i : Fin N, X i ^ r

/-- The Vandermonde polynomial, with one factor for each strictly ordered pair. -/
def hankelVandermonde (N : ℕ) : MvPolynomial (Fin N) ℂ :=
  ∏ ij ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun ij => ij.1 < ij.2),
    (X ij.2 - X ij.1)

/-- The derivation obtained by weighting partial derivative `i` by `X i^(h+1)`. -/
def hankelShiftDeriv (N h : ℕ) :
    Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) :=
  ∑ i : Fin N, ((X i : MvPolynomial (Fin N) ℂ) ^ (h+1)) • pderiv i

theorem hankelShiftDeriv_apply (N h : ℕ) (f : MvPolynomial (Fin N) ℂ) :
    hankelShiftDeriv N h f = ∑ i : Fin N, X i ^ (h+1) * pderiv i f := by
  unfold hankelShiftDeriv
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp only [Derivation.coe_smul_linearMap, LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul]

theorem hankelShiftDeriv_mul (N h : ℕ) (f g : MvPolynomial (Fin N) ℂ) :
    hankelShiftDeriv N h (f*g) = hankelShiftDeriv N h f * g + f * hankelShiftDeriv N h g := by
  simpa only [smul_eq_mul, mul_comm g, add_comm] using (hankelShiftDeriv N h).leibniz f g

@[simp] theorem hankelShiftDeriv_X (N h : ℕ) (j : Fin N) :
    hankelShiftDeriv N h (X j) = X j ^ (h+1) := by
  rw [hankelShiftDeriv_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    simp [MvPolynomial.pderiv_X_of_ne hne.symm]
  · simp

/-- The derivation increases the power-sum index by its shift order. -/
theorem hankelShiftDeriv_mvPowerSum (N h r : ℕ) :
    hankelShiftDeriv N h (mvPowerSum N r) = C (r : ℂ) * mvPowerSum N (r+h) := by
  cases r with
  | zero => simp [mvPowerSum]
  | succ r =>
    simp only [mvPowerSum, map_sum, Finset.mul_sum, map_natCast]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hankelShiftDeriv N h).leibniz_pow, nsmul_eq_mul, smul_eq_mul, hankelShiftDeriv_X,
      Nat.succ_sub_one, ← pow_add]
    congr 2
    omega

private def geometricPairFactor (N h : ℕ) (ij : Fin N × Fin N) : MvPolynomial (Fin N) ℂ :=
  ∑ a ∈ Finset.range (h+1), X ij.2 ^ a * X ij.1 ^ (h-a)

private theorem hankelShiftDeriv_difference (N h : ℕ) (ij : Fin N × Fin N) :
    hankelShiftDeriv N h (X ij.2 - X ij.1) =
      (X ij.2 - X ij.1) * geometricPairFactor N h ij := by
  rw [map_sub, hankelShiftDeriv_X, hankelShiftDeriv_X, geometricPairFactor,
    mul_comm (X ij.2 - X ij.1)]
  simpa only [Nat.add_sub_cancel] using
    (geom_sum₂_mul (X ij.2 : MvPolynomial (Fin N) ℂ) (X ij.1) (h+1)).symm

private theorem hankelShiftDeriv_prod_differences (N h : ℕ) (s : Finset (Fin N × Fin N)) :
    hankelShiftDeriv N h (∏ ij ∈ s, (X ij.2 - X ij.1)) =
      (∏ ij ∈ s, (X ij.2 - X ij.1)) * ∑ ij ∈ s, geometricPairFactor N h ij := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert ij s hij ih =>
    simp only [Finset.prod_insert hij, Finset.sum_insert hij, hankelShiftDeriv_mul,
      hankelShiftDeriv_difference, ih]
    ring

private theorem sum_geometricPairFactor (N h : ℕ) :
    (∑ ij : Fin N × Fin N, geometricPairFactor N h ij) =
      ∑ a ∈ Finset.range (h+1), mvPowerSum N a * mvPowerSum N (h-a) := by
  unfold geometricPairFactor mvPowerSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type_right]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private theorem sum_geometricPairFactor_diag (N h : ℕ) :
    (∑ ij ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun ij => ij.1 = ij.2),
      geometricPairFactor N h ij) = C ((h+1 : ℕ) : ℂ) * mvPowerSum N h := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [map_natCast C, mvPowerSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [geometricPairFactor, Nat.add_sub_cancel] using
    geom_sum₂_self (X i : MvPolynomial (Fin N) ℂ) (h+1)

private theorem geometricPairFactor_swap (N h : ℕ) (ij : Fin N × Fin N) :
    geometricPairFactor N h ij.swap = geometricPairFactor N h ij := by
  simpa only [geometricPairFactor, Prod.fst_swap, Prod.snd_swap, Nat.add_sub_cancel] using
    geom_sum₂_comm (X ij.1 : MvPolynomial (Fin N) ℂ) (X ij.2) (h+1)

private theorem two_mul_sum_geometricPairFactor_lt (N h : ℕ) :
    2 * (∑ ij ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun ij => ij.1 < ij.2),
      geometricPairFactor N h ij) =
      (∑ a ∈ Finset.range (h+1), mvPowerSum N a * mvPowerSum N (h-a)) -
        C ((h+1 : ℕ) : ℂ) * mvPowerSum N h := by
  let U := (Finset.univ : Finset (Fin N × Fin N))
  let g := geometricPairFactor N h
  have hsplit : (∑ ij ∈ U, g ij) =
      (∑ ij ∈ U.filter (fun ij => ij.1 < ij.2), g ij) +
      (∑ ij ∈ U.filter (fun ij => ij.1 = ij.2), g ij) +
      (∑ ij ∈ U.filter (fun ij => ij.2 < ij.1), g ij) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij _
    rcases lt_trichotomy ij.1 ij.2 with hij | hij | hij
    · simp [hij, hij.ne, not_lt_of_gt hij]
    · simp [hij]
    · simp [hij, hij.ne', not_lt_of_gt hij]
  have hswap : (∑ ij ∈ U.filter (fun ij => ij.2 < ij.1), g ij) =
      ∑ ij ∈ U.filter (fun ij => ij.1 < ij.2), g ij := by
    simp only [U, Finset.sum_filter]
    simpa only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, g,
      geometricPairFactor_swap] using
      Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N))
        (fun ij => if ij.1 < ij.2 then g ij else 0)
  change 2 * (∑ ij ∈ U.filter (fun ij => ij.1 < ij.2), g ij) = _
  rw [← sum_geometricPairFactor, ← sum_geometricPairFactor_diag]
  change _ = (∑ ij ∈ U, g ij) - ∑ ij ∈ U.filter (fun ij => ij.1 = ij.2), g ij
  rw [hsplit, hswap]
  ring

/-- The derivative of the squared Vandermonde, with all variable differences
cancelled by their polynomial geometric sums. -/
theorem hankelShiftDeriv_hankelVandermonde_sq (N h : ℕ) :
    hankelShiftDeriv N h (hankelVandermonde N ^ 2) =
      hankelVandermonde N ^ 2 *
        ((∑ a ∈ Finset.range (h+1), mvPowerSum N a * mvPowerSum N (h-a)) -
          C ((h+1 : ℕ) : ℂ) * mvPowerSum N h) := by
  let s := (Finset.univ : Finset (Fin N × Fin N)).filter (fun ij => ij.1 < ij.2)
  have hΔ : hankelShiftDeriv N h (hankelVandermonde N) =
      hankelVandermonde N * ∑ ij ∈ s, geometricPairFactor N h ij :=
    hankelShiftDeriv_prod_differences N h s
  calc
    hankelShiftDeriv N h (hankelVandermonde N ^ 2) =
        hankelVandermonde N ^ 2 * (2 * ∑ ij ∈ s, geometricPairFactor N h ij) := by
      rw [pow_two, hankelShiftDeriv_mul, hΔ]
      ring
    _ = _ := by
      rw [two_mul_sum_geometricPairFactor_lt]

end ExchangeableArrays
