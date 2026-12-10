module

public import SymplecticOrthogonal.JacobiVandermondePower
import all SymplecticOrthogonal.JacobiLowOrderLaplaceRecurrences
import Batteries.Tactic.OpenPrivate

/-! The arbitrary inverse-power Ward identity behind the Jacobi mixed
Laplace recurrences. It uses the same finite chamber flux as the low-order
calculation and the Vandermonde interaction in every power. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

open private shiftedReciprocalFluxDeriv shiftedReciprocalFluxDeriv_eq
  reciprocalMonomial reciprocalMonomial_single
  reciprocalJacobiBaseWeight integral_jacobiLaw_eq_zero_of_finite_flux
  from SymplecticOrthogonal.JacobiLowOrderLaplaceRecurrences

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The Vandermonde interaction for the flux `(1-x)x^(-k)`. -/
def jacobiFluxInteraction {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  match k with
  | 0 => (N : ℝ) * ((N : ℝ) - 1)
  | k + 1 => jacobiInversePowerInteraction (k + 1) x - jacobiInversePowerInteraction k x

private theorem sum_mul_jacobiVandermondePartial_eq_fluxInteraction {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, x i ≠ 0) (k : ℕ) :
    (∑ i, ((1 - x i) * (x i)⁻¹ ^ k) * jacobiVandermondePartial i x) =
      -jacobiFluxInteraction k x * InverseWishart.vandermonde x ^ 2 := by
  cases k with
  | zero =>
      simpa only [jacobiFluxInteraction, pow_zero, mul_one, neg_mul] using
        sum_jacobiVandermondePartial x
  | succ k => exact sum_shifted_inv_pow_mul_jacobiVandermondePartial hx k

/-- The undeleted terms in the Ward identity, in the unscaled Laplace time. -/
def jacobiPowerWard {N : ℕ} (a b s : ℝ) (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  (a - (k : ℝ) - s) * finitePowerSum (k + 1) x -
    (a - (k : ℝ) + b + 1) * finitePowerSum k x +
    s * finitePowerSum (k + 2) x - jacobiFluxInteraction k x

theorem jacobiPowerWard_zero {N : ℕ} (a b s : ℝ) (x : Fin N → ℝ) :
    jacobiPowerWard a b s 0 x =
      (a - s) * finitePowerSum 1 x - (N : ℝ) * ((N : ℝ) + a + b) + s * finitePowerSum 2 x := by
  unfold jacobiPowerWard jacobiFluxInteraction
  have h₀ : finitePowerSum 0 x = (N : ℝ) := by simp [finitePowerSum]
  simp only [Nat.cast_zero, sub_zero, zero_add, h₀]
  ring

theorem jacobiPowerWard_succ {N : ℕ} (a b s : ℝ) (k : ℕ) (x : Fin N → ℝ) :
    jacobiPowerWard a b s (k + 1) x =
      (a - s) * finitePowerSum (k + 2) x - (a + b) * finitePowerSum (k + 1) x +
        s * finitePowerSum (k + 3) x -
        (∑ l ∈ Finset.range (k + 1), finitePowerSum (l + 1) x * finitePowerSum (k + 1 - l) x) +
        (∑ l ∈ Finset.range k, finitePowerSum (l + 1) x * finitePowerSum (k - l) x) := by
  simp only [jacobiPowerWard, jacobiFluxInteraction, jacobiInversePowerInteraction,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

private theorem sum_shiftedReciprocalFluxDeriv_eq_powerWard {N : ℕ} (a b s : ℝ)
    (e : Fin N → ℕ) (k : ℕ) {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) :
    (∑ i, shiftedReciprocalFluxDeriv a b s e i k x) =
      realJacobiDensity N a b x * (Real.exp (-s * finitePowerSum 1 x) *
        reciprocalMonomial e x *
        (jacobiPowerWard a b s k x - ∑ i, (e i : ℝ) * ((x i)⁻¹ ^ (k + 1) - (x i)⁻¹ ^ k))) := by
  have hcoef :
      (∑ i, ((a - (e i + k : ℕ)) * ((x i)⁻¹ ^ (k + 1) - (x i)⁻¹ ^ k) -
        (b + 1) * (x i)⁻¹ ^ k + s * ((x i)⁻¹ ^ (k + 2) - (x i)⁻¹ ^ (k + 1)))) =
        (a - (k : ℝ) - s) * finitePowerSum (k + 1) x -
          (a - (k : ℝ) + b + 1) * finitePowerSum k x + s * finitePowerSum (k + 2) x -
          ∑ i, (e i : ℝ) * ((x i)⁻¹ ^ (k + 1) - (x i)⁻¹ ^ k) := by
    calc
      _ = ∑ i, ((a - (k : ℝ) - s) * (x i)⁻¹ ^ (k + 1) -
          (a - (k : ℝ) + b + 1) * (x i)⁻¹ ^ k + s * (x i)⁻¹ ^ (k + 2) -
          (e i : ℝ) * ((x i)⁻¹ ^ (k + 1) - (x i)⁻¹ ^ k)) := by
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        finitePowerSum]
  simp only [shiftedReciprocalFluxDeriv_eq a b s e _ k hx]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_mul_jacobiVandermondePartial_eq_fluxInteraction (fun i => (hx i).ne'), hcoef]
  unfold reciprocalJacobiBaseWeight realJacobiDensity jacobiPowerWard
  ring

/-- Integration by parts for any single reciprocal monomial insertion. -/
theorem integral_jacobiPowerWard_monomial {N : ℕ} (a : ℝ) {b s : ℝ}
    (hb : -1 < b) (hs : 0 < s) (e : Fin N → ℕ) (k : ℕ) :
    (∫ x, Real.exp (-s * finitePowerSum 1 x) * (∏ i, (x i)⁻¹ ^ e i) *
      (jacobiPowerWard a b s k x -
        ∑ i, (e i : ℝ) * ((x i)⁻¹ ^ (k + 1) - (x i)⁻¹ ^ k)) ∂jacobiLaw N a b) = 0 := by
  apply integral_jacobiLaw_eq_zero_of_finite_flux a hb hs k (fun _ : Fin 1 => e)
  intro x hx
  simp only [Fin.sum_univ_one, sum_shiftedReciprocalFluxDeriv_eq_powerWard a b s e k
    (fun i => (hx.2 i).1), reciprocalMonomial]

private def assignedInversePowers {N m : ℕ} (orders : Fin m → ℕ)
    (label : Fin m → Fin N) : Fin N → ℕ :=
  ∑ j, Pi.single (label j) (orders j)

private theorem reciprocalMonomial_assignedInversePowers {N m : ℕ}
    (orders : Fin m → ℕ) (label : Fin m → Fin N) (x : Fin N → ℝ) :
    reciprocalMonomial (assignedInversePowers orders label) x =
      ∏ j, (x (label j))⁻¹ ^ orders j := by
  unfold reciprocalMonomial assignedInversePowers
  simp only [Finset.sum_apply]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => reciprocalMonomial_single (label j) (orders j) x

private theorem sum_assignedInversePowers_mul {N m : ℕ} (orders : Fin m → ℕ)
    (label : Fin m → Fin N) (f : Fin N → ℝ) :
    (∑ i, (assignedInversePowers orders label i : ℝ) * f i) =
      ∑ r, (orders r : ℝ) * f (label r) := by
  simp only [assignedInversePowers, Finset.sum_apply, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (label j)]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem sum_assignment_mul_pow {N m : ℕ} (orders : Fin m → ℕ)
    (x : Fin N → ℝ) (r : Fin m) (k : ℕ) :
    (∑ label : Fin m → Fin N, (∏ j, (x (label j))⁻¹ ^ orders j) * (x (label r))⁻¹ ^ k) =
      finitePowerSum (orders r + k) x *
        ∏ j ∈ Finset.univ.erase r, finitePowerSum (orders j) x := by
  let shifted := Function.update orders r (orders r + k)
  calc
    _ = ∑ label : Fin m → Fin N, ∏ j, (x (label j))⁻¹ ^ shifted j := by
      apply Finset.sum_congr rfl
      intro label _
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r),
        ← Finset.prod_erase_mul Finset.univ (fun j => (x (label j))⁻¹ ^ shifted j)
          (Finset.mem_univ r), mul_assoc, ← pow_add]
      simp only [shifted, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    _ = ∏ j, finitePowerSum (shifted j) x :=
      (Fintype.prod_sum (fun j i => (x i)⁻¹ ^ shifted j)).symm
    _ = _ := by
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r)]
      simp only [shifted, Function.update_self, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem sum_assignment_correction {N m : ℕ} (orders : Fin m → ℕ) (x : Fin N → ℝ)
    (k : ℕ) :
    (∑ label : Fin m → Fin N, reciprocalMonomial (assignedInversePowers orders label) x *
      (∑ i, (assignedInversePowers orders label i : ℝ) * ((x i)⁻¹ ^ (k + 1) - (x i)⁻¹ ^ k))) =
      ∑ r, (orders r : ℝ) * (finitePowerSum (orders r + (k + 1)) x -
        finitePowerSum (orders r + k) x) * ∏ j ∈ Finset.univ.erase r, finitePowerSum (orders j) x := by
  simp_rw [sum_assignedInversePowers_mul, reciprocalMonomial_assignedInversePowers, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  calc
    _ = (orders r : ℝ) *
        ((∑ label : Fin m → Fin N, (∏ j, (x (label j))⁻¹ ^ orders j) *
          (x (label r))⁻¹ ^ (k + 1)) -
         (∑ label : Fin m → Fin N, (∏ j, (x (label j))⁻¹ ^ orders j) *
          (x (label r))⁻¹ ^ k)) := by
      simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [sum_assignment_mul_pow, sum_assignment_mul_pow]; ring

/-- The Jacobi Ward identity with arbitrarily many inverse power-sum insertions. -/
theorem integral_jacobiPowerWard_prod {N m : ℕ} (a : ℝ) {b s : ℝ}
    (hb : -1 < b) (hs : 0 < s) (orders : Fin m → ℕ) (k : ℕ) :
    (∫ x, Real.exp (-s * finitePowerSum 1 x) *
      ((∏ j, finitePowerSum (orders j) x) * jacobiPowerWard a b s k x -
        ∑ r, (orders r : ℝ) * (finitePowerSum (orders r + (k + 1)) x -
          finitePowerSum (orders r + k) x) * ∏ j ∈ Finset.univ.erase r,
            finitePowerSum (orders j) x) ∂jacobiLaw N a b) = 0 := by
  apply integral_jacobiLaw_eq_zero_of_finite_flux a hb hs k (assignedInversePowers orders)
  intro x hx
  have hprod : (∑ label : Fin m → Fin N,
      reciprocalMonomial (assignedInversePowers orders label) x) =
        ∏ j, finitePowerSum (orders j) x := by
    simp_rw [reciprocalMonomial_assignedInversePowers]
    exact (Fintype.prod_sum (fun j i => (x i)⁻¹ ^ orders j)).symm
  simp only [sum_shiftedReciprocalFluxDeriv_eq_powerWard a b s _ k (fun i => (hx.2 i).1)]
  rw [← Finset.mul_sum]
  simp only [mul_assoc]
  have hCorrection := sum_assignment_correction orders x k
  simp only [mul_assoc] at hCorrection
  rw [← Finset.mul_sum, ← hprod, ← hCorrection,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

end SymplecticOrthogonal
