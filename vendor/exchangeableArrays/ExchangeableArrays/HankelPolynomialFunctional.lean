module

public import ExchangeableArrays.IntegerLaguerreEntries
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The product of the entry functionals of a Hankel matrix. On each
monomial it takes the product of the corresponding shifted entries.
The scalar recurrence can then be applied to a single exponent and
summed across the columns of the determinant. -/

@[expose] public section
noncomputable section

open Finset MvPolynomial
open scoped BigOperators

namespace ExchangeableArrays

def hankelPolynomialFunctional {N : ℕ} (ψ : ℕ → ℂ) :
    MvPolynomial (Fin N) ℂ →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun α : Fin N →₀ ℕ => ∏ i : Fin N, ψ (α i))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

@[simp] theorem hankelPolynomialFunctional_monomial {N : ℕ} (ψ : ℕ → ℂ)
    (α : Fin N →₀ ℕ) (c : ℂ) :
    hankelPolynomialFunctional ψ (monomial α c) = c * ∏ i : Fin N, ψ (α i) := by
  change Finsupp.linearCombination ℂ (fun α : Fin N →₀ ℕ => ∏ i : Fin N, ψ (α i))
    (Finsupp.single α c) = _
  simp [smul_eq_mul]

private theorem monomial_mul_X_pow {N : ℕ} (α : Fin N →₀ ℕ) (c : ℂ)
    (i : Fin N) (a : ℕ) :
    X i ^ a * monomial α c = monomial (Finsupp.single i a + α) c := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private theorem hankelPolynomialFunctional_mul_X_pow_monomial {N : ℕ} (ψ : ℕ → ℂ)
    (α : Fin N →₀ ℕ) (c : ℂ) (i : Fin N) (a : ℕ) :
    hankelPolynomialFunctional ψ (X i ^ a * monomial α c) =
      (c * ∏ j ∈ univ.erase i, ψ (α j)) * ψ (α i+a) := by
  classical
  rw [monomial_mul_X_pow, hankelPolynomialFunctional_monomial,
    ← Finset.prod_erase_mul _ _ (mem_univ i), Finsupp.add_apply, Finsupp.single_eq_same,
    ← mul_assoc, add_comm a]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), zero_add]

private theorem derivation_term_monomial {N : ℕ} (ψ : ℕ → ℂ)
    (α : Fin N →₀ ℕ) (c : ℂ) (i : Fin N) :
    hankelPolynomialFunctional ψ ((X i^2-X i) * pderiv i (monomial α c)) =
      ((α i : ℂ) * c * ∏ j ∈ univ.erase i, ψ (α j)) * (ψ (α i+1) - ψ (α i)) := by
  classical
  rw [show (X i ^ 2 - X i : MvPolynomial (Fin N) ℂ) = (X i-1)*X i by ring,
    mul_assoc, X_mul_pderiv_monomial, mul_smul_comm, map_nsmul,
    sub_mul, one_mul, map_sub, hankelPolynomialFunctional_monomial]
  rw [show hankelPolynomialFunctional ψ (X i * monomial α c) =
    (c * ∏ j ∈ univ.erase i, ψ (α j)) * ψ (α i+1) by
    simpa only [pow_one] using hankelPolynomialFunctional_mul_X_pow_monomial ψ α c i 1]
  rw [← Finset.prod_erase_mul _ _ (mem_univ i)]
  simp only [nsmul_eq_mul]
  ring

/-- The cleared scalar recurrence lifted to the operator that raises one
coordinate exponent of the polynomial inserted in the determinant. -/
theorem hankelPolynomialFunctional_integerLaguerre_contiguous {N d : ℕ}
    (hN : 0 < N) (t : ℂ) (i : Fin N) (P : MvPolynomial (Fin N) ℂ) :
    let L := hankelPolynomialFunctional (fun m => integerLaguerreEntry N d m t)
    2*t*L (X i^2 * P) =
      (N : ℂ)*(d : ℂ)*L P +
      (-(2 : ℂ)*(N : ℂ)*(d : ℂ)+2*t)*L (X i * P) +
      (N : ℂ)*L ((X i^2-X i)*pderiv i P) := by
  classical
  dsimp only
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
    let ψ := fun m => integerLaguerreEntry N d m t
    change 2*t*hankelPolynomialFunctional ψ (X i^2 * monomial α c) =
      (N : ℂ)*(d : ℂ)*hankelPolynomialFunctional ψ (monomial α c) +
      (-(2 : ℂ)*(N : ℂ)*(d : ℂ)+2*t)*hankelPolynomialFunctional ψ (X i * monomial α c) +
      (N : ℂ)*hankelPolynomialFunctional ψ ((X i^2-X i)*pderiv i (monomial α c))
    rw [hankelPolynomialFunctional_mul_X_pow_monomial,
      derivation_term_monomial, hankelPolynomialFunctional_monomial]
    conv_rhs =>
      rw [← Finset.prod_erase_mul _ _ (mem_univ i)]
    rw [show hankelPolynomialFunctional ψ (X i * monomial α c) =
      (c * ∏ j ∈ univ.erase i, ψ (α j)) * ψ (α i+1) by
      simpa only [pow_one] using
        hankelPolynomialFunctional_mul_X_pow_monomial ψ α c i 1]
    have hrec := integerLaguerreEntry_contiguous N d (α i) hN t
    change 2*t*ψ (α i+2) = _ at hrec
    linear_combination (c * ∏ j ∈ univ.erase i, ψ (α j)) * hrec
  | add P Q hP hQ =>
    simp only [mul_add, map_add]
    linear_combination hP + hQ


/-- The polynomial that acts as the first-time derivative under the
product moment functional. -/
def hankelFirstTimeMultiplier (N : ℕ) : MvPolynomial (Fin N) ℂ :=
  1 - C (2 / (N : ℂ)) * (∑ i : Fin N, X i)

private theorem hankelPolynomialFunctional_hankelFirstTimeMultiplier {N : ℕ}
    (ψ : ℕ → ℂ) (P : MvPolynomial (Fin N) ℂ) :
    hankelPolynomialFunctional ψ (hankelFirstTimeMultiplier N * P) =
      hankelPolynomialFunctional ψ P - (2/(N : ℂ)) *
        ∑ i : Fin N, hankelPolynomialFunctional ψ (X i * P) := by
  rw [hankelFirstTimeMultiplier, sub_mul, one_mul, map_sub, mul_assoc, sum_mul,
    ← smul_eq_C_mul, map_smul, map_sum, smul_eq_mul]

/-- Differentiation in the first time is multiplication by
`1 - (2/N) ∑ X_i` under the entry functional. -/
theorem hasDerivAt_hankelPolynomialFunctional_integerLaguerre {N d : ℕ}
    (hN : 0 < N) (P : MvPolynomial (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => hankelPolynomialFunctional
      (fun m => integerLaguerreEntry N d m (u : ℂ)) P)
      (hankelPolynomialFunctional (fun m => integerLaguerreEntry N d m (t : ℂ))
        (hankelFirstTimeMultiplier N * P)) t := by
  classical
  let ψ (u : ℝ) (m : ℕ) := integerLaguerreEntry N d m (u : ℂ)
  change HasDerivAt (fun u => hankelPolynomialFunctional (ψ u) P)
    (hankelPolynomialFunctional (ψ t) (hankelFirstTimeMultiplier N * P)) t
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
    have hm (i : Fin N) : HasDerivAt (fun u : ℝ => ψ u (α i))
        ((ψ t (α i) - 2*ψ t (α i+1))/(N : ℂ)) t :=
      (hasDerivAt_integerLaguerreEntry N d (α i) (t : ℂ)).comp_ofReal
    have hprod := (HasDerivAt.fun_finsetProd
      (fun i (_ : i ∈ (univ : Finset (Fin N))) => hm i)).const_mul c
    simp only [hankelPolynomialFunctional_monomial]
    convert hprod using 1
    rw [hankelPolynomialFunctional_hankelFirstTimeMultiplier, mul_sum]
    simp only [hankelPolynomialFunctional_monomial]
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hconst : (∑ i : Fin N, (N : ℂ)⁻¹*(c*∏ j, ψ t (α j))) = c*∏ j, ψ t (α j) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hN', one_mul]
    rw [← hconst, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    have he : hankelPolynomialFunctional (ψ t) (X i * monomial α c) =
        (c * ∏ j ∈ univ.erase i, ψ t (α j)) * ψ t (α i+1) := by
      simpa only [pow_one] using
        hankelPolynomialFunctional_mul_X_pow_monomial (ψ t) α c i 1
    rw [he, ← Finset.prod_erase_mul _ _ (mem_univ i)]
    simp only [div_eq_mul_inv]
    ring
  | add P Q hP hQ =>
    simpa only [mul_add, map_add] using hP.fun_add hQ

theorem iteratedDeriv_hankelPolynomialFunctional_integerLaguerre {N d : ℕ}
    (hN : 0 < N) (P : MvPolynomial (Fin N) ℂ) (j : ℕ) :
    iteratedDeriv j (fun u : ℝ =>
      hankelPolynomialFunctional (fun m => integerLaguerreEntry N d m (u : ℂ)) P) =
      fun u : ℝ => hankelPolynomialFunctional (fun m => integerLaguerreEntry N d m (u : ℂ))
        (hankelFirstTimeMultiplier N ^ j * P) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [(hasDerivAt_hankelPolynomialFunctional_integerLaguerre hN _ t).deriv]
    rw [pow_succ', mul_assoc]

end ExchangeableArrays
