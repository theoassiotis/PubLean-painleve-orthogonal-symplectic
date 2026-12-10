module

public import SineBetaBKT.FangSystem
public import SineBetaBKT.FourierSeries
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Fang arXiv:2609.17596v1, §4.1: the polynomial generating transform.
Column j corresponds to the original integer mode j-m. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open Polynomial

namespace SineBetaBKT.Fang.Krawtchouk

def plus : ℂ[X] := 1+C (1/2)*X
def minus : ℂ[X] := 1-C (1/2)*X
def basis (p q : ℕ) : ℂ[X] := plus^p*minus^q

def polynomial (m j : ℕ) : ℂ[X] := basis j (2*m-j)

def P (m r j : ℕ) : ℂ := (polynomial m j).coeff r/(Nat.choose (2*m) r:ℂ)

def weight (m j : ℕ) : ℂ := (-1:ℂ)^(m+j)*(Nat.choose (2*m) j:ℂ)/(Nat.choose (2*m) m:ℂ)

def S (m r j : ℕ) : ℂ := weight m j*P m r j

def transform (m : ℕ) (u : ℤ → ℂ) (r : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (2*m+1), S m r j*u ((j:ℤ)-(m:ℤ))

@[simp] theorem coeff_basis_zero (p q : ℕ) : (basis p q).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [basis, plus, minus]

@[simp] theorem P_zero (m j : ℕ) : P m 0 j = 1 := by simp [P, polynomial]
@[simp] theorem S_zero (m j : ℕ) : S m 0 j = weight m j := by simp [S]

theorem plus_mul_minus : plus*minus = 1-C (1/4)*X^2 := by
  apply Polynomial.funext
  intro z
  simp only [plus,minus,eval_mul,eval_add,eval_sub,eval_one,eval_C,eval_X,eval_pow]
  ring
@[simp] theorem derivative_plus : derivative plus = C (1/2) := by simp [plus]
@[simp] theorem derivative_minus : derivative minus = -C (1/2) := by simp [minus]

/-- The generating polynomial satisfies a first order differential equation. -/
theorem basis_differential (p q : ℕ) :
    (plus*minus)*(derivative (basis p q)) =
      (C (((p:ℂ)-(q:ℂ))/2)-C (((p:ℂ)+(q:ℂ))/4)*X)*basis p q := by
  cases p <;> cases q <;>
    simp only [basis, pow_zero, one_mul, mul_one, derivative_one, derivative_mul,
      derivative_pow_succ, derivative_plus, derivative_minus] <;>
    apply Polynomial.funext <;> intro z <;>
    simp only [plus,minus,Nat.cast_zero,Nat.cast_succ,eval_mul,eval_add,eval_sub,
      eval_C,eval_pow,eval_X,eval_one,eval_zero,eval_neg] <;> ring

def leadingConstant (m : ℕ) : ℂ := (-1:ℂ)^m/(Nat.choose (2*m) m:ℂ)

/-- The binomial generating calculation behind Fang (35). -/
theorem weighted_generating_sum (m : ℕ) :
    (∑ j ∈ Finset.range (2*m+1), C (weight m j)*polynomial m j) =
      C (leadingConstant m)*X^(2*m) := by
  apply Polynomial.funext
  intro z
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,polynomial,basis,
    plus,minus,eval_add,eval_sub,eval_one]
  calc
    (∑ j ∈ Finset.range (2*m+1), weight m j*((1+1/2*z)^j*(1-1/2*z)^(2*m-j))) =
        leadingConstant m*∑ j ∈ Finset.range (2*m+1), (-(1+1/2*z))^j*(1-1/2*z)^(2*m-j)*(Nat.choose (2*m) j:ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold weight leadingConstant
      rw [pow_add, show (-(1+1/2*z))^j = (-1:ℂ)^j*(1+1/2*z)^j from neg_pow _ _]
      ring
    _ = leadingConstant m*((-(1+1/2*z))+(1-1/2*z))^(2*m) := by rw [add_pow]
    _ = leadingConstant m*z^(2*m) := by
      rw [show (-(1+1/2*z))+(1-1/2*z) = -z by ring, neg_pow]
      simp [pow_mul]

/-- Exact leading transform vector, with no invertibility premise on S. -/
theorem transform_one (m r : ℕ) (hr : r ≤ 2*m) :
    transform m (fun _ => 1) r = lastVector m (leadingConstant m) r := by
  have hc := congrArg (fun f : ℂ[X] => f.coeff r) (weighted_generating_sum m)
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at hc
  have hne : (Nat.choose (2*m) r:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  unfold transform S P
  simp only [mul_one]
  simp_rw [← mul_div_assoc]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hc]
  unfold lastVector
  by_cases he : r = 2*m
  · subst r
    simp
  · simp [he]

/-- Euler differentiation in the generating variable. -/
def theta (f : ℂ[X]) : ℂ[X] := X*derivative f

/-- The polynomial differential operator displayed after Fang (37). -/
def spectral (N : ℕ) (f : ℂ[X]) : ℂ[X] :=
  theta (theta f)+C (1-(N:ℂ))*theta f-C (N:ℂ)*f-
    C (1/4)*X^2*(C ((N:ℂ)*((N:ℂ)-1))*f-C (2*(N:ℂ)-1)*theta f+theta (theta f))

theorem basis_lower_shift (p q : ℕ) :
    (plus*minus)*(C (p:ℂ)*basis (p-1) (q+1)) = C (p:ℂ)*minus^2*basis p q := by
  cases p <;> simp only [basis,Nat.cast_zero,C_0,zero_mul,Nat.succ_sub_one,pow_succ] <;> ring

theorem basis_upper_shift (p q : ℕ) :
    (plus*minus)*(C (q:ℂ)*basis (p+1) (q-1)) = C (q:ℂ)*plus^2*basis p q := by
  cases q <;> simp only [basis,Nat.cast_zero,C_0,zero_mul,Nat.succ_sub_one,pow_succ] <;> ring

/-- Exact generating-polynomial form of Fang's coefficient identity (37). -/
theorem basis_spectral (p q : ℕ) :
    C ((p:ℂ)*(((p:ℂ)-(q:ℂ))/2-1))*basis (p-1) (q+1)-
      C (2*(((p:ℂ)-(q:ℂ))/2)^2)*basis p q-
      C ((q:ℂ)*(((p:ℂ)-(q:ℂ))/2+1))*basis (p+1) (q-1) =
    spectral (p+q) (basis p q) := by
  have hne : plus*minus ≠ 0 := by
    intro h
    have he := congrArg (eval (0:ℂ)) h
    simp [plus,minus] at he
  apply mul_left_cancel₀ hne
  apply Polynomial.funext
  intro z
  have h0 := congrArg (eval z) (basis_differential p q)
  have h1 := congrArg (eval z) (congrArg derivative (basis_differential p q))
  have hl := congrArg (eval z) (basis_lower_shift p q)
  have hu := congrArg (eval z) (basis_upper_shift p q)
  simp only [derivative_mul,derivative_sub,derivative_C,derivative_X,derivative_plus,
    derivative_minus,zero_mul,zero_sub,zero_add] at h1
  simp only [spectral,theta,derivative_mul,derivative_X,one_mul,
    plus,minus,Nat.cast_add,eval_mul,eval_add,eval_sub,eval_C,eval_pow,eval_X,
    eval_one,eval_neg] at h0 h1 hl hu ⊢
  linear_combination
    (((p:ℂ)-(q:ℂ))/2-1)*hl - (((p:ℂ)-(q:ℂ))/2+1)*hu -
    ((1+1/2*z)*(1-1/2*z))*z^2*h1 -
    ((((p:ℂ)-(q:ℂ))/2)*z^2+(2-((p:ℂ)+(q:ℂ)))*z+((p:ℂ)+(q:ℂ))*z^3/4)*h0

end SineBetaBKT.Fang.Krawtchouk
