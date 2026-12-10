module

public import SineBetaBKT.FangSystem
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The coefficient identity in Fang's parameter reflection. Factorial
coordinates turn the triangular transform into ordinary convolution.
The two lower shifts commute with convolution and the remaining
coefficient identity is polynomial. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Finset
open scoped BigOperators

namespace SineBetaBKT.Fang

/-- The coefficients of the reflection in factorial coordinates. -/
def reflectionCoefficient (m : ℕ) (η : ℝ) : ℕ → ℂ
  | 0 => 1
  | k+1 => (-Complex.I) * ((η:ℂ)+(k:ℂ)) / ((m:ℂ)*((k:ℂ)+1)) *
      reflectionCoefficient m η k

theorem reflectionCoefficient_zero (m : ℕ) (η : ℝ) :
    reflectionCoefficient m η 0 = 1 := rfl

private theorem reflectionCoefficient_step {m : ℕ} (hm : 0 < m) (η : ℝ) (k : ℕ) :
    Complex.I * ((k:ℂ)+1)*reflectionCoefficient m η (k+1) =
      (((η:ℂ)+(k:ℂ))/(m:ℂ))*reflectionCoefficient m η k := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  rw [reflectionCoefficient]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- One coefficient of the product of two series. -/
def traceConvolution (p A : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ j ∈ range (r+1), p (r-j) * A j

/-- The zero-padded lower shift in the factorial coordinates. -/
def lowerShift (s : ℕ) (A : ℕ → ℂ) (r : ℕ) : ℂ := if s ≤ r then A (r-s) else 0

/-- The upper diagonal in factorial coordinates. The last active
coordinate has coefficient zero. -/
def upperShift (N : ℕ) (A : ℕ → ℂ) (r : ℕ) : ℂ :=
  ((N:ℂ)-(r:ℂ))*((r:ℂ)+1)*A (r+1)

/-- The diagonal after multiplying the (r)th coordinate by (x^r/r!). -/
def scaledDiagonal (m : ℕ) (η : ℝ) (r : ℕ) : ℂ :=
  ((r:ℂ)^2-((η:ℂ)+2*(m:ℂ))*(r:ℂ))/(m:ℂ)

/-- Row of the scaled equation. Multiplication by the convolution
commutes with the two zero-padded lower shifts. -/
def scaledTraceRow (m : ℕ) (η c x : ℝ) (A : ℕ → ℂ) (r : ℕ) : ℂ :=
  (scaledDiagonal m η r-(c:ℂ))*A r -
    (x:ℂ)^2/(4*(m:ℂ))*lowerShift 2 A r +
    Complex.I*(x:ℂ)^2/4*lowerShift 1 A r + Complex.I*upperShift (2*m) A r

theorem traceConvolution_zero (p A : ℕ → ℂ) : traceConvolution p A 0 = p 0*A 0 := by
  simp [traceConvolution]

private theorem traceConvolution_succ (p A : ℕ → ℂ) (r : ℕ) :
    traceConvolution p A (r+1) =
      (∑ j ∈ range (r+1), p (r+1-j)*A j)+p 0*A (r+1) := by
  simp only [traceConvolution,sum_range_succ,Nat.sub_self]

private theorem traceConvolution_lowerShift (p A : ℕ → ℂ) (r s : ℕ) :
    traceConvolution p (lowerShift s A) r =
      lowerShift s (traceConvolution p A) r := by
  by_cases hs : s ≤ r
  · rw [lowerShift, ite_eq_left hs]
    unfold traceConvolution
    rw [show r+1 = s+(r-s+1) by omega, Finset.sum_range_add]
    have hzero : (∑ j ∈ range s, p (r-j)*lowerShift s A j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [lowerShift, Nat.not_le.mpr (mem_range.mp hj)]
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simp only [lowerShift, ite_eq_left (show s ≤ s+j by omega)]
    rw [show r-(s+j) = r-s-j by omega, show s+j-s = j by omega]
  · rw [lowerShift, ite_eq_right hs]
    unfold traceConvolution
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    simp [lowerShift, show ¬s ≤ j by omega]

private theorem traceConvolution_upperShift (p A : ℕ → ℂ) (N r : ℕ) :
    traceConvolution p (upperShift N A) r =
      (∑ j ∈ range (r+1), p (r+1-j)*(((N:ℂ)+1-(j:ℂ))*(j:ℂ)*A j)) +
      p 0*(((N:ℂ)-(r:ℂ))*((r:ℂ)+1)*A (r+1)) := by
  let f (j : ℕ) := p (r+1-j)*(((N:ℂ)+1-(j:ℂ))*(j:ℂ)*A j)
  have hf (j : ℕ) : p (r-j)*upperShift N A j = f (j+1) := by
    simp only [f, upperShift, Nat.cast_add, Nat.cast_one]
    rw [show r+1-(j+1) = r-j by omega]
    ring
  change (∑ j ∈ range (r+1), p (r-j)*upperShift N A j) = _
  simp_rw [hf]
  have h0 : f 0 = 0 := by simp [f]
  rw [← add_zero (∑ j ∈ range (r+1), f (j+1)), ← h0, ← Finset.sum_range_succ',
    Finset.sum_range_succ]
  congr 1
  simp only [f, Nat.sub_self, Nat.cast_add, Nat.cast_one]
  ring

private theorem diagonal_upper_coefficient {m : ℕ} (hm : 0 < m) (η : ℝ) {j r : ℕ}
    (hj : j ≤ r) :
    (scaledDiagonal m η j-(scaledDiagonal m (-η) r-2*(η:ℂ))) *
        reflectionCoefficient m η (r-j) +
      Complex.I*(((2*m:ℕ):ℂ)+1-(j:ℂ))*(j:ℂ)*reflectionCoefficient m η (r+1-j) -
      Complex.I*(((2*m:ℕ):ℂ)-(r:ℂ))*((r:ℂ)+1)*reflectionCoefficient m η (r+1-j) = 0 := by
  let p := reflectionCoefficient m η
  let k := r-j
  have hk : (k:ℂ) = (r:ℂ)-(j:ℂ) := Nat.cast_sub hj
  have h := reflectionCoefficient_step hm η k
  rw [show r+1-j = k+1 by dsimp [k]; omega]
  have hfactor :
      Complex.I*(((2*m:ℕ):ℂ)+1-(j:ℂ))*(j:ℂ)*p (k+1) -
        Complex.I*(((2*m:ℕ):ℂ)-(r:ℂ))*((r:ℂ)+1)*p (k+1) =
      ((r:ℂ)+(j:ℂ)-((2*m:ℕ):ℂ)) *
        (Complex.I*((k:ℂ)+1)*p (k+1)) := by
    rw [hk]
    ring
  change (scaledDiagonal m η j-(scaledDiagonal m (-η) r-2*(η:ℂ)))*p k + _ - _ = 0
  rw [add_sub_assoc, hfactor, h, hk]
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  simp only [scaledDiagonal, Complex.ofReal_neg, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

private theorem traceConvolution_diagonal_upper {m : ℕ} (hm : 0 < m) (η : ℝ)
    (A : ℕ → ℂ) (r : ℕ) :
    traceConvolution (reflectionCoefficient m η)
      (fun j => scaledDiagonal m η j*A j + Complex.I*upperShift (2*m) A j) r =
      (scaledDiagonal m (-η) r-2*(η:ℂ))*traceConvolution (reflectionCoefficient m η) A r +
        Complex.I*upperShift (2*m) (traceConvolution (reflectionCoefficient m η) A) r := by
  let p := reflectionCoefficient m η
  let d := scaledDiagonal m (-η) r-2*(η:ℂ)
  let N := (2*m:ℕ)
  have hsum :
      (∑ j ∈ range (r+1), p (r-j)*(scaledDiagonal m η j*A j)) +
        Complex.I*(∑ j ∈ range (r+1), p (r+1-j)*(((N:ℂ)+1-(j:ℂ))*(j:ℂ)*A j)) =
      d*(∑ j ∈ range (r+1), p (r-j)*A j) +
        Complex.I*(((N:ℂ)-(r:ℂ))*((r:ℂ)+1)) *
          (∑ j ∈ range (r+1), p (r+1-j)*A j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have h := diagonal_upper_coefficient hm η (Nat.le_of_lt_succ (mem_range.mp hj))
    change (scaledDiagonal m η j-d)*p (r-j) +
      Complex.I*(((N:ℂ)+1-(j:ℂ)))*(j:ℂ)*p (r+1-j) -
      Complex.I*((N:ℂ)-(r:ℂ))*((r:ℂ)+1)*p (r+1-j) = 0 at h
    linear_combination A j*h
  have hsplit :
      traceConvolution p (fun j => scaledDiagonal m η j*A j + Complex.I*upperShift N A j) r =
        (∑ j ∈ range (r+1), p (r-j)*(scaledDiagonal m η j*A j)) +
          Complex.I*traceConvolution p (upperShift N A) r := by
    simp only [traceConvolution,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  change traceConvolution p (fun j => scaledDiagonal m η j*A j + Complex.I*upperShift N A j) r =
    d*traceConvolution p A r+Complex.I*upperShift N (traceConvolution p A) r
  rw [hsplit, traceConvolution_upperShift, upperShift, traceConvolution_succ, mul_add]
  rw [← add_assoc, hsum]
  unfold traceConvolution
  ring

private theorem traceConvolution_add (p A B : ℕ → ℂ) (r : ℕ) :
    traceConvolution p (fun j => A j+B j) r = traceConvolution p A r+traceConvolution p B r := by
  simp only [traceConvolution,mul_add,Finset.sum_add_distrib]

private theorem traceConvolution_mul (p A : ℕ → ℂ) (c : ℂ) (r : ℕ) :
    traceConvolution p (fun j => c*A j) r = c*traceConvolution p A r := by
  simp only [traceConvolution,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The exact scaled parameter reflection, valid in every active row
and at its two lower boundaries. -/
theorem traceConvolution_scaledTraceRow {m : ℕ} (hm : 0 < m) (η x : ℝ)
    (A : ℕ → ℂ) (r : ℕ) :
    traceConvolution (reflectionCoefficient m η) (scaledTraceRow m η 0 x A) r =
      scaledTraceRow m (-η) (2*η) x (traceConvolution (reflectionCoefficient m η) A) r := by
  let p := reflectionCoefficient m η
  let d := fun j => scaledDiagonal m η j*A j + Complex.I*upperShift (2*m) A j
  let c₂ := -((x:ℂ)^2/(4*(m:ℂ)))
  let c₁ := Complex.I*(x:ℂ)^2/4
  have h : scaledTraceRow m η 0 x A =
      (fun j => (d j+c₂*lowerShift 2 A j)+c₁*lowerShift 1 A j) := by
    funext j
    simp only [scaledTraceRow,Complex.ofReal_zero,sub_zero,d,c₂,c₁]
    ring
  rw [h,traceConvolution_add,traceConvolution_add,traceConvolution_mul,traceConvolution_mul,
    traceConvolution_lowerShift,traceConvolution_lowerShift]
  change traceConvolution p d r + c₂*lowerShift 2 (traceConvolution p A) r +
      c₁*lowerShift 1 (traceConvolution p A) r = _
  rw [show traceConvolution p d r = _ from traceConvolution_diagonal_upper hm η A r]
  simp only [scaledTraceRow,Complex.ofReal_mul,Complex.ofReal_ofNat,p,c₂,c₁]
  ring

end SineBetaBKT.Fang
