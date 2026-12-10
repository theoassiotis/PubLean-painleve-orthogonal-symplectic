module

public import SineBetaBKT.FangReflectionAlgebra
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The reflected Selberg solution divided by the source power (x^2).
The resulting transform uses nonnegative integer powers in all of the
active coordinates. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter Finset
open scoped BigOperators Topology

namespace SineBetaBKT.Fang

private theorem ofReal_ne_zero {x : ℝ} (hx : 0 < x) : (x:ℂ) ≠ 0 := by
  exact_mod_cast hx.ne'

private theorem factorial_ne_zero (r : ℕ) : (r.factorial:ℂ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero r

private theorem euler_power (x : ℂ) (n : ℕ) :
    x*((n:ℂ)*x^(n-1)) = (n:ℂ)*x^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

private theorem hasDerivAt_ofReal_pow_euler {x : ℝ} (hx : 0 < x) (n : ℕ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^n) ((n:ℂ)*(x:ℂ)^n/(x:ℂ)) x := by
  have h₀ : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa only [Complex.ofReal_one] using! (hasDerivAt_id' x).ofReal_comp
  convert h₀.pow n using 1
  simp only [mul_one]
  apply (div_eq_iff (ofReal_ne_zero hx)).2
  linear_combination -euler_power (x:ℂ) n

private theorem hasDerivAt_powerMul_euler {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x) {u : ℂ}
    (hf : HasDerivAt f (u/(x:ℂ)) x) (n : ℕ) (a : ℂ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^n*a*f t)
      (((n:ℂ)*((x:ℂ)^n*a*f x)+(x:ℂ)^n*a*u)/(x:ℂ)) x := by
  convert ((hasDerivAt_ofReal_pow_euler hx n).mul_const a).fun_mul hf using 1
  field_simp [ofReal_ne_zero hx]

def factorialGauge (x : ℝ) (r : ℕ) : ℂ :=
  (x:ℂ)^r/(r.factorial:ℂ)

def gaugeTrace (x : ℝ) (v : ℕ → ℂ) (r : ℕ) : ℂ := factorialGauge x r*v r

private theorem hasDerivAt_factorialGauge_euler {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    {u : ℂ} (h : HasDerivAt f (u/(x:ℂ)) x) (r : ℕ) :
    HasDerivAt (fun t => factorialGauge t r*f t)
      (factorialGauge x r*(u+(r:ℂ)*f x)/(x:ℂ)) x := by
  simp only [factorialGauge,div_eq_mul_inv]
  convert hasDerivAt_powerMul_euler hx h r (r.factorial:ℂ)⁻¹ using 1
  ring

private theorem factorialGauge_ne_zero {x : ℝ} (hx : 0 < x) (r : ℕ) :
    factorialGauge x r ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (ofReal_ne_zero hx)) (factorial_ne_zero r)

private theorem factorialGauge_step (x : ℝ) (r : ℕ) :
    ((r:ℂ)+1)*factorialGauge x (r+1) = (x:ℂ)*factorialGauge x r := by
  have hr : (r:ℂ)+1 ≠ 0 := by exact_mod_cast (show r+1 ≠ 0 by omega)
  unfold factorialGauge
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [hr,factorial_ne_zero r]

private theorem factorialGauge_lower_one (x : ℝ) (r : ℕ) (v : ℕ → ℂ) :
    (x:ℂ)^2/4*lowerShift 1 (gaugeTrace x v) r =
      factorialGauge x r*((x:ℂ)*((r:ℂ)/4)*v (r-1)) := by
  cases r with
  | zero => simp [lowerShift]
  | succ r =>
    simp only [lowerShift, ite_eq_left (show 1 ≤ r+1 by omega), Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, gaugeTrace]
    have h := factorialGauge_step x r
    linear_combination (-((x:ℂ)*v r/4))*h

private theorem factorialGauge_lower_two (m : ℕ) (x : ℝ) (r : ℕ) (v : ℕ → ℂ) :
    -((x:ℂ)^2/(4*(m:ℂ)))*lowerShift 2 (gaugeTrace x v) r =
      factorialGauge x r*(lower m r:ℂ)*v (r-2) := by
  obtain _ | _ | r := r
  · simp [lowerShift, lower]
  · simp [lowerShift, lower]
  have h₁ := factorialGauge_step x r
  have h₂ := factorialGauge_step x (r+1)
  have he : ((r:ℂ)+2)*((r:ℂ)+1)*factorialGauge x (r+2) =
      (x:ℂ)^2*factorialGauge x r := by
    calc
      _ = ((r:ℂ)+1)*(((r:ℂ)+1+1)*factorialGauge x (r+1+1)) := by ring
      _ = ((r:ℂ)+1)*((x:ℂ)*factorialGauge x (r+1)) := by
        rw [← h₂, Nat.cast_add, Nat.cast_one]
      _ = _ := by rw [show ((r:ℂ)+1)*((x:ℂ)*factorialGauge x (r+1)) =
        (x:ℂ)*(((r:ℂ)+1)*factorialGauge x (r+1)) by ring,h₁]; ring
  simp only [lowerShift, ite_eq_left (show 2 ≤ r+1+1 by omega),
    show r+1+1-2 = r by omega, gaugeTrace, lower]
  push_cast
  change -((x:ℂ)^2/(4*(m:ℂ)))*(factorialGauge x r*v r) =
    factorialGauge x (r+2)*(-((r:ℂ)+1+1)*((r:ℂ)+1+1-1)/(4*(m:ℂ)))*v r
  linear_combination (v r/(4*(m:ℂ)))*he

private theorem factorialGauge_upper (N : ℕ) (x : ℝ) (r : ℕ) (v : ℕ → ℂ) :
    upperShift N (gaugeTrace x v) r =
      factorialGauge x r*((x:ℂ)*((N:ℂ)-(r:ℂ))*v (r+1)) := by
  unfold upperShift gaugeTrace
  linear_combination (((N:ℂ)-(r:ℂ))*v (r+1))*factorialGauge_step x r

private theorem scaledDiagonal_eq {m : ℕ} (hm : 0 < m) (η : ℝ) (r : ℕ) :
    scaledDiagonal m η r = (diagonal m η r:ℂ)+(r:ℂ) := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  simp only [scaledDiagonal,diagonal,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  field_simp
  ring

private theorem scaledTraceRow_gauge {m : ℕ} (hm : 0 < m) (η c x : ℝ)
    (v : ℕ → ℂ) (r : ℕ) :
    scaledTraceRow m η c x (gaugeTrace x v) r =
      factorialGauge x r*(traceRow m η c x v r+(r:ℂ)*v r) := by
  unfold scaledTraceRow
  rw [sub_eq_add_neg, ← neg_mul, factorialGauge_lower_two, factorialGauge_upper,
    show Complex.I*(x:ℂ)^2/4*lowerShift 1 (gaugeTrace x v) r =
      Complex.I*((x:ℂ)^2/4*lowerShift 1 (gaugeTrace x v) r) by ring,
    factorialGauge_lower_one, scaledDiagonal_eq hm]
  simp only [traceRow,gaugeTrace,Complex.ofReal_sub]
  ring

private theorem hasDerivAt_gaugeTrace {K : ℝ → ℕ → ℂ} {m : ℕ} {η c x : ℝ}
    (hm : 0 < m) (hx : 0 < x) (r : ℕ)
    (h : HasDerivAt (fun t => K t r) (traceRow m η c x (K x) r/(x:ℂ)) x) :
    HasDerivAt (fun t => gaugeTrace t (K t) r)
      (scaledTraceRow m η c x (gaugeTrace x (K x)) r/(x:ℂ)) x := by
  rw [scaledTraceRow_gauge hm]
  exact hasDerivAt_factorialGauge_euler hx h r

private theorem scaledTraceRow_mul (m : ℕ) (η c x : ℝ) (a : ℂ) (A : ℕ → ℂ) (r : ℕ) :
    scaledTraceRow m η c x (fun j => a*A j) r = a*scaledTraceRow m η c x A r := by
  simp only [scaledTraceRow,lowerShift,upperShift]
  split_ifs <;> ring

private theorem scaledTraceRow_sub_shift (m : ℕ) (η c x : ℝ) (a : ℝ) (A : ℕ → ℂ) (r : ℕ) :
    scaledTraceRow m η (c-a) x A r = scaledTraceRow m η c x A r + (a:ℂ)*A r := by
  simp only [scaledTraceRow,Complex.ofReal_sub]
  ring

private theorem scaledTraceRow_congr {m : ℕ} (η c x : ℝ) {A B : ℕ → ℂ} {r : ℕ}
    (hr : r ≤ 2*m) (h : ∀ j ≤ 2*m, A j = B j) :
    scaledTraceRow m η c x A r = scaledTraceRow m η c x B r := by
  simp only [scaledTraceRow,upperShift,lowerShift,h r hr,h (r-2) (by omega),h (r-1) (by omega)]
  by_cases hs : r+1 ≤ 2*m
  · rw [h (r+1) hs]
  · have he : r = 2*m := by omega
    simp only [he,sub_self,zero_mul,mul_zero]

def convolutionTrace (m : ℕ) (K : ℝ → ℕ → ℂ) (x : ℝ) (r : ℕ) : ℂ :=
  traceConvolution (reflectionCoefficient m ((m:ℝ)+1)) (gaugeTrace x (K x)) r

/-- The reflected solution divided by (x^2). It is regular at zero
because each active power in the triangular transform is nonnegative. -/
def reflectTrace (m : ℕ) (K : ℝ → ℕ → ℂ) (x : ℝ) (r : ℕ) : ℂ :=
  (x:ℂ)^(2*m-r)*(r.factorial:ℂ)*convolutionTrace m K x r

private theorem gaugeTrace_reflectTrace (m : ℕ) (K : ℝ → ℕ → ℂ)
    (x : ℝ) {r : ℕ} (hr : r ≤ 2*m) :
    gaugeTrace x (reflectTrace m K x) r = (x:ℂ)^(2*m)*convolutionTrace m K x r := by
  simp only [gaugeTrace,reflectTrace,factorialGauge]
  have hp : (x:ℂ)^r*(x:ℂ)^(2*m-r)=(x:ℂ)^(2*m) := by
    rw [← pow_add, show r+(2*m-r)=2*m by omega]
  rw [← hp]
  field_simp [factorial_ne_zero r]

private theorem convolutionTrace_hasDerivAt {m : ℕ} (hm : 0 < m)
    {K : ℝ → ℕ → ℂ} (hK : HasTraceODE m ((m:ℝ)+1) 0 K)
    {x : ℝ} (hx : 0 < x) {r : ℕ} (hr : r ≤ 2*m) :
    HasDerivAt (fun t => convolutionTrace m K t r)
      (scaledTraceRow m (-((m:ℝ)+1)) (2*((m:ℝ)+1)) x (convolutionTrace m K x) r/(x:ℂ)) x := by
  let p := reflectionCoefficient m ((m:ℝ)+1)
  let A := gaugeTrace x (K x)
  let R := scaledTraceRow m ((m:ℝ)+1) 0 x A
  have h (j : ℕ) (hj : j ∈ range (r+1)) :
      HasDerivAt (fun t => p (r-j)*gaugeTrace t (K t) j) (p (r-j)*(R j/(x:ℂ))) x :=
    (hasDerivAt_gaugeTrace hm hx j (hK x hx j (by have := mem_range.mp hj; omega))).const_mul _
  have hs := HasDerivAt.fun_sum h
  change HasDerivAt _ (scaledTraceRow m (-((m:ℝ)+1)) (2*((m:ℝ)+1)) x
    (traceConvolution p A) r/(x:ℂ)) x
  rw [← traceConvolution_scaledTraceRow hm]
  convert hs using 1
  · rfl
  · simp only [traceConvolution, div_eq_mul_inv, Finset.sum_mul, R,p,A]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Specializing the reflection to (\eta=m+1) gives the phase system
after the two common powers of the independent variable have been removed. -/
theorem reflectTrace_hasTraceODE {m : ℕ} (hm : 0 < m) {K : ℝ → ℕ → ℂ}
    (hK : HasTraceODE m ((m:ℝ)+1) 0 K) :
    HasTraceODE m (-((m:ℝ)+1)) 2 (reflectTrace m K) := by
  intro x hx r hr
  let B := convolutionTrace m K
  let F := reflectTrace m K
  let η : ℝ := (m:ℝ)+1
  let d := scaledTraceRow m (-η) (2*η) x (B x) r
  let v := traceRow m (-η) 2 x (F x) r
  let g := factorialGauge x r
  let h := ((2*m-r:ℕ):ℂ)*F x r+(x:ℂ)^(2*m-r)*(r.factorial:ℂ)*d
  have hB := convolutionTrace_hasDerivAt hm hK hx hr
  have hF : HasDerivAt (fun t => F t r) (h/(x:ℂ)) x :=
    hasDerivAt_powerMul_euler hx hB (2*m-r) (r.factorial:ℂ)
  have hG : HasDerivAt (fun t => gaugeTrace t (F t) r)
      (g*(h+(r:ℂ)*F x r)/(x:ℂ)) x := hasDerivAt_factorialGauge_euler hx hF r
  have hG' : HasDerivAt (fun t => gaugeTrace t (F t) r)
      ((((2*m:ℕ):ℂ)*((x:ℂ)^(2*m)*B x r)+(x:ℂ)^(2*m)*d)/(x:ℂ)) x := by
    have he := hasDerivAt_powerMul_euler hx hB (2*m) 1
    convert he using 1
    · ext t
      rw [show gaugeTrace t (F t) r = (t:ℂ)^(2*m)*B t r from gaugeTrace_reflectTrace m K t hr]
      rw [mul_one]
    · ring
  have he : (x:ℂ)^(2*m)*B x r = g*F x r := (gaugeTrace_reflectTrace m K x hr).symm
  have hrow : (x:ℂ)^(2*m)*d =
      g*(v+(r:ℂ)*F x r)-((2*m:ℕ):ℂ)*(g*F x r) := by
    change (x:ℂ)^(2*m)*scaledTraceRow m (-η) (2*η) x (B x) r = _
    rw [← scaledTraceRow_mul]
    rw [scaledTraceRow_congr (-η) (2*η) x hr (fun j hj => (gaugeTrace_reflectTrace m K x hj).symm)]
    have hη : 2*η = 2+(2*m:ℕ) := by dsimp [η]; push_cast; ring
    have hs := scaledTraceRow_sub_shift m (-η) (2+(2*m:ℕ)) x (2*m:ℕ)
      (gaugeTrace x (F x)) r
    rw [add_sub_cancel_right, ← hη, scaledTraceRow_gauge hm, Complex.ofReal_natCast] at hs
    change g*(v+(r:ℂ)*F x r) = scaledTraceRow m (-η) (2*η) x (gaugeTrace x (F x)) r +
      ((2*m:ℕ):ℂ)*(g*F x r) at hs
    exact eq_sub_iff_add_eq.mpr hs.symm
  have hh := hG.unique hG'
  rw [he,hrow] at hh
  have hh' := (div_left_inj' (ofReal_ne_zero hx)).1 hh
  have hg : g ≠ 0 := factorialGauge_ne_zero hx r
  have hv : h = v := mul_left_cancel₀ hg (by linear_combination hh')
  rw [hv] at hF
  exact hF

end SineBetaBKT.Fang
