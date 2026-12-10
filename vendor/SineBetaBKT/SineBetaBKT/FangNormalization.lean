module

public import SineBetaBKT.FangReflection
public import SineBetaBKT.SelbergEvenProfile
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Entrance and first coordinate of the reflected Selberg solution,
with the exact constants of Fang (61), (62), and (67). -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter Finset
open scoped BigOperators Topology

namespace SineBetaBKT.Fang

/-- The last-coordinate entrance constant of the reflected trace. -/
def selbergEntranceConstant (m : ℕ) : ℂ :=
  ((2*m).factorial:ℂ)*reflectionCoefficient m ((m:ℝ)+1) (2*m)

/-- The first coordinate after removing the common source factor (x^2). -/
theorem reflectTrace_first (m : ℕ) (K : ℝ → ℕ → ℂ) (x : ℝ) :
    reflectTrace m K x 0 = (x:ℂ)^(2*m)*K x 0 := by
  simp only [reflectTrace,convolutionTrace,traceConvolution_zero,reflectionCoefficient_zero,
    Nat.sub_zero,Nat.factorial_zero,Nat.cast_one,one_mul,mul_one,gaugeTrace,factorialGauge,
    pow_zero,div_one]

/-- Every active transformed coordinate has the regular right entrance.
Only the last row and the input row zero contribute to it. -/
theorem reflectTrace_hasTraceEntrance {m : ℕ} {K : ℝ → ℕ → ℂ} {v : ℕ → ℂ}
    (hK : HasTraceEntrance m K v) (h₀ : v 0 = 1) :
    HasTraceEntrance m (reflectTrace m K) (lastVector m (selbergEntranceConstant m)) := by
  intro r hr
  let p := reflectionCoefficient m ((m:ℝ)+1)
  have hx : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hterm (j : ℕ) (hj : j ∈ range (r+1)) :
      Tendsto (fun x => p (r-j)*gaugeTrace x (K x) j) (𝓝[>] (0:ℝ))
        (𝓝 (p (r-j)*gaugeTrace 0 v j)) := by
    have hj' : j ≤ 2*m := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hr
    simpa only [factorialGauge, gaugeTrace,Complex.ofReal_zero] using
      tendsto_const_nhds.mul (((hx.pow j).div_const (j.factorial:ℂ)).mul (hK j hj'))
  have hs := tendsto_finsetSum (range (r+1)) hterm
  have hS : (∑ j ∈ range (r+1), p (r-j)*gaugeTrace 0 v j) = p r := by
    rw [Finset.sum_eq_single 0]
    · simp [gaugeTrace,factorialGauge,h₀]
    · intro j _ hj
      simp [gaugeTrace,factorialGauge,zero_pow hj]
    · simp
  rw [hS] at hs
  have hT : Tendsto (fun x => reflectTrace m K x r) (𝓝[>] (0:ℝ))
      (𝓝 ((0:ℂ)^(2*m-r)*(r.factorial:ℂ)*p r)) := by
    exact ((hx.pow (2*m-r)).mul_const (r.factorial:ℂ)).mul hs
  by_cases he : r = 2*m
  · subst r
    simpa [lastVector,selbergEntranceConstant,p] using hT
  · have hn : 2*m-r ≠ 0 := by omega
    simpa [lastVector,he,zero_pow hn] using hT

private theorem factorial_mul_reflectionCoefficient {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (k.factorial:ℂ)*reflectionCoefficient m ((m:ℝ)+1) k =
      ((-Complex.I)/(m:ℂ))^k*(((m+1).ascFactorial k:ℕ):ℂ) := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  induction k with
  | zero => simp [reflectionCoefficient]
  | succ k ih =>
    have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
    rw [reflectionCoefficient, Nat.factorial_succ, Nat.ascFactorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    push_cast
    calc
      _ = ((-Complex.I)/(m:ℂ))*((m:ℂ)+1+(k:ℂ))*
          ((k.factorial:ℂ)*reflectionCoefficient m ((m:ℝ)+1) k) := by
        field_simp [hk]
      _ = _ := by rw [ih]; ring

/-- The exact gamma-free entrance normalization of the reflection. -/
theorem selbergEntranceConstant_formula {m : ℕ} (hm : 0 < m) :
    selbergEntranceConstant m =
      (-1:ℂ)^m*((3*m).factorial:ℂ)/((m:ℂ)^(2*m)*(m.factorial:ℂ)) := by
  rw [selbergEntranceConstant,factorial_mul_reflectionCoefficient hm]
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hfac : (m.factorial:ℂ)*(((m+1).ascFactorial (2*m):ℕ):ℂ) = ((3*m).factorial:ℂ) := by
    exact_mod_cast (show m.factorial * (m+1).ascFactorial (2*m) = (3*m).factorial by
      rw [Nat.factorial_mul_ascFactorial,show m+2*m=3*m by omega])
  have hs : (-Complex.I)^(2*m) = (-1:ℂ)^m := by
    rw [pow_mul,neg_sq,Complex.I_sq]
  rw [div_pow,hs]
  have hfac0 : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hASC : (((m+1).ascFactorial (2*m):ℕ):ℂ) = ((3*m).factorial:ℂ)/(m.factorial:ℂ) :=
    (eq_div_iff hfac0).2 (by simpa only [mul_comm] using hfac)
  rw [hASC]
  field_simp [hm',hfac0]

/-- The ratio of the two entrance constants is the prefactor already
used in the normalized Selberg profile. -/
theorem profileCoefficient_mul_selbergEntranceConstant {m : ℕ} (hm : 0 < m) :
    (Selberg.profileCoefficient m:ℂ)*selbergEntranceConstant m =
      (-1:ℂ)^m/((2*m).choose m:ℂ) := by
  rw [selbergEntranceConstant_formula hm]
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hf (k : ℕ) : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hch : ((2*m).choose m:ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : m ≤ 2*m))
  have hfac : ((2*m).choose m:ℂ)*(m.factorial:ℂ)^2 = ((2*m).factorial:ℂ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2*m)
    rw [show 2*m-m=m by omega, Nat.mul_assoc, ← pow_two] at h
    exact_mod_cast h
  simp only [Selberg.profileCoefficient,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast]
  calc
    _ = (-1:ℂ)^m*((m.factorial:ℂ)^2/((2*m).factorial:ℂ)) := by
      field_simp [hm',hf m,hf (2*m),hf (3*m)]
    _ = _ := by rw [← hfac]; field_simp [hch,hf m]

end SineBetaBKT.Fang
