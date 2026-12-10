module

public import ExchangeableArrays.HankelFormalTraceRecurrence
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! Proposition 4.15 for two times. The formal inverse powers have the
negative-binomial coefficients used to extract (60) from (58). -/

@[expose] public section

open Finset MvPowerSeries
open scoped BigOperators

namespace ExchangeableArrays

noncomputable section

private def timeInversePower (t : ℂ) (i : ℕ) : PowerSeries ℂ :=
  PowerSeries.C (t⁻¹^i)*PowerSeries.rescale (-t⁻¹) (PowerSeries.invOneSubPow ℂ i).val

private theorem timeInversePower_mul (t : ℂ) (ht : t ≠ 0) (i : ℕ) :
    (PowerSeries.C t+PowerSeries.X)^i*timeInversePower t i = 1 := by
  let S := PowerSeries.rescale (-t⁻¹)
  have hRewrite : PowerSeries.C t+PowerSeries.X =
      PowerSeries.C t*S (1-PowerSeries.X) := by
    dsimp only [S]
    rw [map_sub, map_one, PowerSeries.rescale_X, mul_sub, mul_one, ← mul_assoc,
      ← map_mul, mul_neg, mul_inv_cancel₀ ht, map_neg, map_one, neg_one_mul, sub_neg_eq_add]
  have hConst : (PowerSeries.C t)^i * PowerSeries.C (t⁻¹^i) = 1 := by
    rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ ht, one_pow, map_one]
  have hSeries : (S (1-PowerSeries.X))^i * S (PowerSeries.invOneSubPow ℂ i).val = 1 := by
    rw [← map_pow, ← map_mul, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    simp
  rw [hRewrite, timeInversePower, mul_pow]
  change (PowerSeries.C t)^i*(S (1-PowerSeries.X))^i*
    (PowerSeries.C (t⁻¹^i)*S (PowerSeries.invOneSubPow ℂ i).val) = 1
  rw [mul_mul_mul_comm, hConst, hSeries, mul_one]

private theorem coeff_timeInversePower (t : ℂ) (i n : ℕ) :
    PowerSeries.coeff n (timeInversePower t (i+1)) =
      ((i+n).choose i : ℂ)*(-1 : ℂ)^n/t^(i+1+n) := by
  rw [timeInversePower, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
    show -t⁻¹ = (-1 : ℂ)*t⁻¹ by ring, mul_pow, div_eq_mul_inv, pow_add t, mul_inv_rev]
  simp only [← inv_pow]
  ring


/-- The ordinary coefficient of the formal series in the single higher time. -/
def formalOneCoeff (n : ℕ) (f : MvPowerSeries (Fin 1) ℂ) : ℂ :=
  coeff (Finsupp.single 0 n) f

private def formalOneSeries : MvPowerSeries (Fin 1) ℂ →+* PowerSeries ℂ where
  toFun f := PowerSeries.mk (fun n => formalOneCoeff n f)
  map_zero' := by
    ext n
    simp [formalOneCoeff]
  map_one' := by
    ext n
    simp [formalOneCoeff, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
  map_add' f g := by
    ext n
    simp [formalOneCoeff]
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, formalOneCoeff]
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, PowerSeries.coeff_mul]
    simp

@[simp] private theorem formalOneSeries_coeff (n : ℕ) (f : MvPowerSeries (Fin 1) ℂ) :
    PowerSeries.coeff n (formalOneSeries f) = formalOneCoeff n f := by
  change PowerSeries.coeff n (PowerSeries.mk (fun j => formalOneCoeff j f)) = _
  rw [PowerSeries.coeff_mk]

@[simp] private theorem formalOneSeries_C (c : ℂ) : formalOneSeries (C c) = PowerSeries.C c := by
  ext n
  simp [formalOneCoeff, MvPowerSeries.coeff_C, PowerSeries.coeff_C]

@[simp] private theorem formalOneSeries_X : formalOneSeries (X 0) = PowerSeries.X := by
  ext n
  simp [formalOneCoeff, MvPowerSeries.coeff_X, PowerSeries.coeff_X]

private theorem formalOneCoeff_pderiv (n : ℕ) (f : MvPowerSeries (Fin 1) ℂ) :
    formalOneCoeff n (pderiv (0 : Fin 1) f) = (n+1 : ℂ)*formalOneCoeff (n+1) f := by
  simp only [formalOneCoeff, coeff_pderiv, ← Finsupp.single_add, Finsupp.single_eq_same]
  rw [mul_comm]


private theorem oneVariable_unroll_normalized (t : ℂ) (ht : t ≠ 0) (m : ℕ)
    (D : ℕ → PowerSeries ℂ) (T R : PowerSeries ℂ)
    (h : let a := PowerSeries.C (2*t)+2*PowerSeries.X
      let b := 2*PowerSeries.X
      a^m*T = (∑ i ∈ range m, a^(m-1-i)*(b^i*D i))+b^m*R) :
    T = (∑ i ∈ range m, PowerSeries.C (1/2 : ℂ)*
      (PowerSeries.X^i*timeInversePower t (i+1)*D i)) +
      PowerSeries.X^m*timeInversePower t m*R := by
  let B := PowerSeries.C (2 : ℂ)
  let d := PowerSeries.C (1/2 : ℂ)
  let U := PowerSeries.C t+PowerSeries.X
  let a := B*U
  let b : PowerSeries ℂ := B*PowerSeries.X
  have ha : PowerSeries.C (2*t)+2*PowerSeries.X = a := by
    dsimp [a, B, U]
    rw [mul_add, ← map_mul, map_ofNat]
  have hb : 2*PowerSeries.X = b := by
    change 2*PowerSeries.X = PowerSeries.C (2 : ℂ)*PowerSeries.X
    rw [map_ofNat]
  dsimp only at h
  rw [ha, hb] at h
  have haUnit : IsUnit a := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [a, B, U, ht]
  have hB : B*d = 1 := by
    dsimp [B, d]
    rw [← map_mul]
    norm_num
  have hstep (i : ℕ) :
      a^(i+1)*(d*(PowerSeries.X^i*timeInversePower t (i+1))) = b^i := by
    simp only [a, b, mul_pow, pow_succ' B]
    calc
      _ = (B*d)*(U^(i+1)*timeInversePower t (i+1))*(B^i*PowerSeries.X^i) := by ring
      _ = _ := by rw [hB, timeInversePower_mul t ht, mul_one, one_mul]
  apply (haUnit.pow m).mul_left_cancel
  rw [h, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hEi : m = (m-1-i)+(i+1) := by have := Finset.mem_range.mp hi; omega
    have hPow : a^m = a^(m-1-i)*a^(i+1) := by rw [← pow_add, ← hEi]
    rw [hPow]
    change a^(m-1-i)*(b^i*D i) =
      (a^(m-1-i)*a^(i+1))*(d*(PowerSeries.X^i*timeInversePower t (i+1)*D i))
    rw [← hstep i]
    ring
  · simp only [a, b, mul_pow]
    calc
      _ = B^m*PowerSeries.X^m*R*(U^m*timeInversePower t m) := by
        rw [timeInversePower_mul t ht, mul_one]
      _ = _ := by ring

private theorem oneVariable_unroll_coeff (t : ℂ) (ht : t ≠ 0) (n : ℕ)
    (D : ℕ → PowerSeries ℂ) (T R : PowerSeries ℂ)
    (h : let a := PowerSeries.C (2*t)+2*PowerSeries.X
      let b := 2*PowerSeries.X
      a^(n+1)*T = (∑ i ∈ range (n+1), a^(n-i)*(b^i*D i))+b^(n+1)*R) :
    PowerSeries.coeff n T =
      (1/2 : ℂ)*∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i),
        ((n-j).choose i : ℂ)*(-1 : ℂ)^(n-i-j)*PowerSeries.coeff j (D i)/t^(n+1-j) := by
  have H := oneVariable_unroll_normalized t ht (n+1) D T R
    (by simpa only [Nat.add_sub_cancel] using h)
  have hR : PowerSeries.coeff n (PowerSeries.X^(n+1)*timeInversePower t (n+1)*R) = 0 := by
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [H, map_add, map_sum, hR, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by simpa using hi
  rw [PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_left hin]
  congr 1
  rw [mul_comm (timeInversePower t (i+1)), PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun j k =>
      PowerSeries.coeff j (D i)*PowerSeries.coeff k (timeInversePower t (i+1))),
    show (n-i).succ = n+1-i by omega]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n-i := by simp only [Finset.mem_range] at hj; omega
  rw [coeff_timeInversePower,
    show i+(n-i-j) = n-j by omega, show i+1+(n-i-j) = n+1-j by omega]
  ring


/-- Proposition 4.15, equation (60), for the actual formal one-higher-time
Hankel determinant. The index `n+1` is the positive higher differentiation
order, and `j! · formalOneCoeff j (D i)` is its forcing jet. -/
theorem integerLaguerreFormalHankel_eq_secondTimeExpansion (N d n : ℕ)
    (hN : 0 < N) (t : ℂ) (ht : t ≠ 0) :
    let ψ := fun i => integerLaguerreJet 1 N d i t
    let D := hankelTraceForcing ψ N emptyHankelPartition (C ((d : ℂ)+1-(N : ℂ))) (C t)
    ((n+1).factorial : ℂ)*formalOneCoeff (n+1) (shiftedHankelDet ψ N emptyHankelPartition) =
      (1/(2*(N : ℂ)))*∑ i ∈ range (n+1), (n.factorial : ℂ)*
        ∑ j ∈ range (n+1-i), ((n-j).choose i : ℂ)*(-1 : ℂ)^(n-i-j)/(j.factorial : ℂ) *
          ((j.factorial : ℂ)*formalOneCoeff j (D i))/t^(n+1-j) := by
  let ψ := fun i => integerLaguerreJet 1 N d i t
  let H := shiftedHankelDet ψ N emptyHankelPartition
  let T := shiftedHankelTrace ψ N emptyHankelPartition
  let D := hankelTraceForcing ψ N emptyHankelPartition (C ((d : ℂ)+1-(N : ℂ))) (C t)
  have h := integerLaguerreFormalHigherDerivative_unroll_two N d (n+1) hN t
  dsimp only at h
  have hDen : formalOneSeries (formalHankelTimeDenominator 0 t) =
      PowerSeries.C (2*t)+2*PowerSeries.X := by
    unfold formalHankelTimeDenominator
    rw [map_add formalOneSeries, map_mul formalOneSeries, formalOneSeries_C,
      formalOneSeries_X, map_ofNat]
  have hS := congrArg formalOneSeries h
  simp only [map_add formalOneSeries, map_mul formalOneSeries, map_pow formalOneSeries,
    map_sum formalOneSeries, hDen, map_ofNat, formalOneSeries_X, Nat.add_sub_cancel] at hS
  have hCoeff := oneVariable_unroll_coeff t ht n (fun i => formalOneSeries (D i))
    (formalOneSeries (C (N : ℂ)*pderiv (0 : Fin 1) H)) (formalOneSeries (T (n+1+2)))
    (by simpa only [map_mul formalOneSeries] using hS)
  have hLead : PowerSeries.coeff n (formalOneSeries (C (N : ℂ)*pderiv (0 : Fin 1) H)) =
      (N : ℂ)*((n : ℂ)+1)*formalOneCoeff (n+1) H := by
    rw [formalOneSeries_coeff, formalOneCoeff, coeff_C_mul]
    change (N : ℂ)*formalOneCoeff n (pderiv (0 : Fin 1) H) = _
    rw [formalOneCoeff_pderiv, mul_assoc]
  rw [hLead] at hCoeff
  simp only [formalOneSeries_coeff] at hCoeff
  have hTerm (i j : ℕ) :
      ((n-j).choose i : ℂ)*(-1 : ℂ)^(n-i-j)/(j.factorial : ℂ) *
          ((j.factorial : ℂ)*formalOneCoeff j (D i))/t^(n+1-j) =
        ((n-j).choose i : ℂ)*(-1 : ℂ)^(n-i-j)*formalOneCoeff j (D i)/t^(n+1-j) := by
    have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    calc
      _ = ((n-j).choose i : ℂ)*(-1 : ℂ)^(n-i-j)*
          ((j.factorial : ℂ)⁻¹*(j.factorial : ℂ))*formalOneCoeff j (D i)/t^(n+1-j) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hj, mul_one]
  change ((n+1).factorial : ℂ)*formalOneCoeff (n+1) H =
    (1/(2*(N : ℂ)))*∑ i ∈ range (n+1), (n.factorial : ℂ)*
      ∑ j ∈ range (n+1-i), ((n-j).choose i : ℂ)*(-1 : ℂ)^(n-i-j)/(j.factorial : ℂ) *
        ((j.factorial : ℂ)*formalOneCoeff j (D i))/t^(n+1-j)
  simp_rw [hTerm, ← Finset.mul_sum]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hn]
  linear_combination 2*(n.factorial : ℂ)*hCoeff

end

end ExchangeableArrays
