module

public import ExchangeableArrays.HankelPolynomialFunctional
public import ExchangeableArrays.HankelPolynomialShifts

/-! The shifted Hankel recurrences in operator form. Multiplication by a
power sum translates one column at a time, and the weighted trace splits
into the exponent derivation and the weight of the translation. Summing
the one-coordinate recurrence exposes the rank cancellations before taking
higher-time coefficients. -/

@[expose] public section
noncomputable section

open Finset MvPolynomial
open scoped BigOperators

namespace ExchangeableArrays

private theorem sum_hankelPolynomialFunctional_X_pow {N : ℕ} (ψ : ℕ → ℂ)
    (r : ℕ) (P : MvPolynomial (Fin N) ℂ) :
    (∑ i : Fin N, hankelPolynomialFunctional ψ (X i^r * P)) =
      hankelPolynomialFunctional ψ (mvPowerSum N r * P) := by
  rw [mvPowerSum, sum_mul, map_sum]

/-- Sum the scalar contiguous recurrence over all marked columns. -/
theorem hankelPolynomialFunctional_sum_contiguous {N d : ℕ} (hN : 0 < N) (t : ℂ)
    (a : ℕ) (P : MvPolynomial (Fin N) ℂ) :
    let L := hankelPolynomialFunctional (fun m => integerLaguerreEntry N d m t)
    2*t*L (mvPowerSum N (a+2)*P) =
      (N : ℂ)*(d : ℂ)*L (mvPowerSum N a*P) +
      (-(2 : ℂ)*(N : ℂ)*(d : ℂ)+2*t)*L (mvPowerSum N (a+1)*P) +
      (N : ℂ)*L (C (a : ℂ)*((mvPowerSum N (a+1)-mvPowerSum N a)*P) +
        hankelShiftDeriv N (a+1) P - hankelShiftDeriv N a P) := by
  let ψ := fun m => integerLaguerreEntry N d m t
  let L := hankelPolynomialFunctional (N := N) ψ
  have h := Finset.sum_congr (f := fun i : Fin N => 2*t*L (X i^2*(X i^a*P)))
    (s₁ := univ) (g := fun i : Fin N => (N : ℂ)*(d : ℂ)*L (X i^a*P) +
      (-(2 : ℂ)*(N : ℂ)*(d : ℂ)+2*t)*L (X i*(X i^a*P)) +
      (N : ℂ)*L ((X i^2-X i)*pderiv i (X i^a*P))) rfl
    (fun i _ => hankelPolynomialFunctional_integerLaguerre_contiguous (d := d) hN t i (X i^a*P))
  have h2 (i : Fin N) : (X i^2 * (X i^a*P)) = X i^(a+2)*P := by
    rw [← mul_assoc, ← pow_add, Nat.add_comm]
  have h1 (i : Fin N) : (X i * (X i^a*P)) = X i^(a+1)*P := by
    rw [← mul_assoc, pow_succ']
  simp only [h2, h1, sum_add_distrib, ← mul_sum] at h
  simp only [L, sum_hankelPolynomialFunctional_X_pow] at h
  rw [← map_sum, sum_weighted_pderiv_X_pow_mul] at h
  exact h

private def vandermondeInterior (N r : ℕ) : MvPolynomial (Fin N) ℂ :=
  ∑ i ∈ Icc 1 (r-1), mvPowerSum N i * mvPowerSum N (r-i)

private theorem vandermondeDiff_zero (N : ℕ) :
    hankelShiftDeriv N 0 (hankelVandermonde N ^ 2) =
      hankelVandermonde N ^ 2 * C ((N : ℂ)*((N : ℂ)-1)) := by
  rw [hankelShiftDeriv_hankelVandermonde_sq]
  simp only [Nat.zero_add, sum_range_one, Nat.sub_zero, Nat.cast_one, map_one, one_mul, mvPowerSum_zero]
  rw [← map_mul, ← map_sub, mul_sub, mul_one]

private theorem vandermondeDiff_pos (N r : ℕ) (hr : 0 < r) :
    hankelShiftDeriv N r (hankelVandermonde N ^ 2) =
      hankelVandermonde N ^ 2 *
        (C ((2 : ℂ)*(N : ℂ)-(r : ℂ)-1)*mvPowerSum N r + vandermondeInterior N r) := by
  classical
  have hR : (range r).erase 0 = Icc 1 (r-1) := by
    ext i
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  rw [hankelShiftDeriv_hankelVandermonde_sq, Finset.sum_range_succ,
    ← Finset.sum_erase_add _ _ (mem_range.mpr hr), hR]
  simp only [Nat.sub_zero, Nat.sub_self, mvPowerSum_zero, Nat.cast_add,
    Nat.cast_one, vandermondeInterior]
  congr 1
  rw [map_sub, map_sub, map_mul, map_ofNat, map_add, map_one]
  ring


/-- Insertion of the fixed squared Vandermonde into the product functional. -/
def vandermondeHankelFunctional {N : ℕ} (ψ : ℕ → ℂ) :
    MvPolynomial (Fin N) ℂ →ₗ[ℂ] ℂ :=
  (hankelPolynomialFunctional ψ).comp (LinearMap.mulLeft ℂ (hankelVandermonde N^2))

@[simp] theorem vandermondeHankelFunctional_apply {N : ℕ} (ψ : ℕ → ℂ)
    (p : MvPolynomial (Fin N) ℂ) :
    vandermondeHankelFunctional ψ p =
      hankelPolynomialFunctional ψ ((hankelVandermonde N)^2*p) := rfl

private def vandermondeBracket (N r : ℕ) : MvPolynomial (Fin N) ℂ :=
  if r = 0 then C ((N : ℂ)*((N : ℂ)-1))
  else C ((2 : ℂ)*(N : ℂ)-(r : ℂ)-1)*mvPowerSum N r + vandermondeInterior N r

private theorem hankelShiftDeriv_vandermondeProduct (N r : ℕ) (P : MvPolynomial (Fin N) ℂ) :
    hankelShiftDeriv N r (hankelVandermonde N ^ 2 * P) =
      hankelVandermonde N ^ 2 * (vandermondeBracket N r * P + hankelShiftDeriv N r P) := by
  have hD : hankelShiftDeriv N r (hankelVandermonde N ^ 2) =
      hankelVandermonde N ^ 2 * vandermondeBracket N r := by
    by_cases hr : r = 0
    · subst r
      simpa [vandermondeBracket] using vandermondeDiff_zero N
    · rw [vandermondeBracket, ite_eq_right hr]
      exact vandermondeDiff_pos N r (Nat.pos_of_ne_zero hr)
  rw [hankelShiftDeriv_mul, hD, mul_add, mul_assoc]

private theorem linearMap_apply_C_mul {N : ℕ} (L : MvPolynomial (Fin N) ℂ →ₗ[ℂ] ℂ)
    (a : ℂ) (P : MvPolynomial (Fin N) ℂ) :
    L (C a*P) = a*L P := by rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem vandermondeFunctional_mul_power_sum {N : ℕ} (ψ : ℕ → ℂ)
    (hN : 0 < N) (r : ℕ) (P : MvPolynomial (Fin N) ℂ) :
    hankelPolynomialFunctional ψ (mvPowerSum N r * (hankelVandermonde N^2*P)) =
      (N : ℂ)*vandermondeHankelFunctional ψ (normalizedMvPowerSum N r * P) := by
  rw [← C_rank_mul_normalizedMvPowerSum N r hN, vandermondeHankelFunctional_apply,
    ← linearMap_apply_C_mul]
  congr 1
  ring

private theorem vandermondeFunctional_contiguous {N d : ℕ} (hN : 0 < N) (t : ℂ)
    (a : ℕ) (P : MvPolynomial (Fin N) ℂ) :
    let F := vandermondeHankelFunctional (fun m => integerLaguerreEntry N d m t)
    2*t*F (normalizedMvPowerSum N (a+2)*P) =
      (N : ℂ)*((d : ℂ)-(a : ℂ))*F (normalizedMvPowerSum N a*P) +
      ((N : ℂ)*((a : ℂ)-2*(d : ℂ))+2*t)*F (normalizedMvPowerSum N (a+1)*P) +
      F (vandermondeBracket N (a+1)*P) - F (vandermondeBracket N a*P) +
      (F (hankelShiftDeriv N (a+1) P) - F (hankelShiftDeriv N a P)) := by
  let ψ := fun m => integerLaguerreEntry N d m t
  let L := hankelPolynomialFunctional (N := N) ψ
  let F := vandermondeHankelFunctional (N := N) ψ
  change 2*t*F _ = _
  have h := hankelPolynomialFunctional_sum_contiguous (d := d) hN t a
    (hankelVandermonde N^2*P)
  dsimp only at h
  simp only [sub_mul, linearMap_apply_C_mul, map_add, map_sub,
    vandermondeFunctional_mul_power_sum _ hN, hankelShiftDeriv_vandermondeProduct] at h
  have hF (r : ℕ) :
      L (hankelVandermonde N ^ 2 * (vandermondeBracket N r*P+hankelShiftDeriv N r P)) =
        F (vandermondeBracket N r*P) + F (hankelShiftDeriv N r P) := by
    change F (_+_) = _
    rw [map_add]
  change 2*t*((N : ℂ)*F (normalizedMvPowerSum N (a+2)*P)) =
      (N : ℂ)*(d : ℂ)*((N : ℂ)*F (normalizedMvPowerSum N a*P)) +
      (-(2 : ℂ)*(N : ℂ)*(d : ℂ)+2*t)*((N : ℂ)*F (normalizedMvPowerSum N (a+1)*P)) +
      (N : ℂ)*((a : ℂ)*((N : ℂ)*F (normalizedMvPowerSum N (a+1)*P) -
        (N : ℂ)*F (normalizedMvPowerSum N a*P)) +
        L (hankelVandermonde N ^ 2 * (vandermondeBracket N (a+1)*P + hankelShiftDeriv N (a+1) P)) -
        L (hankelVandermonde N ^ 2 * (vandermondeBracket N a*P + hankelShiftDeriv N a P))) at h
  rw [hF (a+1), hF a] at h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  apply mul_left_cancel₀ hN'
  linear_combination h

private theorem vandermondeFunctional_bracket_zero {N : ℕ} (ψ : ℕ → ℂ)
    (P : MvPolynomial (Fin N) ℂ) :
    vandermondeHankelFunctional ψ (vandermondeBracket N 0*P) =
      (N : ℂ)*((N : ℂ)-1)*vandermondeHankelFunctional ψ P := by
  rw [vandermondeBracket, ite_eq_left rfl, linearMap_apply_C_mul]

private theorem vandermondeFunctional_bracket_pos {N : ℕ} (ψ : ℕ → ℂ)
    (hN : 0 < N) (r : ℕ) (hr : 0 < r) (P : MvPolynomial (Fin N) ℂ) :
    let F := vandermondeHankelFunctional (N := N) ψ
    F (vandermondeBracket N r*P) =
      ((2 : ℂ)*(N : ℂ)-(r : ℂ)-1)*(N : ℂ)*F (normalizedMvPowerSum N r*P) +
      (N : ℂ)^2 * ∑ j ∈ Icc 1 (r-1),
        F (normalizedMvPowerSum N j*(normalizedMvPowerSum N (r-j)*P)) := by
  let F := vandermondeHankelFunctional (N := N) ψ
  change F _ = _
  rw [vandermondeBracket, ite_eq_right (Nat.ne_of_gt hr), add_mul, map_add]
  congr 1
  · rw [mul_assoc, linearMap_apply_C_mul, ← C_rank_mul_normalizedMvPowerSum N r hN,
      mul_assoc, linearMap_apply_C_mul, mul_assoc]
  · rw [vandermondeInterior, sum_mul, map_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← C_rank_mul_normalizedMvPowerSum N j hN, ← C_rank_mul_normalizedMvPowerSum N (r-j) hN]
    have he : C (N : ℂ) * normalizedMvPowerSum N j * (C (N : ℂ) * normalizedMvPowerSum N (r-j)) * P =
        C ((N : ℂ)^2) * (normalizedMvPowerSum N j*(normalizedMvPowerSum N (r-j)*P)) := by
      rw [map_pow]
      ring
    rw [he, linearMap_apply_C_mul]

private theorem vandermondeFunctional_marked_deriv {N : ℕ} (ψ : ℕ → ℂ)
    (a b : ℕ) (q : List ℕ) :
    let F := vandermondeHankelFunctional (N := N) ψ
    F (hankelShiftDeriv N a (hankelMarkedPolynomial N q)) -
      F (hankelShiftDeriv N b (hankelMarkedPolynomial N q)) =
      ∑ j : Fin q.length, (q[j.val] : ℂ) *
        (F (hankelMarkedPolynomial N ((q[j.val]+a) :: q.eraseIdx j.val)) -
          F (hankelMarkedPolynomial N ((q[j.val]+b) :: q.eraseIdx j.val))) := by
  simp only [hankelShiftDeriv_hankelMarkedPolynomial, map_sum, linearMap_apply_C_mul,
    ← Finset.sum_sub_distrib, ← mul_sub]

/-- The shifted trace at order two, including the shifts of every other marked
column and the cancellation of the rank-squared terms. -/
theorem vandermondeFunctional_secondOrder {N S : ℕ} (hN : 0 < N)
    (t : ℂ) (q : List ℕ) :
    let F (r : List ℕ) := vandermondeHankelFunctional (N := N)
      (fun m => integerLaguerreEntry N (N+S-1) m t) (hankelMarkedPolynomial N r)
    2*t*F (2 :: q) = (N : ℂ)*(S : ℂ)*F q +
      (-2*(N : ℂ)*(S : ℂ)+2*t)*F (1 :: q) +
      ∑ j : Fin q.length, (q[j.val] : ℂ) *
        (F ((q[j.val]+1) :: q.eraseIdx j.val) - F (q[j.val] :: q.eraseIdx j.val)) := by
  let ψ := fun m => integerLaguerreEntry N (N+S-1) m t
  let F := vandermondeHankelFunctional (N := N) ψ
  let P := hankelMarkedPolynomial N q
  have h := vandermondeFunctional_contiguous (d := N+S-1) hN t 0 P
  dsimp only at h ⊢
  change 2*t*F (normalizedMvPowerSum N 2*P) = _ at h
  change 2*t*F (normalizedMvPowerSum N 2*P) = _
  simp only [Nat.zero_add] at h
  rw [vandermondeFunctional_bracket_pos ψ hN 1 (by decide),
    vandermondeFunctional_bracket_zero ψ, vandermondeFunctional_marked_deriv ψ 1 0 q,
    normalizedMvPowerSum_zero N hN, one_mul] at h
  have hI : Icc 1 (1-1) = (∅ : Finset ℕ) := by decide
  have hNS : 1 ≤ N+S := by omega
  simp only [hI, sum_empty, mul_zero, add_zero, Nat.cast_zero, sub_zero, zero_sub,
    Nat.cast_one, Nat.cast_sub hNS, Nat.cast_add] at h
  simp only [F, P, ψ, hankelMarkedPolynomial_cons] at h ⊢
  linear_combination h

/-- The positive shifted trace, with the two Vandermonde convolutions and
one translation of each remaining mark. -/
theorem vandermondeFunctional_higherOrder {N S : ℕ} (hN : 0 < N)
    (t : ℂ) (a : ℕ) (ha : 0 < a) (q : List ℕ) :
    let F (r : List ℕ) := vandermondeHankelFunctional (N := N)
      (fun m => integerLaguerreEntry N (N+S-1) m t) (hankelMarkedPolynomial N r)
    2*t*F ((a+2) :: q) = (N : ℂ)*((S : ℂ)-(N : ℂ))*F (a :: q) +
      (-2*(N : ℂ)*(S : ℂ)+2*t)*F ((a+1) :: q) +
      (N : ℂ)^2 * ((∑ i ∈ Icc 1 a, F (i :: (a+1-i) :: q)) -
        (∑ i ∈ Icc 1 (a-1), F (i :: (a-i) :: q))) +
      ∑ j : Fin q.length, (q[j.val] : ℂ) *
        (F ((q[j.val]+a+1) :: q.eraseIdx j.val) - F ((q[j.val]+a) :: q.eraseIdx j.val)) := by
  let ψ := fun m => integerLaguerreEntry N (N+S-1) m t
  let F := vandermondeHankelFunctional (N := N) ψ
  let P := hankelMarkedPolynomial N q
  have h := vandermondeFunctional_contiguous (d := N+S-1) hN t a P
  dsimp only at h ⊢
  change 2*t*F (normalizedMvPowerSum N (a+2)*P) = _ at h
  change 2*t*F (normalizedMvPowerSum N (a+2)*P) = _
  rw [vandermondeFunctional_bracket_pos ψ hN (a+1) (Nat.succ_pos a),
    vandermondeFunctional_bracket_pos ψ hN a ha,
    vandermondeFunctional_marked_deriv ψ (a+1) a q] at h
  have hNS : 1 ≤ N+S := by omega
  simp only [Nat.add_sub_cancel, Nat.cast_sub hNS, Nat.cast_add, Nat.cast_one,
    ← Nat.add_assoc, F, P, ψ, hankelMarkedPolynomial_cons] at h ⊢
  linear_combination h

end ExchangeableArrays
