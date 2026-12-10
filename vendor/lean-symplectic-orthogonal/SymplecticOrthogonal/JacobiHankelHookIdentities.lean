import SymplecticOrthogonal.JacobiHankelHookTransport
import SymplecticOrthogonal.JacobiHankelDeformation
import ExchangeableArrays.HankelWeightedAppendixTraceProducts

/-! The shifted-hook identities from the exchangeable-arrays formalisation,
with coefficients in the real formal time variables used for Jacobi moments. -/

open Finset ExchangeableArrays MvPowerSeries

namespace SymplecticOrthogonal

noncomputable section

theorem shiftedHankelTrace_hook_alternating_generic {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N r b : ℕ) (hr : 0 < r) :
    (∑ h ∈ Icc 1 b, (-1 : R)^h *
      shiftedHankelTrace ψ N (hookByArmLeg r (b - h) hr) h) =
    (∑ h ∈ Icc 1 b, (-1 : R)^h *
      shiftedHankelDet ψ N (hookByArmLeg (r + h) (b - h) (by omega))) -
      (b : R) * shiftedHankelDet ψ N (hookByArmLeg r b hr) := by
  simpa only [shiftedHankelTraceFromRows_scalar, shiftedHankelDetFromRows_scalar] using
    shiftedHankelTraceFromRows_hook_alternating (fun i : Fin N => fun m => ψ (i.val + m)) r b hr

/-- The shifted-hook coefficient of the paper, interpreted in the entry ring. -/
def hankelLowerHookWeight {R : Type*} [CommRing R] (L : ℕ) (N : R) (q : ℕ) : R :=
  2*N-2*((q+1 : ℕ) : R)+(L : R)

/-- The combined weighted hook translation holds over any commutative ring.
The portfolio theorem over complex numbers determines this integral identity
at the level of universal polynomials in the scalar entries. -/
theorem weightedShiftedHankelTrace_hook_alternating_generic {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N r b : ℕ) (hN : 0 < N) (hr : 0 < r) :
    (∑ h ∈ Icc 1 b, (-1 : R)^(h+1) *
      weightedShiftedHankelTrace ψ N (hookByArmLeg r (b-h) hr) h) =
    (∑ h ∈ Icc 1 b, (-1 : R)^(h+1) * hankelLowerHookWeight (r+b) (N : R) (b-h) *
      shiftedHankelDet ψ N (hookByArmLeg (r+h) (b-h) (by omega))) +
    (b : R)*(2*(N : R)-(b : R)-1)*shiftedHankelDet ψ N (hookByArmLeg r b hr) := by
  let s := fun h => hookByArmLeg r (b-h) hr
  let d := fun h => hookByArmLeg (r+h) (b-h) (by omega)
  have h := shiftedHankelTraceRelation_of_complex ψ N (Icc 1 b) s d (hookByArmLeg r b hr)
    (fun _ => 0) (fun h => (-1 : ℤ)^(h+1))
    (fun h => (-1 : ℤ)^(h+1) * hankelLowerHookWeight (r+b) (N : ℤ) (b-h))
    ((b : ℤ)*(2*(N : ℤ)-(b : ℤ)-1))
  simp only [s, d, Int.cast_zero, zero_mul, zero_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_natCast, Int.cast_sub, Int.cast_add, hankelLowerHookWeight] at h
  simpa only [hankelLowerHookWeight] using h (fun z => by
    simpa only [HankelAppendix.lowerHookWeight] using
      ExchangeableArrays.weightedShiftedHankelTrace_hook_alternating z N hN r b hr)

/-- The weighted hook formula on the formal higher-time Jacobi determinant. -/
theorem weightedShiftedHankelTrace_jacobiHankelEntrySeries_hook_alternating
    (k N r d : ℕ) (a b t : ℝ) (hN : 0 < N) (hr : 0 < r) :
    let R := MvPowerSeries (Fin k) ℝ
    let E := jacobiHankelEntrySeries k N a b t
    (∑ h ∈ Icc 1 d, (-1 : R)^(h+1) *
      weightedShiftedHankelTrace E N (hookByArmLeg r (d-h) hr) h) =
    (∑ h ∈ Icc 1 d, (-1 : R)^(h+1) * hankelLowerHookWeight (r+d) (N : R) (d-h) *
      shiftedHankelDet E N (hookByArmLeg (r+h) (d-h) (by omega))) +
    (d : R)*(2*(N : R)-(d : R)-1)*shiftedHankelDet E N (hookByArmLeg r d hr) :=
  weightedShiftedHankelTrace_hook_alternating_generic _ N r d hN hr

end
end SymplecticOrthogonal
