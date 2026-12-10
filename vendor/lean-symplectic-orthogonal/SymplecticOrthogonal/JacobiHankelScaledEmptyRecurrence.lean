module

public import SymplecticOrthogonal.JacobiEmptyTraceRecurrence
public import SymplecticOrthogonal.JacobiHankelScaledHookInitial

/-! The empty trace recurrence (60) and its forcing (70) in rank-scaled
time. Scaling each trace by one additional (N^{-2}) preserves the
coefficient of each adjacent difference. -/

open Finset ExchangeableArrays MvPowerSeries
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- A mixed coefficient of the empty trace, normalized as a nonempty hook. -/
def jacobiScaledEmptyTraceJet {k : ℕ} (N : ℕ) (a b : ℝ) (n : Fin k → ℕ) (r : ℕ) (t : ℝ) : ℝ :=
  jacobiHankelFactorialCoeff n
      (shiftedHankelTrace (jacobiHankelEntrySeries k N a b (t/(N:ℝ)^2)) N emptyHankelPartition r) /
    ((N:ℝ)^2)^(∑ q, n q) / (N:ℝ)^2

/-- The forcing term of the scaled empty trace recurrence. -/
def jacobiScaledEmptyTraceForcing {k : ℕ} (N : ℕ) (a b : ℝ) (n : Fin k → ℕ) (r : ℕ)
    (t : ℝ) : ℝ :=
  jacobiHankelFactorialCoeff n
      (jacobiEmptyTraceForcing (jacobiHankelEntrySeries k N a b (t/(N:ℝ)^2)) N
        (C a) (C b) (C (t/(N:ℝ)^2)) r) /
    ((N:ℝ)^2)^(∑ q, n q)

private theorem sum_update_sub_one {k : ℕ} (n : Fin k → ℕ) (q : Fin k) (hq : 0 < n q) :
    (∑ i, Function.update n q (n q-1) i) + 1 = ∑ i, n i := by
  classical
  rw [← sum_erase_add _ _ (mem_univ q), ← sum_erase_add _ n (mem_univ q), Function.update_self]
  have h : (∑ i ∈ univ.erase q, Function.update n q (n q-1) i) = ∑ i ∈ univ.erase q, n i := by
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [h]
  omega

/-- Cleared empty-trace recurrence in scaled time. -/
theorem jacobiScaledEmptyTraceJet_recurrence {k N : ℕ} (hN : 0 < N) (a : ℝ) {b t : ℝ}
    (n : Fin k → ℕ) (r : ℕ) (hb : -1 < b) (ht : 0 < t) :
    let T := fun β j => jacobiScaledEmptyTraceJet N a b β j t
    t * T n (r+2) = jacobiScaledEmptyTraceForcing N a b n r t +
      ∑ q : Fin k, ((q.val+2 : ℕ) : ℝ) * (n q : ℝ) *
        (T (Function.update n q (n q-1)) (r+1+(q.val+2)) -
          T (Function.update n q (n q-1)) (r+(q.val+2))) := by
  dsimp only
  let c := (N:ℝ)^2
  let m := ∑ q, n q
  let s := t/c
  let E := jacobiHankelEntrySeries k N a b s
  let U := fun β j => jacobiHankelFactorialCoeff β (shiftedHankelTrace E N emptyHankelPartition j)
  let Z := jacobiHankelFactorialCoeff n (jacobiEmptyTraceForcing E N (C a) (C b) (C s) r)
  have hc : 0 < c := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  have hu := jacobiEmptyTraceFactorialCoeff_recurrence k N a r n hb (div_pos ht hc)
  dsimp only at hu
  change s * U n (r+2) = Z + _ at hu
  have hs := congrArg (fun x : ℝ => x / c^m) hu
  change s * U n (r+2) / c^m = (Z + _)/c^m at hs
  have hScale : s * U n (r+2) / c^m = t * (U n (r+2)/c^m/c) := by
    dsimp [s]
    ring
  rw [hScale, add_div, sum_div] at hs
  change t * (U n (r+2)/c^m/c) = Z/c^m + _
  rw [hs]
  apply congrArg (fun x : ℝ => Z/c^m + x)
  apply sum_congr rfl
  intro q _
  change (((q.val+2 : ℕ) : ℝ) * (n q : ℝ) *
      (U _ (r+1+(q.val+2)) - U _ (r+(q.val+2)))) / c^m = _
  by_cases hq : n q = 0
  · simp [hq]
  · let β := Function.update n q (n q-1)
    change _ = ((q.val+2 : ℕ) : ℝ) * (n q : ℝ) *
      (U β (r+1+(q.val+2))/c^(∑ j, β j)/c - U β (r+(q.val+2))/c^(∑ j, β j)/c)
    have h := sum_update_sub_one n q (Nat.pos_of_ne_zero hq)
    change (∑ j, β j) + 1 = m at h
    rw [← h, pow_succ, div_div, div_div]
    ring

private theorem factorialCoeff_sum_C_mul {k : ℕ} {ι : Type*} (n : Fin k → ℕ) (s : Finset ι)
    (c : ι → ℝ) (p : ι → MvPowerSeries (Fin k) ℝ) :
    jacobiHankelFactorialCoeff n (∑ i ∈ s, C (c i) * p i) =
      ∑ i ∈ s, c i * jacobiHankelFactorialCoeff n (p i) := by
  rw [← jacobiHankelFactorialCoeffLinearMap_apply, map_sum]
  simp only [jacobiHankelFactorialCoeffLinearMap_apply, jacobiHankelFactorialCoeff_C_mul]

/-- Equation (70) at delay zero, with the quadratic rank contribution
already collected. -/
theorem jacobiScaledEmptyTraceForcing_zero {k N : ℕ} (hN : 0 < N) (a b : ℝ)
    (n : Fin k → ℕ) (t : ℝ) :
    jacobiScaledEmptyTraceForcing N a b n 0 t =
      (N:ℝ) * ((N:ℝ)+a+b) * jacobiScaledEmptyJet N a b n t +
      (t-a*(N:ℝ)^2) * jacobiScaledHookJet N a b n 1 0 t := by
  let c := (N:ℝ)^2
  let s := t/c
  let E := jacobiHankelEntrySeries k N a b s
  let Q := shiftedHankelDet E N emptyHankelPartition
  let H := hankelHookDet E N 1 0
  have hc : c ≠ 0 := (sq_pos_of_pos (Nat.cast_pos.mpr hN)).ne'
  have hZ : jacobiEmptyTraceForcing E N (C a) (C b) (C s) 0 =
      C ((N:ℝ)*((N:ℝ)+a+b)) * Q + C (s-a) * H := by
    rw [jacobiEmptyTraceForcing_zero E N hN]
    simp only [Q, H, map_mul, map_add, map_sub, map_natCast]
  have h := congrArg (jacobiHankelFactorialCoeffLinearMap n) hZ
  simp only [map_add, jacobiHankelFactorialCoeffLinearMap_apply,
    jacobiHankelFactorialCoeff_C_mul] at h
  change jacobiHankelFactorialCoeff n
      (jacobiEmptyTraceForcing E N (C a) (C b) (C s) 0)/c^(∑ j, n j) =
    _ * (jacobiHankelFactorialCoeff n Q/c^(∑ j, n j)) +
      (t-a*c) * (jacobiHankelFactorialCoeff n H/c^(∑ j, n j)/c)
  rw [h, add_div, mul_div_assoc]
  congr 1
  dsimp [s]
  field_simp

/-- At positive delay the two signed hook sums expose exactly their
rank² multipliers. -/
theorem jacobiScaledEmptyTraceForcing_pos {k N : ℕ} (hN : 0 < N) (a b : ℝ)
    (n : Fin k → ℕ) (r : ℕ) (hr : 0 < r) (t : ℝ) :
    jacobiScaledEmptyTraceForcing N a b n r t =
      (∑ i : Fin (r+1), (t+(N:ℝ)^2*((r:ℝ)+2-2*((i.val+1 : ℕ):ℝ)-a)) *
        (-1:ℝ)^i.val * jacobiScaledHookJet N a b n (r+1) i t) +
      ∑ i : Fin r, (N:ℝ)^2*(a+b-1+2*((i.val+1 : ℕ):ℝ)-(r:ℝ)) *
        (-1:ℝ)^i.val * jacobiScaledHookJet N a b n r i t := by
  let c := (N:ℝ)^2
  let s := t/c
  let m := ∑ j, n j
  let E := jacobiHankelEntrySeries k N a b s
  let u (i : Fin (r+1)) := (s-a+(r:ℝ)+2-2*((i.val+1 : ℕ):ℝ)) * (-1:ℝ)^i.val
  let v (i : Fin r) := (a+b-1+2*((i.val+1 : ℕ):ℝ)-(r:ℝ)) * (-1:ℝ)^i.val
  have hc : c ≠ 0 := (sq_pos_of_pos (Nat.cast_pos.mpr hN)).ne'
  have hZ : jacobiEmptyTraceForcing E N (C a) (C b) (C s) r =
      (∑ i : Fin (r+1), C (u i) * hankelHookDet E N (r+1) i) +
      ∑ i : Fin r, C (v i) * hankelHookDet E N r i := by
    rw [jacobiEmptyTraceForcing_pos E N r hr]
    simp only [u, v, map_mul, map_add, map_sub, map_pow,
      map_neg, map_one, map_ofNat, map_natCast]
  have h := congrArg (jacobiHankelFactorialCoeffLinearMap n) hZ
  simp only [map_add, jacobiHankelFactorialCoeffLinearMap_apply, factorialCoeff_sum_C_mul] at h
  change jacobiHankelFactorialCoeff n
      (jacobiEmptyTraceForcing E N (C a) (C b) (C s) r)/c^m = _
  rw [h, add_div, sum_div, sum_div]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    let H := jacobiHankelFactorialCoeff n (hankelHookDet E N (r+1) i)
    change u i * H/c^m = (t+c*((r:ℝ)+2-2*((i.val+1 : ℕ):ℝ)-a)) *
      (-1:ℝ)^i.val * (H/c^m/c)
    unfold u s
    field_simp
    ring
  · apply sum_congr rfl
    intro i _
    let H := jacobiHankelFactorialCoeff n (hankelHookDet E N r i)
    change v i * H/c^m = c*(a+b-1+2*((i.val+1 : ℕ):ℝ)-(r:ℝ)) *
      (-1:ℝ)^i.val * (H/c^m/c)
    unfold v
    field_simp

/-- One more higher-time mark converts the scaled empty jet to the
corresponding scaled empty trace. -/
theorem jacobiScaledEmptyJet_addMark_eq_trace {k : ℕ} (N : ℕ) (a b : ℝ)
    (n : Fin k → ℕ) (q : Fin k) (t : ℝ) :
    jacobiScaledEmptyJet N a b (fun i => n i + if i=q then 1 else 0) t =
      jacobiScaledEmptyTraceJet N a b n (q.val+2) t := by
  have h : (∑ i, (n i + if i=q then 1 else 0)) = (∑ i, n i)+1 := by
    rw [sum_add_distrib]
    simp
  unfold jacobiScaledEmptyJet jacobiScaledEmptyTraceJet
  rw [h, pow_succ, div_div]
  congr 1
  rw [← pderiv_shiftedHankelDet_jacobiHankelEntrySeries,
    jacobiHankelFactorialCoeff_pderiv]

end SymplecticOrthogonal
