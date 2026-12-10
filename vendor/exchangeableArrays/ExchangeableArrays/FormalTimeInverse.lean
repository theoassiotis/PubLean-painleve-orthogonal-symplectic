module

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-! Negative-binomial coefficients of a formal inverse in one time coordinate. -/

@[expose] public section

open Finset MvPowerSeries
open scoped BigOperators

namespace ExchangeableArrays

noncomputable section

private def oneTimeEmbedding {J : Type*} (x : J) : Unit ↪ J :=
  ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem oneTimeEmbedding_apply {J : Type*} (x : J) (u : Unit) :
    oneTimeEmbedding x u = x := rfl

variable {K : Type*} [Field K]

/-- The formal inverse power of `t + X x` with coefficients supported at `x`. -/
@[no_expose] def formalTimeInversePower {J : Type*} (x : J) (t : K) (n : ℕ) :
    MvPowerSeries J K :=
  rename (oneTimeEmbedding x)
    (PowerSeries.C (t⁻¹^n)*PowerSeries.rescale (-t⁻¹) (PowerSeries.invOneSubPow K n).val)

theorem formalTimeInversePower_mul {J : Type*} (x : J) (t : K) (ht : t ≠ 0) (n : ℕ) :
    (C t + X x)^n*formalTimeInversePower x t n = 1 := by
  let S := PowerSeries.rescale (-t⁻¹)
  have hRewrite : PowerSeries.C t+PowerSeries.X =
      PowerSeries.C t*S (1-PowerSeries.X) := by
    dsimp only [S]
    rw [map_sub, map_one, PowerSeries.rescale_X, mul_sub, mul_one, ← mul_assoc,
      ← map_mul, mul_neg, mul_inv_cancel₀ ht, map_neg, map_one, neg_one_mul, sub_neg_eq_add]
  have hConst : (PowerSeries.C t)^n * PowerSeries.C (t⁻¹^n) = 1 := by
    rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ ht, one_pow, map_one]
  have hSeries : (S (1-PowerSeries.X))^n * S (PowerSeries.invOneSubPow K n).val = 1 := by
    rw [← map_pow, ← map_mul, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    simp
  have h : (PowerSeries.C t+PowerSeries.X)^n *
      (PowerSeries.C (t⁻¹^n)*S (PowerSeries.invOneSubPow K n).val) = 1 := by
    rw [hRewrite, mul_pow, mul_mul_mul_comm, hConst, hSeries, mul_one]
  have H := congrArg (rename (R := K) (oneTimeEmbedding x)) h
  simpa only [formalTimeInversePower, S, map_mul, map_pow, map_add, map_one,
    PowerSeries.C, PowerSeries.X, rename_C, rename_X, oneTimeEmbedding_apply] using H

/-- A negative-binomial coefficient of the one-time inverse in the
multivariate ring. The exponent of the denominator is `i+1+n`. -/
theorem coeff_formalTimeInversePower_single {J : Type*} (x : J) (t : K) (i n : ℕ) :
    coeff (Finsupp.single x n) (formalTimeInversePower x t (i+1)) =
      ((i+n).choose i : K)*(-1 : K)^n/t^(i+1+n) := by
  have hX : Finsupp.single x n =
      Finsupp.embDomain (oneTimeEmbedding x) (Finsupp.single () n) := by
    rw [Finsupp.embDomain_single]
    rfl
  rw [hX, formalTimeInversePower, coeff_embDomain_rename, PowerSeries.coeff_coeToMvPowerSeries,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
    show -t⁻¹ = (-1 : K)*t⁻¹ by ring, mul_pow, div_eq_mul_inv, pow_add t, mul_inv_rev]
  simp only [← inv_pow]
  ring

private theorem coeff_formalTimeInversePower_off {J : Type*} (x : J) (t : K)
    (i : ℕ) (α : J →₀ ℕ) (h : α ≠ Finsupp.single x (α x)) :
    coeff α (formalTimeInversePower x t i) = 0 := by
  unfold formalTimeInversePower
  apply coeff_rename_eq_zero
  rintro ⟨b, hb⟩
  nth_rw 1 [Finsupp.unique_single b] at hb
  rw [Finsupp.mapDomain_single] at hb
  change Finsupp.single x (b ()) = α at hb
  apply h
  rw [← hb, Finsupp.single_eq_same]

/-- Multiplying by a one-time inverse convolves only the exponent of that
time. All other exponents in the forcing coefficient are retained. -/
theorem coeff_formalTimeInversePower_mul {J : Type*} [DecidableEq J] (x : J) (t : K)
    (i : ℕ) (α : J →₀ ℕ) (F : MvPowerSeries J K) :
    coeff α (formalTimeInversePower x t (i+1) * F) =
      ∑ e ∈ range (α x+1), ((i+e).choose i : K)*(-1 : K)^e/t^(i+1+e) *
        coeff (α-Finsupp.single x e) F := by
  let h (p : (J →₀ ℕ) × (J →₀ ℕ)) := p.1 = Finsupp.single x (p.1 x)
  rw [coeff_mul, ← Finset.sum_filter_of_ne (p := h) (by
    intro p _ hp
    by_contra hnp
    exact hp (by rw [coeff_formalTimeInversePower_off x t (i+1) p.1 hnp, zero_mul]))]
  apply Finset.sum_bij (fun p _ => p.1 x)
  · intro p hp
    have hm := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
    have hn := congrArg (fun v : J →₀ ℕ => v x) hm
    simp only [Finsupp.add_apply] at hn
    simp only [mem_range]
    omega
  · intro p hp q hq he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have hfst : p.1 = q.1 := hp'.trans (by rw [he]; exact hq'.symm)
    have hsum := (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1).trans
      (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hq).1).symm
    rw [hfst] at hsum
    exact Prod.ext hfst (add_left_cancel hsum)
  · intro e he
    let b := Finsupp.single x e
    have hb : b ≤ α := Finsupp.single_le_iff.mpr (by simp only [mem_range] at he; omega)
    refine ⟨(b, α-b), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hb)
    · simp [h, b]
    · simp [b]
  · intro p hp
    have hfst := (Finset.mem_filter.mp hp).2
    have hadd := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
    have hsnd : p.2 = α - Finsupp.single x (p.1 x) := by
      rw [← hfst, ← hadd, add_tsub_cancel_left]
    rw [← hsnd, show p.1 = Finsupp.single x (p.1 x) from hfst,
      coeff_formalTimeInversePower_single, Finsupp.single_eq_same]

end

end ExchangeableArrays
