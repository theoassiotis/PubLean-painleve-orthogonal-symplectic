module

public import SineBetaBKT.FiniteCoordinates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded forcing and a linear entrance rate give a time-linear finite energy
estimate. The estimate is uniform in the rank. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.FiniteEnergy

open Filter MeasureTheory Set
open scoped BigOperators Topology


/-- Finitely many component entrance estimates give an estimate in the finite norm. -/
theorem finiteNorm_eventually_le_mul {N : ℕ} {u : ℝ → ℕ → ℂ}
    (hu : ∀ k, k ≤ N → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ‖u t k‖ ≤ C * t) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, finiteNorm N (u t) ≤ C * t := by
  have hs (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (k ≤ N →
      ∀ᶠ t : ℝ in 𝓝[>] 0, ‖u t k‖ ≤ C * t) := by
    by_cases hk : k ≤ N
    · obtain ⟨C, hC, hu⟩ := hu k hk
      exact ⟨C, hC, fun _ => hu⟩
    · exact ⟨0, le_rfl, fun h => (hk h).elim⟩
  choose C hC hu using hs
  let S := ∑ k ∈ Finset.range (N + 1), C k ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨Real.sqrt S, ?_⟩
  have ht := (eventually_all_finset (Finset.range (N + 1))).2 (fun k hk =>
    hu k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  filter_upwards [ht, self_mem_nhdsWithin] with t ht htpos
  apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
    (mul_nonneg (Real.sqrt_nonneg _) htpos.le)
  rw [sq_finiteNorm, mul_pow, Real.sq_sqrt hS, show S = _ from rfl, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  rw [← Complex.sq_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ht k hk) 2

theorem finiteNorm_le_of_linear_entrance {a : ℂ} (ha : 1 < a.re)
    {N : ℕ} {w f : ℝ → ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ x, 0 < x → HasInhomogeneousDerivAt a N f w x)
    (hf : ∀ k, k ≤ N → ContinuousOn (fun x => f x k) (Ioi 0))
    (hbound : ∀ x, 0 < x → finiteNorm N (f x) ≤ B)
    (hzero : ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, finiteNorm N (w t) ≤ C * t)
    {x : ℝ} (hx : 0 < x) :
    finiteNorm N (w x) ≤ x * B / (1 - kappa a) := by
  obtain ⟨C, hC⟩ := hzero
  have hσ := inv_re_bounds ha
  have hg : 0 < 1 - kappa a := by unfold kappa; linarith [hσ.1]
  have hκ : -1 < -kappa a := by linarith
  have hfcont := continuousOn_finiteNorm hf
  have hest (t : ℝ) (ht : 0 < t) (htx : t ≤ x) (hstart : finiteNorm N (w t) ≤ C * t) :
      finiteNorm N (w x) ≤ C * x ^ kappa a * t ^ (1 - kappa a) +
        x * B / (1 - kappa a) := by
    have hpos (s : ℝ) (hs : s ∈ Icc t x) : 0 < s := ht.trans_le hs.1
    have hpow : ContinuousOn (fun s : ℝ => s ^ (-kappa a)) (Icc t x) :=
      continuousOn_id.rpow_const (fun s hs => Or.inl (hpos s hs).ne')
    have hsc : Icc t x ⊆ Ioi (0 : ℝ) := fun s hs => hpos s hs
    have hi : IntegrableOn (fun s : ℝ => s ^ (-kappa a) * finiteNorm N (f s)) (Icc t x) volume :=
      (hpow.mul (hfcont.mono hsc)).integrableOn_compact isCompact_Icc
    have hsol := inhomogeneous_finiteNorm_le ht htx hσ.1.le hσ.2.le
      (fun s hs => hw s (hpos s hs)) hi
    have hint (s : ℝ) (hs : s ∈ Icc t x) :
        s ^ (-kappa a) * finiteNorm N (f s) ≤ B * s ^ (-kappa a) := by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hbound s (hpos s hs)) (Real.rpow_nonneg (hpos s hs).le _)
    have hcompare := intervalIntegral.integral_mono_on (μ := volume) htx
      ((hpow.mul (hfcont.mono hsc)).intervalIntegrable_of_Icc htx)
      ((continuousOn_const.mul hpow).intervalIntegrable_of_Icc htx) hint
    change (∫ s in t..x, s ^ (-kappa a) * finiteNorm N (f s)) ≤
      (∫ s in t..x, B * s ^ (-kappa a)) at hcompare
    have hid :
        (∫ s in t..x, B * s ^ (-kappa a)) =
          B * ((x ^ (1 - kappa a) - t ^ (1 - kappa a)) / (1 - kappa a)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hκ)]
      have harg : -kappa a + 1 = 1 - kappa a := by ring
      rw [harg]
    calc
      _ ≤ (x / t) ^ kappa a * finiteNorm N (w t) +
          x ^ kappa a * (∫ s in t..x, s ^ (-kappa a) * finiteNorm N (f s)) := hsol
      _ ≤ (x / t) ^ kappa a * (C * t) +
          x ^ kappa a * (B * (x ^ (1 - kappa a) / (1 - kappa a))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hstart (Real.rpow_nonneg (by positivity) _))
          (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.le _))
        rw [hid] at hcompare
        exact hcompare.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (sub_le_self _ (Real.rpow_nonneg ht.le _)) hg.le) hB)
      _ = _ := by
        rw [Real.div_rpow hx.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
        have hxpow : x ^ kappa a * x ^ (1 - kappa a) = x := by
          rw [← Real.rpow_add hx, show kappa a + (1 - kappa a) = 1 by ring, Real.rpow_one]
        have htpow : t ^ (-kappa a) * t = t ^ (1 - kappa a) := by
          rw [← Real.rpow_add_one ht.ne', show -kappa a + 1 = 1 - kappa a by ring]
        calc
          _ = C * x ^ kappa a * (t ^ (-kappa a) * t) +
              (x ^ kappa a * x ^ (1 - kappa a)) * B / (1 - kappa a) := by ring
          _ = _ := by rw [hxpow, htpow]
  have hzero' : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := ((hzero'.rpow_const_nhds_zero hg).const_mul (C * x ^ kappa a)).add_const
    (x * B / (1 - kappa a))
  simp only [mul_zero, zero_add] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [hC, self_mem_nhdsWithin, (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds]
    with t ht he htx
  exact hest t he htx.le ht

end SineBetaBKT.FiniteEnergy
