module

public import SymplecticOrthogonal.JacobiElementaryPatterns
public import SymplecticOrthogonal.JacobiElementaryLimit
public import SymplecticOrthogonal.JacobiProductMomentBounds

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Real-order elementary moment bounds at the Jacobi hard edge. -/

open Filter Finset MeasureTheory InverseWishart Set
open scoped ENNReal

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem min_mul_max_one {x : ℝ} :
    min 1 x * max 1 x = x := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h, max_eq_left h, mul_one]
  · rw [min_eq_left h, max_eq_right h, one_mul]

private theorem min_mul_max_one_rpow {x q : ℝ} (hx : 0 ≤ x) (hq : 1 ≤ q) :
    min 1 x * max 1 x ^ q = jacobiReciprocalEnvelope q x := by
  unfold jacobiReciprocalEnvelope
  rcases le_total x 1 with h | h
  · rw [min_eq_right h, max_eq_left h, Real.one_rpow, mul_one]
    exact (max_eq_left (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hx h (by norm_num : (0 : ℝ) ≤ 1) hq)).symm
  · rw [min_eq_left h, max_eq_right h, one_mul]
    exact (max_eq_right (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h hq)).symm

private theorem finiteElementary_rpow_le_mul {N : ℕ} (l : ℕ) {q : ℝ} (hq : 1 ≤ q)
    (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) :
    finiteElementary l x ^ q ≤
      finiteElementary l (jacobiReciprocalEnvelope q ∘ x) *
        finiteElementary l (fun i => min 1 (x i)) ^ (q - 1) := by
  classical
  let T := (univ : Finset (Fin N)).powersetCard l
  let lo (i : Fin N) := min 1 (x i)
  let hi (i : Fin N) := max 1 (x i)
  let L (s : Finset (Fin N)) := ∏ i ∈ s, lo i
  let U (s : Finset (Fin N)) := ∏ i ∈ s, hi i
  let A : ℝ := ∑ s ∈ T, L s
  let B : ℝ := ∑ s ∈ T, L s * U s
  let C : ℝ := ∑ s ∈ T, L s * U s ^ q
  have hL (s : Finset (Fin N)) : 0 ≤ L s := prod_nonneg fun i _ => le_min zero_le_one (hx i)
  have hU (s : Finset (Fin N)) : 0 ≤ U s :=
    prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)
  have hA : 0 ≤ A := sum_nonneg fun s _ => hL s
  have hB : 0 ≤ B := sum_nonneg fun s _ => mul_nonneg (hL s) (hU s)
  have hb : B = finiteElementary l x := by
    apply sum_congr rfl
    intro s _
    rw [← Finset.prod_mul_distrib]
    exact prod_congr rfl fun i _ => min_mul_max_one
  have hc : C = finiteElementary l (jacobiReciprocalEnvelope q ∘ x) := by
    apply sum_congr rfl
    intro s _
    unfold L U
    rw [← Real.finsetProd_rpow s hi (fun i _ => zero_le_one.trans (le_max_left _ _)) q,
      ← Finset.prod_mul_distrib]
    exact prod_congr rfl fun i _ => min_mul_max_one_rpow (hx i) hq
  change finiteElementary l x ^ q ≤ finiteElementary l (jacobiReciprocalEnvelope q ∘ x) * A ^ (q - 1)
  rw [← hb, ← hc]
  rcases hA.eq_or_lt with hAz | hAz
  · have hzero (s : Finset (Fin N)) (hs : s ∈ T) : L s = 0 :=
      le_antisymm ((single_le_sum (fun j _ => hL j) hs).trans_eq hAz.symm) (hL s)
    have hbz : B = 0 := sum_eq_zero fun s hs => by rw [hzero s hs, zero_mul]
    have hcz : C = 0 := sum_eq_zero fun s hs => by rw [hzero s hs, zero_mul]
    rw [hbz, hcz, zero_mul, Real.zero_rpow (by linarith : q ≠ 0)]
  · have hJ := (convexOn_rpow hq).map_centerMass_le
      (t := T) (w := L) (p := U) (fun s _ => hL s) hAz (fun s _ => hU s)
    have hJ' : (B / A) ^ q ≤ C / A := by
      simpa only [Finset.centerMass, smul_eq_mul, div_eq_inv_mul, Function.comp_apply] using hJ
    rw [Real.div_rpow hB hA] at hJ'
    have h := (div_le_div_iff₀ (Real.rpow_pos_of_pos hAz _) hAz).mp hJ'
    have hp : A ^ q = A ^ (q - 1) * A := by
      have hpow := Real.rpow_add hAz (q - 1) 1
      simpa only [sub_add_cancel, Real.rpow_one] using hpow
    rw [hp, ← mul_assoc] at h
    exact (mul_le_mul_iff_left₀ hAz).mp h

/-- An admissible real power is bounded by the same finite label patterns
as in the integer proof, with a single enlarged weight per distinct particle. -/
theorem finiteElementary_rpow_le_patterns {N : ℕ} (l p : ℕ) {q : ℝ}
    (hq : 1 ≤ q) (hqp : q - 1 ≤ p) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) :
    finiteElementary l x ^ q ≤
      (∑ r : ElementaryPattern l 1,
        ∑ e : Fin (elementaryPatternRank r) ↪ Fin N,
          ∏ j, jacobiReciprocalEnvelope q (x (e j))) +
      (∑ r : ElementaryPattern l (p + 1),
        ∑ e : Fin (elementaryPatternRank r) ↪ Fin N,
          ∏ j, jacobiReciprocalEnvelope q (x (e j))) := by
  let v := jacobiReciprocalEnvelope q ∘ x
  let w := fun i => min 1 (x i)
  have hw₀ (i) : 0 ≤ w i := le_min zero_le_one (hx i)
  have hw₁ (i) : w i ≤ 1 := min_le_left _ _
  have hwv (i) : w i ≤ v i := (min_le_right _ _).trans (le_max_left _ _)
  have hv : 0 ≤ finiteElementary l v := sum_nonneg fun s _ => prod_nonneg fun i _ => (hw₀ i).trans (hwv i)
  have hw : 0 ≤ finiteElementary l w := sum_nonneg fun s _ => prod_nonneg fun i _ => hw₀ i
  have hP : finiteElementary l w ^ (q - 1) ≤ 1 + finiteElementary l w ^ p := by
    by_cases h : finiteElementary l w ≤ 1
    · exact (Real.rpow_le_one hw h (by linarith)).trans
        (le_add_of_nonneg_right (pow_nonneg hw _))
    · rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hqp).trans
        (le_add_of_nonneg_left zero_le_one)
  have hBase := finiteElementary_mul_pow_le_sum_patterns l 0 v w hw₀ hw₁ hwv
  simp only [pow_zero, mul_one] at hBase
  calc
    _ ≤ finiteElementary l v * finiteElementary l w ^ (q - 1) := finiteElementary_rpow_le_mul l hq x hx
    _ ≤ finiteElementary l v * (1 + finiteElementary l w ^ p) := mul_le_mul_of_nonneg_left hP hv
    _ = finiteElementary l v + finiteElementary l v * finiteElementary l w ^ p := by rw [mul_add, mul_one]
    _ ≤ _ := add_le_add hBase (finiteElementary_mul_pow_le_sum_patterns l p v w hw₀ hw₁ hwv)

/-- Proposition 3.2 with the full admissible real moment range. -/
theorem jacobi_uniform_scaledElementaryMoment_real (a b : ℝ)
    (ha : 0 < a) (hb : -1 < b) (l : ℕ) (q : ℝ) (hq : 1 ≤ q) (hqa : q < a + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      Integrable (fun x => scaledJacobiElementary l x ^ q) (jacobiLaw N a b) ∧
      (∫ x, scaledJacobiElementary l x ^ q ∂jacobiLaw N a b) ≤ C := by
  classical
  have ha' : -1 < a := by linarith
  have (N : ℕ) : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha' hb
  obtain ⟨p, hp⟩ := exists_nat_ge (q - 1)
  obtain ⟨C, hC, hOne⟩ := scaledJacobi_onePoint_envelope_bound a b ha hb q hq hqa
  let B (s : ℕ) := ∑ r : ElementaryPattern l s, C ^ elementaryPatternRank r
  refine ⟨max 1 (B 1 + B (p + 1)), zero_le_one.trans (le_max_left _ _), fun N => ?_⟩
  rcases N with _ | N
  · have hzero (x : Fin 0 → ℝ) : scaledJacobiElementary l x = if l = 0 then 1 else 0 := by
      by_cases hl : l = 0
      · simp [hl, scaledJacobiElementary, finiteElementary]
      · have h : (univ : Finset (Fin 0)).powersetCard l = ∅ :=
          Finset.powersetCard_eq_empty.mpr (by simpa using Nat.pos_of_ne_zero hl)
        simp only [scaledJacobiElementary, finiteElementary, h, sum_empty, ite_eq_right hl]
    simp_rw [hzero]
    by_cases hl : l = 0
    · simp [hl]
    · simp [hl, Real.zero_rpow (show q ≠ 0 by linarith), zero_le_one.trans (le_max_left (1 : ℝ) _)]
  · let w (z : Positive) := jacobiReciprocalEnvelope q z.val⁻¹
    have hw : Measurable w := (measurable_jacobiReciprocalEnvelope q).comp measurable_subtype_coe.inv
    have hw₀ (z : Positive) : 0 ≤ w z := jacobiReciprocalEnvelope_nonneg q
      (inv_nonneg.mpr z.property.le)
    let F {s : ℕ} (r : ElementaryPattern l s) (x : Fin (N + 1) → ℝ) :=
      Draft.finiteFactorialTest
        (fun z : Fin (elementaryPatternRank r) → Positive => ∏ i, w (z i))
        ((((N + 1 : ℕ) : ℝ) ^ 2) • x)
    have hF {s : ℕ} (r : ElementaryPattern l s) :
        Integrable (F r) (jacobiLaw (N + 1) a b) ∧
        (∫ x, F r x ∂jacobiLaw (N + 1) a b) ≤ C ^ elementaryPatternRank r :=
      integral_scaledJacobi_weighted_factorial_le a b ha' hb (N + 1) (elementaryPatternRank r)
        (Nat.succ_pos N) (fun _ => w) (fun _ => hw) (fun _ => hw₀) hC
        (fun _ => hOne (N + 1) (Nat.succ_pos N))
    have hSum (s : ℕ) : Integrable (fun x => ∑ r : ElementaryPattern l s, F r x)
        (jacobiLaw (N + 1) a b) := integrable_finsetSum _ (fun r _ => (hF r).1)
    have hsum : Integrable
        (fun x => (∑ r : ElementaryPattern l 1, F r x) + (∑ r : ElementaryPattern l (p + 1), F r x))
        (jacobiLaw (N + 1) a b) := (hSum 1).add (hSum (p + 1))
    have hbound : ∀ᵐ x ∂jacobiLaw (N + 1) a b, scaledJacobiElementary l x ^ q ≤
        (∑ r : ElementaryPattern l 1, F r x) + (∑ r : ElementaryPattern l (p + 1), F r x) := by
      filter_upwards [ae_jacobiLaw_strictMono_pos (N + 1) a b] with x hx
      let z (j : Fin (N + 1)) := (((N + 1 : ℕ) : ℝ) ^ 2 * x j)⁻¹
      have hx' (j : Fin (N + 1)) : 0 < ((N + 1 : ℕ) : ℝ) ^ 2 * x j :=
        mul_pos (by positivity) (hx.2 j)
      have hEq {s : ℕ} (r : ElementaryPattern l s) :
          F r x = ∑ e : Fin (elementaryPatternRank r) ↪ Fin (N + 1),
            ∏ j, jacobiReciprocalEnvelope q (z (e j)) := by
        unfold F Draft.finiteFactorialTest
        apply sum_congr rfl
        intro e _
        have he (j : Fin (elementaryPatternRank r)) :
            0 < ((((N + 1 : ℕ) : ℝ) ^ 2) • x) (e j) := hx' (e j)
        rw [dite_eq_left he]
        rfl
      simp_rw [hEq]
      exact finiteElementary_rpow_le_patterns l p hq hp z (fun j => inv_nonneg.mpr (hx' j).le)
    have hI : Integrable (fun x => scaledJacobiElementary l x ^ q) (jacobiLaw (N + 1) a b) := by
      refine hsum.mono' ((measurable_scaledJacobiElementary _ _).pow_const q).aestronglyMeasurable ?_
      filter_upwards [hbound, ae_jacobiLaw_strictMono_pos (N + 1) a b] with x hx hxp
      have hx₀ : 0 ≤ scaledJacobiElementary l x := by
        unfold scaledJacobiElementary finiteElementary
        exact sum_nonneg fun s _ => prod_nonneg fun j _ =>
          inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (hxp.2 j).le)
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hx₀ q)] using hx
    refine ⟨hI, (integral_mono_ae hI hsum hbound).trans ?_⟩
    rw [integral_add (hSum 1) (hSum (p + 1)),
      integral_finsetSum _ (fun r _ => (hF r).1),
      integral_finsetSum _ (fun r _ => (hF r).1)]
    exact (add_le_add (sum_le_sum fun r _ => (hF r).2) (sum_le_sum fun r _ => (hF r).2)).trans
      (le_max_right 1 (B 1 + B (p + 1)))

end SymplecticOrthogonal
