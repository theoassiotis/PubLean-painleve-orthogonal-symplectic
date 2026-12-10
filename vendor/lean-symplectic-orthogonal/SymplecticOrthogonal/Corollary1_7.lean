module

public import SymplecticOrthogonal.JacobiBesselLaplaceEndpoint

import SymplecticOrthogonal.Proposition2_5
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Corollary 1.7 from the four low-order finite Jacobi identities.
The rank normalization here is that of (75)–(76). -/

open Filter MeasureTheory
open scoped Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- A damped monomial in the first three scaled Jacobi power sums. -/
def jacobiLowOrderLaplaceMoment (N : ℕ) (a b t : ℝ) (r s u : ℕ) : ℝ :=
  ∫ x, Real.exp (-t * scaledJacobiPowerSum 1 x) *
    scaledJacobiPowerSum 1 x ^ r * (scaledJacobiPowerSum 2 x ^ s * scaledJacobiPowerSum 3 x ^ u)
    ∂jacobiLaw N a b

/-- A damped monomial in the first three Bessel power sums. -/
def besselLowOrderLaplaceMoment (ν : ProbabilityMeasure InverseWishart.Omega)
    (t : ℝ) (r s u : ℕ) : ℝ :=
  ∫ ω, Real.exp (-t * besselPowerSum 1 ω) *
    besselPowerSum 1 ω ^ r * (besselPowerSum 2 ω ^ s * besselPowerSum 3 ω ^ u) ∂ν.toMeasure

/-- The finite Jacobi recurrences needed for the two formulas in Corollary 1.7.
The first coordinate integration by parts has insertions `1`, `p₁`, and `p₂`.
The second uses the flux divided by the coordinate and has insertion `1`. -/
def JacobiLowOrderLaplaceRecurrences : Prop :=
  ∀ (N : ℕ) (a b t : ℝ), 0 < N → 0 < a → -1 < b → 0 < t →
    let J := jacobiLowOrderLaplaceMoment N a b t
    let c : ℝ := 1 + (a + b) / (N : ℝ)
    let v : ℝ := t / (N : ℝ) ^ 2 - a
    t * J 0 1 0 = c * J 0 0 0 + v * J 1 0 0 ∧
    t * J 0 0 1 = v * J 0 1 0 + (a + b) / (N : ℝ) ^ 2 * J 1 0 0 + J 2 0 0 ∧
    t * J 1 1 0 = (c - 1 / (N : ℝ) ^ 2) * J 1 0 0 + v * J 2 0 0 + J 0 1 0 ∧
    t * J 0 2 0 = (c - 2 / (N : ℝ) ^ 2) * J 0 1 0 + v * J 1 1 0 + 2 * J 0 0 1

private theorem tendsto_jacobiLowOrderLaplaceMoment {a b t : ℝ} (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    (ht : 0 < t) (r s u : ℕ) :
    Tendsto (fun N : ℕ => jacobiLowOrderLaplaceMoment N a b t r s u) atTop
      (𝓝 (besselLowOrderLaplaceMoment ν t r s u)) := by
  let n : Fin 2 → ℕ := Fin.cons s (fun _ : Fin 1 => u)
  have h := (tendsto_powerSumLaplaceIntegrand proposition2_5 ha hb hν n r ht).2.2
  simpa [powerSumLaplaceIntegrand, jacobiLowOrderLaplaceMoment, besselLowOrderLaplaceMoment,
    n, Fin.prod_univ_two] using h

private theorem tendsto_const_div_rank_sq (x : ℝ) :
    Tendsto (fun N : ℕ => x / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).pow 2
  simpa only [div_pow, one_pow, mul_one_div, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    using h.const_mul x

private theorem bessel_lowOrderLaplace_identities
    (hFinite : JacobiLowOrderLaplaceRecurrences)
    {a t : ℝ} (ha : 0 < a) {ν : ProbabilityMeasure InverseWishart.Omega}
    (hν : IsBesselLaw a ν) (ht : 0 < t) :
    let G := besselLowOrderLaplaceMoment ν t
    t * G 0 1 0 = G 0 0 0 - a * G 1 0 0 ∧
    t * G 0 0 1 = G 2 0 0 - a * G 0 1 0 ∧
    t * G 1 1 0 = G 1 0 0 - a * G 2 0 0 + G 0 1 0 ∧
    t * G 0 2 0 = G 0 1 0 - a * G 1 1 0 + 2 * G 0 0 1 := by
  let b : ℝ := 0
  let J (r s u N : ℕ) := jacobiLowOrderLaplaceMoment N a b t r s u
  let G := besselLowOrderLaplaceMoment ν t
  let c (N : ℕ) : ℝ := 1 + (a + b) / (N : ℝ)
  let v (N : ℕ) : ℝ := t / (N : ℝ) ^ 2 - a
  have hb : -1 < b := by norm_num [b]
  have hJ (r s u : ℕ) : Tendsto (J r s u) atTop (𝓝 (G r s u)) :=
    tendsto_jacobiLowOrderLaplaceMoment ha hb hν ht r s u
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (a + b)).const_add 1
  have hv : Tendsto v atTop (𝓝 (-a)) := by
    simpa only [zero_sub] using (tendsto_const_div_rank_sq t).sub_const a
  have h01 := ((hc.mul (hJ 0 0 0)).add (hv.mul (hJ 1 0 0)))
  have h001 := ((hv.mul (hJ 0 1 0)).add
    ((tendsto_const_div_rank_sq (a + b)).mul (hJ 1 0 0))).add (hJ 2 0 0)
  have h11 := ((((hc.sub (tendsto_const_div_rank_sq 1)).mul (hJ 1 0 0)).add
    (hv.mul (hJ 2 0 0))).add (hJ 0 1 0))
  have h02 := ((((hc.sub (tendsto_const_div_rank_sq 2)).mul (hJ 0 1 0)).add
    (hv.mul (hJ 1 1 0))).add ((hJ 0 0 1).const_mul 2))
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h01
  simp only [zero_mul, add_zero, neg_mul, neg_add_eq_sub] at h001
  simp only [sub_zero, one_mul, neg_mul, ← sub_eq_add_neg] at h11 h02
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq ((hJ 0 1 0).const_mul t) h01 ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (hFinite N a b t hN ha hb ht).1
  · refine tendsto_nhds_unique_of_eventuallyEq ((hJ 0 0 1).const_mul t) h001 ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (hFinite N a b t hN ha hb ht).2.1
  · refine tendsto_nhds_unique_of_eventuallyEq ((hJ 1 1 0).const_mul t) h11 ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (hFinite N a b t hN ha hb ht).2.2.1
  · refine tendsto_nhds_unique_of_eventuallyEq ((hJ 0 2 0).const_mul t) h02 ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (hFinite N a b t hN ha hb ht).2.2.2

private theorem besselLowOrderLaplaceMoment_000 (ν : ProbabilityMeasure InverseWishart.Omega)
    (t : ℝ) : besselLowOrderLaplaceMoment ν t 0 0 0 = besselLaplace ν t := by
  simp [besselLowOrderLaplaceMoment, besselLaplace]

private theorem deriv_besselLaplace_eq_lowOrder
    (ν : ProbabilityMeasure InverseWishart.Omega) {t : ℝ} (ht : 0 < t) :
    deriv (besselLaplace ν) t = -besselLowOrderLaplaceMoment ν t 1 0 0 := by
  simpa [iteratedDeriv_one, besselLowOrderLaplaceMoment] using iteratedDeriv_besselLaplace ν 1 ht

private theorem iteratedDeriv_two_besselLaplace_eq_lowOrder
    (ν : ProbabilityMeasure InverseWishart.Omega) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (besselLaplace ν) t = besselLowOrderLaplaceMoment ν t 2 0 0 := by
  simpa [besselLowOrderLaplaceMoment] using iteratedDeriv_besselLaplace ν 2 ht

private theorem besselMixed_oneSlot_eq_lowOrder (ν : ProbabilityMeasure InverseWishart.Omega)
    (t : ℝ) (s : ℕ) :
    besselMixed ν (fun _ : Fin 1 => s) t = besselLowOrderLaplaceMoment ν t 0 s 0 := by
  simp [besselMixed, besselMixedIntegrand, besselLowOrderLaplaceMoment]

/-- The four finite Jacobi formulas give the two explicit Bessel formulas,
including the combined right limits at zero. -/
theorem corollary1_7_of_jacobiLowOrderLaplaceRecurrences
    (hFinite : JacobiLowOrderLaplaceRecurrences) : Corollary1_7 := by
  intro a ν hν
  refine ⟨?_, ?_⟩
  · intro ha
    have ha₀ : 0 < a := by linarith
    have hw : (insertionWeight (fun _ : Fin 1 => 1) : ℝ) - 1 < a := by
      norm_num [insertionWeight, Fin.sum_univ_one]
      exact ha
    apply extendsFromPositive_of_continuousWithinAt _ (besselMixed_endpoint ha₀ hν _ hw).2
    intro t ht
    have h := (bessel_lowOrderLaplace_identities hFinite ha₀ hν ht).1
    rw [besselMixed_oneSlot_eq_lowOrder, deriv_besselLaplace_eq_lowOrder ν ht]
    apply (div_eq_iff ht.ne').mpr
    rw [besselLowOrderLaplaceMoment_000] at h
    linarith only [h]
  · intro ha
    have ha₀ : 0 < a := by linarith
    have hw : (insertionWeight (fun _ : Fin 1 => 2) : ℝ) - 1 < a := by
      norm_num [insertionWeight, Fin.sum_univ_one]
      exact ha
    apply extendsFromPositive_of_continuousWithinAt _ (besselMixed_endpoint ha₀ hν _ hw).2
    intro t ht
    obtain ⟨h2, h3, h12, h22⟩ := bessel_lowOrderLaplace_identities hFinite ha₀ hν ht
    rw [besselMixed_oneSlot_eq_lowOrder, deriv_besselLaplace_eq_lowOrder ν ht,
      iteratedDeriv_two_besselLaplace_eq_lowOrder ν ht]
    apply (div_eq_iff (pow_ne_zero 3 ht.ne')).mpr
    rw [← besselLowOrderLaplaceMoment_000]
    linear_combination -((t - 3 * a) * h2 + 2 * t * h3 - a * t * h12 + t ^ 2 * h22)

end SymplecticOrthogonal
