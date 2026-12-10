import SymplecticOrthogonal.LaguerreSmallMoments
import SymplecticOrthogonal.LaguerreMomentPortfolio

/-! The five Bessel moments needed in Corollary 1.8, evaluated by applying
Proposition 1.4 to its finite differences of rank at most four. -/

open MeasureTheory InverseWishart
open scoped BigOperators

namespace SymplecticOrthogonal

noncomputable section

private theorem icc_one_two : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
private theorem icc_two_three : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
private theorem icc_two_four : Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) := by decide

/-- The first elementary moment at the quarter scale. -/
theorem bessel_elementaryMoment_one {a : ℝ} {ν : ProbabilityMeasure Omega}
    (ha : 1 < a) (hν : IsBesselLaw a ν) : Integrable (besselElementary 1) ν.toMeasure ∧
      (∫ ω, besselElementary 1 ω ∂ν.toMeasure) = 1 / a := by
  obtain ⟨hi, _, he⟩ := proposition1_4 0 a ![1] ν (by linarith) hν (by decide) (by
    norm_num [Fin.sum_univ_one]
    linarith)
  refine ⟨?_, ?_⟩
  · unfold besselElementaryMoment at hi
    simpa [Fin.prod_univ_succ] using hi
  · simpa [besselElementaryMoment, elementaryMoment, elementaryWeight, Fin.prod_univ_one,
      Fin.sum_univ_one, integral_laguerre_rankOne_e1 ha] using he

/-- The second elementary moment at the quarter scale. -/
theorem bessel_elementaryMoment_two {a : ℝ} {ν : ProbabilityMeasure Omega}
    (ha : 1 < a) (hν : IsBesselLaw a ν) : Integrable (besselElementary 2) ν.toMeasure ∧
      (∫ ω, besselElementary 2 ω ∂ν.toMeasure) = 1 / (2 * a * (a + 1)) := by
  obtain ⟨hi, _, he⟩ := proposition1_4 1 a ![0, 1] ν (by linarith) hν (by decide) (by
    norm_num [Fin.sum_univ_succ]
    linarith)
  refine ⟨?_, ?_⟩
  · unfold besselElementaryMoment at hi
    simpa [Fin.prod_univ_succ] using hi
  · norm_num [besselElementaryMoment, elementaryMoment, elementaryWeight, Fin.prod_univ_succ,
      Fin.sum_univ_succ, integral_laguerre_rankTwo_e2 ha] at he
    rw [he]
    field_simp (disch := first | positivity | linarith)

/-- The square of the first elementary statistic has finite expectation when `a > 1`. -/
theorem bessel_elementaryMoment_one_sq {a : ℝ} {ν : ProbabilityMeasure Omega}
    (ha : 1 < a) (hν : IsBesselLaw a ν) :
    Integrable (fun ω => besselElementary 1 ω ^ 2) ν.toMeasure ∧
      (∫ ω, besselElementary 1 ω ^ 2 ∂ν.toMeasure) = 1 / (a ^ 2 - 1) := by
  obtain ⟨hi, _, he⟩ := proposition1_4 0 a ![2] ν (by linarith) hν (by decide) (by
    norm_num [Fin.sum_univ_one]
    linarith)
  refine ⟨?_, ?_⟩
  · unfold besselElementaryMoment at hi
    simpa [Fin.prod_univ_succ] using hi
  · norm_num [besselElementaryMoment, elementaryMoment, elementaryWeight, Fin.prod_univ_one,
      Fin.sum_univ_one, icc_one_two, Nat.choose, integral_laguerre_rankOne_e1_sq ha,
      integral_laguerre_rankTwo_e1_sq ha] at he
    rw [he]
    have hn : 0 < a - 1 := sub_pos.mpr ha
    rw [show a ^ 2 - 1 = (a - 1) * (a + 1) by ring]
    field_simp (disch := first | positivity | linarith)
    ring

/-- The mixed first and second elementary moment. -/
theorem bessel_elementaryMoment_one_mul_two {a : ℝ} {ν : ProbabilityMeasure Omega}
    (ha : 1 < a) (hν : IsBesselLaw a ν) :
    Integrable (fun ω => besselElementary 1 ω * besselElementary 2 ω) ν.toMeasure ∧
      (∫ ω, besselElementary 1 ω * besselElementary 2 ω ∂ν.toMeasure) =
        1 / (2 * (a - 1) * a * (a + 2)) := by
  obtain ⟨hi, _, he⟩ := proposition1_4 1 a ![1, 1] ν (by linarith) hν (by decide) (by
    norm_num [Fin.sum_univ_succ]
    linarith)
  refine ⟨?_, ?_⟩
  · unfold besselElementaryMoment at hi
    simpa [Fin.prod_univ_succ] using hi
  · norm_num [besselElementaryMoment, elementaryMoment, elementaryWeight, Fin.prod_univ_succ,
      Fin.sum_univ_succ, icc_two_three, Nat.choose, integral_laguerre_rankTwo_e1_mul_e2 ha,
      integral_laguerre_rankThree_e1_mul_e2 ha] at he
    rw [he]
    have hn : 0 < a - 1 := sub_pos.mpr ha
    field_simp (disch := first | positivity | linarith)
    ring

/-- The square of the second elementary statistic has finite expectation when `a > 1`. -/
theorem bessel_elementaryMoment_two_sq {a : ℝ} {ν : ProbabilityMeasure Omega}
    (ha : 1 < a) (hν : IsBesselLaw a ν) :
    Integrable (fun ω => besselElementary 2 ω ^ 2) ν.toMeasure ∧
      (∫ ω, besselElementary 2 ω ^ 2 ∂ν.toMeasure) =
        1 / (4 * a ^ 2 * (a - 1) * (a + 3)) := by
  obtain ⟨hi, _, he⟩ := proposition1_4 1 a ![0, 2] ν (by linarith) hν (by decide) (by
    norm_num [Fin.sum_univ_succ]
    linarith)
  refine ⟨?_, ?_⟩
  · unfold besselElementaryMoment at hi
    simpa [Fin.prod_univ_succ] using hi
  · norm_num [besselElementaryMoment, elementaryMoment, elementaryWeight, Fin.prod_univ_succ,
      Fin.sum_univ_succ, icc_two_four, Nat.choose, integral_laguerre_rankTwo_e2_sq ha,
      integral_laguerre_rankThree_e2_sq ha, integral_laguerre_rankFour_e2_sq ha] at he
    rw [he]
    have hn : 0 < a - 1 := sub_pos.mpr ha
    field_simp (disch := first | positivity | linarith)
    ring

end
end SymplecticOrthogonal
