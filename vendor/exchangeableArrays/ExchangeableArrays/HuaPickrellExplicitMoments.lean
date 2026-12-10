import ExchangeableArrays.ApplicationConventions
import ExchangeableArrays.HuaPickrellCoefficientLaw
import ExchangeableArrays.ExplicitMomentLimits

/-! The explicit moment formula (10) on the checked Hua–Pickrell configuration. -/

open CauchyMoments Finset MeasureTheory
open scoped BigOperators ENNReal

namespace ExchangeableArrays

noncomputable section

theorem configurationNewton_integer_moments {k : ℕ} (n r : Fin k → ℕ)
    (hn : StrictAnti n) (hr : ∀ j, 0 < r j) (s : ℝ) (hs : 0 < s)
    (hR : ((∑ j, r j : ℕ) : ℝ) < 2*s+1) :
    let hp : -(1/2 : ℝ) < s := by linarith
    let L := ∑ j, r j * n j
    let ν := (JointMoments.huaPickrellConfiguration s hp).toMeasure
    (∀ N, Integrable (fun x => ∏ j, rowElementary x (n j) ^ r j)
        (generalizedCauchyEigenvalueMeasure s N (by linarith))) ∧
    Integrable (fun C => ∏ j, newtonY (configurationQ C) (n j) ^ r j) ν ∧
    (∫ C, ∏ j, newtonY (configurationQ C) (n j) ^ r j ∂ν) =
      (∏ j, ((n j).factorial : ℝ) ^ r j) / (L.factorial : ℝ) *
        ∑ N ∈ range (L+1), (-1 : ℝ)^N * (L.choose N : ℝ) *
          (∫ x, ∏ j, rowElementary x (n j) ^ r j ∂generalizedCauchyEigenvalueMeasure s N (by linarith)) := by
  intro hp L ν
  let μ := (huaPickrellMatrixLaw s hp).toMeasure
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (huaPickrellMatrixLaw s hp).toMeasure)
  have hdet (j : Fin k) (hj : 0 < n j) :
      MemLp (fun H => (corner (n j) H).det.re) (∑ j, (r j : ℝ≥0∞)) μ := by
    have hpos : 0 < (∑ j, r j : ℕ) := (hr j).trans_le
      (Finset.single_le_sum (fun i _ => Nat.zero_le (r i)) (mem_univ j))
    have h := memLp_huaPickrellMatrixLaw_corner_det s ((∑ j, r j : ℕ) : ℝ) hp
      (by exact_mod_cast hpos) hR (n j)
    rw [← Nat.cast_sum]
    simpa only [ENNReal.ofReal_natCast] using h
  obtain ⟨hm, he⟩ := integral_product_factorial_coefficientLimit_allow_zero
    (huaPickrellMatrixLaw_invariant s hp) n r hn hr hdet
  let d := univ.sup n
  let i (j : Fin k) : Fin (d+1) := ⟨n j, Nat.lt_succ_of_le (Finset.le_sup (mem_univ j))⟩
  let F (v : Fin (d+1) → ℝ) := ∏ j, v (i j) ^ r j
  have hF : Measurable F := by
    unfold F
    apply Finset.measurable_fun_prod
    intro j _
    fun_prop
  obtain ⟨hI, hE⟩ := configurationNewton_transport s hs d F hF
  refine ⟨fun N => integrable_elementaryProduct_generalizedCauchyEigenvalueMeasure s N (by linarith) n r hR,
    hI.mpr hm, hE.trans ?_⟩
  rw [he]
  simp_rw [integral_elementaryOfCorner_prod_pow_generalizedCauchy s hp]
  rfl

/-- The denominators in the finite moment formula remain nonzero throughout
the same strict exponent range after taking the finite linear combination. -/
theorem configurationNewton_integer_moments_rational {k : ℕ} (n r : Fin k → ℕ)
    (hn : StrictAnti n) (hr : ∀ j, 0 < r j) :
    ∃ P Q : Polynomial ℝ, ∀ (s : ℝ) (hs : 0 < s),
      ((∑ j, r j : ℕ) : ℝ) < 2*s+1 →
      Q.eval s ≠ 0 ∧
      (∫ C, ∏ j, newtonY (configurationQ C) (n j) ^ r j
        ∂(JointMoments.huaPickrellConfiguration s (by linarith)).toMeasure) =
        P.eval s / Q.eval s := by
  let L := ∑ j, r j * n j
  let A : ℝ := (∏ j, ((n j).factorial : ℝ) ^ r j) / (L.factorial : ℝ)
  let D (s : ℝ) := 0 < s ∧ ((∑ j, r j : ℕ) : ℝ) < 2*s+1
  let f (N : ℕ) (s : ℝ) : ℝ :=
    if hs : (-1/2 : ℝ) < s then
      ∫ x, ∏ j, rowElementary x (n j) ^ r j ∂generalizedCauchyEigenvalueMeasure s N hs
    else 0
  have hrank (N : ℕ) (_ : N ∈ range (L+1)) :
      ∃ P Q : Polynomial ℝ, ∀ s, D s →
        Q.eval s ≠ 0 ∧ f N s = P.eval s / Q.eval s := by
    obtain ⟨P, Q, h⟩ := generalizedCauchyElementaryProductExpectation_rational N n r
    refine ⟨P, Q, fun s hs => ?_⟩
    have hp : (-1/2 : ℝ) < s := by linarith [hs.1]
    simpa only [f, dite_eq_left hp] using h s hp hs.2
  obtain ⟨P, Q, h⟩ := exists_rational_finset_weightedSum (range (L+1))
    (fun N => (-1 : ℝ)^N * (L.choose N : ℝ)) f D hrank
  refine ⟨Polynomial.C A * P, Q, fun s hs hR => ?_⟩
  obtain ⟨hQ, hF⟩ := h s ⟨hs, hR⟩
  have hp : (-1/2 : ℝ) < s := by linarith
  refine ⟨hQ, ?_⟩
  rw [(configurationNewton_integer_moments n r hn hr s hs hR).2.2]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  simp_rw [f, dite_eq_left hp] at hF
  simp only [A, L, hF, mul_div_assoc]



 
theorem theorem1_5 : Proposal.Theorem1_5 := by
  intro k n r hk hn hr
  have hR1 : 1 ≤ ∑ j, r j := by
    let j : Fin k := ⟨0, hk⟩
    exact (hr j).trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le (r i)) (mem_univ j))
  have hR1' : (1 : ℝ) ≤ (∑ j, r j : ℕ) := by exact_mod_cast hR1
  constructor
  · intro s hBudget hs0
    have hs : 0 < s := by linarith
    have hp : (-1/2 : ℝ) < s := by linarith
    have hR : ((∑ j, r j : ℕ) : ℝ) < 2*s+1 := by linarith
    simpa only [Proposal.signedMoment, proposal_Y_eq_configurationNewton, Proposal.elementary,
      rowElementary, proposal_finiteLaw_eq_generalizedCauchy _ s hp] using
      configurationNewton_integer_moments n r hn hr s hs hR
  · obtain ⟨P, Q, h⟩ := configurationNewton_integer_moments_rational n r hn hr
    refine ⟨P, Q, fun s hBudget hs0 => ?_⟩
    have hs : 0 < s := by linarith
    have hR : ((∑ j, r j : ℕ) : ℝ) < 2*s+1 := by linarith
    simpa only [Proposal.signedMoment, proposal_Y_eq_configurationNewton] using h s hs hR

end

end ExchangeableArrays
