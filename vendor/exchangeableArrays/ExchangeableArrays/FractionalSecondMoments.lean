import ExchangeableArrays.FractionalCosineIntegral
import ExchangeableArrays.FractionalMomentEndpoint
import ExchangeableArrays.FractionalMomentIntegralTest
import ExchangeableArrays.FractionalMomentUpperRange

/-! Corollary 1.13 as an identity of nonnegative integrals, with the exact
finiteness criterion in the printed parameter range. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ExchangeableArrays

noncomputable section

/-- The revised reciprocal constant agrees with the Gamma formula in (18)
throughout its regular parameter range. -/
theorem fractionalCosineConstant_inv_eq_printed (p : ℝ)
    (hp : 0 < p) (hp2 : p < 2) (hp1 : p ≠ 1) :
    (fractionalCosineConstant p)⁻¹ =
      (1/p) * Real.cos (Real.pi*p/2) * Real.Gamma (1-p) := by
  let a := Real.pi*p/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hap : a < Real.pi := by dsimp [a]; nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha hap
  have hcos : Real.cos a ≠ 0 := by
    rcases lt_or_gt_of_ne hp1 with h | h
    · apply ne_of_gt
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [ha, Real.pi_pos]
      · dsimp [a]
        nlinarith [Real.pi_pos]
    · have hb : Real.pi-a ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
        constructor
        · linarith [Real.pi_pos]
        · dsimp [a]
          nlinarith [Real.pi_pos]
      have h := Real.cos_pos_of_mem_Ioo hb
      rw [Real.cos_pi_sub] at h
      exact ne_of_lt (by linarith)
  have hC := (fractionalCosineConstant_pos hp hp2).ne'
  symm
  rw [← one_div]
  apply (eq_div_iff hC).mpr
  unfold fractionalCosineConstant
  rw [add_comm 1 p, Real.Gamma_add_one hp.ne']
  change 1 / p * Real.cos a * Real.Gamma (1-p) * (2 * (p * Real.Gamma p) * Real.sin a / Real.pi) = 1
  have hRef := Real.Gamma_mul_Gamma_one_sub p
  rw [show Real.pi*p = 2*a by dsimp [a]; ring, Real.sin_two_mul] at hRef
  field_simp [hsin.ne', hcos] at hRef
  field_simp [hp.ne', Real.pi_ne_zero]
  linear_combination hRef

/-- The fractional-moment formula holds for extended nonnegative integrals on
the full range, by the scaled cosine identity and Tonelli's theorem. -/
theorem corollary1_13_identity (s : ℕ) (hs : 2 ≤ s) (p : ℝ) (hp : 0 < p)
    (hp₂ : p < 2) :
    fractionalSecondPowerMoment s p =
      ENNReal.ofReal (fractionalCosineConstant p) * fractionalSecondPowerIntegral s p := by
  let c := fractionalCosineConstant p
  let μ := (Proposal.pointLaw (s : ℝ) (Nat.cast_nonneg s)).toMeasure
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let Q (C : JointMoments.Configuration) := Proposal.q 2 C ^ 2
  let K (C : JointMoments.Configuration) (t : ℝ) :=
    ENNReal.ofReal ((1-Real.cos (t*Proposal.q 1 C)) / t^(p+1)) * ENNReal.ofReal (Q C)
  have hν : SFinite ν := by infer_instance
  have hμ : SFinite μ := by infer_instance
  have hMeas : Measurable (Function.uncurry K) := by
    have hQ : Measurable Q := (measurable_proposal_q 2).pow_const 2
    have h₁ : Measurable (fun z : JointMoments.Configuration × ℝ => Proposal.q 1 z.1) :=
      (measurable_proposal_q 1).comp measurable_fst
    have h₂ : Measurable (fun z : JointMoments.Configuration × ℝ => Q z.1) :=
      hQ.comp measurable_fst
    exact ((measurable_fractionalCosineKernel p).comp
      (measurable_snd.prodMk h₁)).ennreal_ofReal.mul h₂.ennreal_ofReal
  have hInner (C : JointMoments.Configuration) :
      ENNReal.ofReal (|Proposal.q 1 C| ^ p * Q C) =
        ENNReal.ofReal c * ∫⁻ t, K C t ∂ν := by
    rw [ENNReal.ofReal_mul' (sq_nonneg _), lintegral_fractionalCosineKernel hp hp₂]
    change _ = ENNReal.ofReal c *
      ∫⁻ t, ENNReal.ofReal ((1-Real.cos (t*Proposal.q 1 C)) / t^(p+1)) * ENNReal.ofReal (Q C) ∂ν
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  have hOuter (t : ℝ) (ht : 0 < t) :
      (∫⁻ C, K C t ∂μ) = ENNReal.ofReal (fractionalMomentDifference s t / t^(p+1)) := by
    have hd : 0 < t^(p+1) := Real.rpow_pos_of_pos ht _
    rw [ENNReal.ofReal_div_of_pos hd, fractionalMomentDifference_eq_cosine_lintegral s hs ht.le,
      div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hd)))]
    apply lintegral_congr
    intro C
    dsimp only [K, Q]
    rw [ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_mul' (sq_nonneg _), div_eq_mul_inv]
    ring
  unfold fractionalSecondPowerMoment fractionalSecondPowerIntegral
  change (∫⁻ C, ENNReal.ofReal (|Proposal.q 1 C| ^ p * Q C) ∂μ) =
    ENNReal.ofReal c * ∫⁻ t, ENNReal.ofReal (fractionalMomentDifference s t / t^(p+1)) ∂ν
  simp_rw [hInner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hMeas.aemeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  exact hOuter t (mem_Ioi.mp ht)

/-- The positive, finite scalar factor preserves finiteness in the identity. -/
theorem fractionalSecondPowerMoment_lt_top_iff_integral_lt_top
    (s : ℕ) (hs : 2 ≤ s) (p : ℝ) (hp : 0 < p) (hp₂ : p < 2) :
    fractionalSecondPowerMoment s p < ⊤ ↔ fractionalSecondPowerIntegral s p < ⊤ := by
  rw [corollary1_13_identity s hs p hp hp₂]
  have hc : ENNReal.ofReal (fractionalCosineConstant p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (fractionalCosineConstant_pos hp hp₂)).ne'
  exact ⟨fun h => ENNReal.lt_top_of_mul_ne_top_right h.ne hc,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top⟩

/-- At parameter two the linear right endpoint is the exact integrability
threshold for the time integral. -/
theorem fractionalSecondPowerIntegral_two_lt_top_iff (p : ℝ) (hp : 0 < p) :
    fractionalSecondPowerIntegral 2 p < ⊤ ↔ p < 1 := by
  unfold fractionalSecondPowerIntegral
  exact lintegral_ofReal_div_rpow_lt_top_iff_of_tendsto_div
    (measurable_fractionalMomentDifference 2)
    (fun _ ht => fractionalMomentDifference_nonneg 2 (by decide) ht.le)
    ⟨2 * fractionalSecondPowerDensity 2 0,
      fun _ ht => fractionalMomentDifference_le 2 (by decide) ht.le⟩
    tendsto_fractionalMomentDifference_two_div (by norm_num) hp


 
theorem corollary1_13 (s : ℕ) (hs : 2 ≤ s) (p : ℝ) (hp : 0 < p) (hp₂ : p < 2) :
    fractionalSecondPowerMoment s p =
      ENNReal.ofReal (fractionalCosineConstant p) * fractionalSecondPowerIntegral s p ∧
    (fractionalSecondPowerMoment s p < ⊤ ↔ 3 ≤ s ∨ (s = 2 ∧ p < 1)) ∧
    (fractionalSecondPowerIntegral s p < ⊤ ↔ 3 ≤ s ∨ (s = 2 ∧ p < 1)) := by
  have hScale := fractionalSecondPowerMoment_lt_top_iff_integral_lt_top s hs p hp hp₂
  have hCases : s = 2 ∨ 3 ≤ s := by omega
  have hInt : fractionalSecondPowerIntegral s p < ⊤ ↔ 3 ≤ s ∨ (s = 2 ∧ p < 1) := by
    rcases hCases with rfl | hThree
    · simpa using fractionalSecondPowerIntegral_two_lt_top_iff p hp
    · have hMoment : fractionalSecondPowerMoment s p < ⊤ :=
        lintegral_fractionalSecondMoment_lt_top s hThree p hp hp₂
      simp [hThree, hScale.mp hMoment]
  exact ⟨corollary1_13_identity s hs p hp hp₂, hScale.trans hInt, hInt⟩

/-- On the divergent slice both sides of the nonnegative identity are infinite. -/
theorem fractionalSecondPowerMoment_two_eq_top (p : ℝ) (hp : 1 ≤ p) (hp₂ : p < 2) :
    fractionalSecondPowerMoment 2 p = ⊤ ∧ fractionalSecondPowerIntegral 2 p = ⊤ := by
  have h₁ : 0 < p := by linarith
  have hi : fractionalSecondPowerIntegral 2 p = ⊤ :=
    not_lt_top_iff.mp fun h => (not_lt_of_ge hp)
      ((fractionalSecondPowerIntegral_two_lt_top_iff p h₁).mp h)
  refine ⟨?_, hi⟩
  rw [corollary1_13_identity 2 (by decide) p h₁ hp₂, hi]
  exact ENNReal.mul_eq_top.mpr (Or.inl
    ⟨(ENNReal.ofReal_pos.mpr (fractionalCosineConstant_pos h₁ hp₂)).ne', rfl⟩)

/-- In the time integral the characteristic function can be instantiated with
the cancelled Bessel determinant of (19), by function equality before
differentiating. -/
theorem fractionalMomentOperator_eq_integer_besselSeries (s : ℕ) (hs : 0 < s) :
    fractionalMomentOperator (s : ℝ) (Proposal.limitPhi (s : ℝ) (Nat.cast_nonneg s)) =
      fractionalMomentOperator (s : ℝ) (fun t =>
        (((-1 : ℝ) ^ (s*(s-1)/2) * Real.exp (-|t|) /
          JointMoments.barnesConstant (s : ℝ)) *
        (Matrix.of (fun j k : Fin s => DistinguishedPainleve.modifiedBesselSeries
          (j.val+k.val+1) (2*|t|))).det : ℝ)) :=
  congrArg (fractionalMomentOperator (s : ℝ))
    (funext (proposal_limitPhi_integer_besselSeries s hs))

end
end ExchangeableArrays
