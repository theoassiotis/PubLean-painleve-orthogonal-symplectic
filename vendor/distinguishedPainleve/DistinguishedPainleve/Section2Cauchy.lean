import DistinguishedPainleve.Moments
import DistinguishedPainleve.Section2FiniteRepresentation
import DistinguishedPainleve.Section2Positivity
import CauchyMoments.QuadraticBeta
import Mathlib.Probability.Distributions.Cauchy

/-! The rank-independent Cauchy law and its complex absolute moments in
Theorem 1.4, equations (43), (44), and (59). -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DistinguishedPainleve

noncomputable section

/-- At zero tilt the Laguerre integral is the undeformed mass for every
positive rank. Reflection gives the characteristic function on all of `ℝ`. -/
theorem finitePhi_zero_parameter (n : ℕ) (t : ℝ) :
    JointMoments.normalizedTraceCharacteristic (n + 1) 0 t = (Real.exp (-|t| / 2) : ℂ) := by
  have hs := zeroParameter_admissible
  have hpos (u : ℝ) (hu : 0 ≤ u) :
      JointMoments.normalizedTraceCharacteristic (n + 1) 0 u = (Real.exp (-u / 2) : ℂ) := by
    rw [finiteIntegralRepresentation _ _ _ (Nat.succ_pos n) hs hu, laguerrePhi_ofReal_eq _ _ hu]
    have hI : (∫ y in positiveRows (n + 1),
        laguerreRealIntegrand (n + 1) 0 (u / ((n + 1 : ℕ) : ℝ)) y) =
        laguerreMassConstant (n + 1) 0 := by
      simpa only [laguerreRealIntegrand, Real.rpow_zero, one_mul] using
        integral_laguerreRealIntegrand_zero (Nat.succ_pos n) hs
    rw [hI, div_mul_cancel₀ _ (laguerreMassConstant_pos _ hs).ne']
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hpos t ht
  · rw [abs_of_nonpos ht, ← finitePhi_even 0 hs n t]
    exact hpos (-t) (neg_nonneg.mpr ht)

/-- Equation (36) specializes to the Cauchy characteristic function. -/
theorem phi_zero_parameter (t : ℝ) :
    phi 0 zeroParameter_admissible t = (Real.exp (-|t| / 2) : ℂ) := by
  have h := tendsto_finitePhi 0 zeroParameter_admissible t
  simp_rw [finitePhi_zero_parameter] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- At (s=0) every normalized finite trace law agrees with the limit. -/
theorem finiteTraceLaw_zero_parameter_eq_xLaw (n : ℕ) :
    (finiteTraceLaw 0 zeroParameter_admissible n).toMeasure = (xLaw 0 zeroParameter_admissible).toMeasure := by
  apply Measure.ext_of_charFun
  funext t
  have h₁ := congrFun (finiteTraceLaw_charFun 0 zeroParameter_admissible n) (2 * t)
  have h₂ := phi_eq_charFun 0 zeroParameter_admissible (2 * t)
  rw [show 2 * t / 2 = t by ring, finitePhi_zero_parameter] at h₁
  rw [show 2 * t / 2 = t by ring, phi_zero_parameter] at h₂
  exact h₁.symm.trans h₂

private theorem cauchyDensity_eq_pdf :
    cauchyDensity = ProbabilityTheory.cauchyPDFReal 0 1 := by
  funext x
  simp [cauchyDensity, ProbabilityTheory.cauchyPDFReal, add_comm, mul_comm]

/-- The density clause of Theorem 1.4. The exact rank-one Hua–Pickrell law
provides the Cauchy identification after characteristic uniqueness. -/
theorem xLaw_zero_hasDensity : HasDensity (xLaw 0 zeroParameter_admissible).toMeasure cauchyDensity := by
  have hnonneg (x : ℝ) : 0 ≤ cauchyDensity x := by unfold cauchyDensity; positivity
  refine ⟨by rw [cauchyDensity_eq_pdf]; fun_prop,
    by rw [cauchyDensity_eq_pdf]; exact ProbabilityTheory.integrable_cauchyPDFReal 0, hnonneg, ?_⟩
  rw [← finiteTraceLaw_zero_parameter_eq_xLaw 0, finiteTraceLaw_toMeasure]
  have htrace : (JointMoments.normalizedTrace (N := 1)) = fun x => x 0 := by
    funext x
    simp [JointMoments.normalizedTrace, JointMoments.traceSum]
  rw [htrace, JointMoments.map_huaPickrell_one_eq_pearsonIV,
    JointMoments.pearsonIV_eq_density 0 zeroParameter_admissible]
  congr 1
  funext x
  rw [cauchyDensity, zero_add, Real.Gamma_one, zero_add, Real.Gamma_one_half_eq,
    Real.mul_self_sqrt Real.pi_pos.le]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv, mul_comm]

private theorem integral_even_of_Ioi {f : ℝ → ℂ} (he : Function.Even f)
    (hI : IntegrableOn f (Ioi 0)) :
    Integrable f ∧ (∫ x, f x) = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hEven : (fun x => f (-x)) = f := funext he
  have hneg : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    change IntegrableOn (fun x => f (-x)) ((fun x : ℝ => -x) ⁻¹' Iic 0)
    rw [hEven, neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hI
  have hInt : Integrable f := by
    simpa only [Iic_union_Ioi, integrableOn_univ] using hneg.union hI
  refine ⟨hInt, ?_⟩
  calc
    _ = (∫ x in Iic 0, f x) + ∫ x in Ioi 0, f x := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hneg hI,
        Iic_union_Ioi, Measure.restrict_univ]
    _ = _ := by
      have h := integral_comp_neg_Iic 0 f
      rw [hEven, neg_zero] at h
      rw [h, two_mul]

/-- The complex absolute-moment clause in (19). The two strict strip
inequalities give the separate quadratic Beta integrability conditions. -/
theorem complexJointMoment_zero (h : ℂ) (hh : h ∈ momentStrip 0) :
    Integrable (fun x => absComplexPower x (2 * h)) (xLaw 0 zeroParameter_admissible).toMeasure ∧
      complexJointMoment 0 zeroParameter_admissible h = (2 : ℂ) ^ (-2 * h) / Complex.cos (Real.pi * h) := by
  let a : ℂ := h + 1 / 2
  have hstrip₁ : -(1 / 2 : ℝ) < h.re := hh.1
  have hstrip₂ : h.re < 1 / 2 := by simpa using hh.2
  have ha : 0 < a.re := by simp [a]; linarith
  have hb : 0 < (1 - a).re := by simp [a]; linarith
  let f (x : ℝ) : ℂ := (cauchyDensity x : ℂ) * absComplexPower x (2 * h)
  let g (x : ℝ) : ℂ := (x : ℂ) ^ (2 * a - 1) * (1 + (x : ℂ) ^ 2) ^ (-(1 : ℂ))
  have hf (x : ℝ) (hx : 0 < x) : f x = (Real.pi : ℂ)⁻¹ * g x := by
    unfold f g absComplexPower cauchyDensity
    rw [abs_of_pos hx, show 2 * a - 1 = 2 * h by dsimp [a]; ring, Complex.cpow_neg_one]
    push_cast
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hEven : Function.Even f := by
    intro x
    simp [f, cauchyDensity, absComplexPower]
  have hScaled : IntegrableOn (fun x => (Real.pi : ℂ)⁻¹ * g x) (Ioi 0) :=
    (CauchyMoments.integrableOn_quadraticBeta a 1 ha hb).const_mul _
  have hIpos : IntegrableOn f (Ioi 0) :=
    hScaled.congr_fun (fun x hx => (hf x hx).symm) measurableSet_Ioi
  obtain ⟨hint, hdouble⟩ := integral_even_of_Ioi hEven hIpos
  have hdens := xLaw_zero_hasDensity
  have hMs : Measurable (fun x => ENNReal.ofReal (cauchyDensity x)) := hdens.1.ennreal_ofReal
  have hTop : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (cauchyDensity x) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hcast (x : ℝ) :
      (ENNReal.ofReal (cauchyDensity x)).toReal • absComplexPower x (2 * h) = f x := by
    simp [f, ENNReal.toReal_ofReal (hdens.2.2.1 x), Complex.real_smul]
  have hIntLaw : Integrable (fun x => absComplexPower x (2 * h))
      (xLaw 0 zeroParameter_admissible).toMeasure := by
    rw [hdens.2.2.2, integrable_withDensity_iff_integrable_smul' hMs hTop]
    simpa only [hcast] using hint
  have hgamma := CauchyMoments.integral_quadraticBeta a 1 ha hb
  change (∫ x in Ioi (0 : ℝ), g x) = _ at hgamma
  have hreflect := Complex.Gamma_mul_Gamma_one_sub a
  have hsine : Complex.sin ((Real.pi : ℂ) * a) = Complex.cos (Real.pi * h) := by
    rw [show (Real.pi : ℂ) * a = (Real.pi : ℂ) * h + (Real.pi : ℂ) / 2 by dsimp [a]; ring,
      Complex.sin_add_pi_div_two]
  rw [hsine] at hreflect
  have hInt : (∫ x, absComplexPower x (2 * h) ∂(xLaw 0 zeroParameter_admissible).toMeasure) =
      (Complex.cos (Real.pi * h))⁻¹ := by
    rw [hdens.2.2.2, integral_withDensity_eq_integral_toReal_smul hMs hTop]
    simp only [hcast]
    rw [hdouble, setIntegral_congr_fun measurableSet_Ioi (fun x hx => hf x hx),
      integral_const_mul, hgamma, Complex.Gamma_one, hreflect]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    field_simp [hp]
  refine ⟨hIntLaw, ?_⟩
  simp [complexJointMoment, JointMoments.barnesConstant, hInt, div_eq_mul_inv, JointMoments.barnesG_one]

end

end DistinguishedPainleve
