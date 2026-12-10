import DistinguishedPainleve.Section2Cauchy
import JointMoments.HaarAssembly

/-! The complex finite Haar moment in (58), transported by the actual rotated
Cayley law on the endpoint Hua–Pickrell ensemble. -/

open Filter MeasureTheory Set

namespace DistinguishedPainleve

noncomputable section

/-- The absolute value of the normalized Cayley resolvent trace on the unitary group. -/
def haarNormalizedAbsTrace (N : ℕ) (U : JointMoments.UnitaryMatrix N) : ℝ :=
  |(JointMoments.unitaryTraceResolvent U).trace.re| / (N : ℝ)

theorem measurable_haarNormalizedAbsTrace (N : ℕ) :
    Measurable (haarNormalizedAbsTrace N) := by
  have h (U : JointMoments.UnitaryMatrix N) :
      haarNormalizedAbsTrace N U =
        (2 / (N : ℝ)) * JointMoments.matrixJointObservable 0 (1 / 2) U := by
    unfold haarNormalizedAbsTrace JointMoments.matrixJointObservable
    norm_num [Real.rpow_neg_one, div_eq_mul_inv, mul_comm, mul_left_comm]
  rw [funext h]
  exact (measurable_const (a := 2 / (N : ℝ))).mul
    (JointMoments.measurable_matrixJointObservable N 0 (1 / 2))

private theorem hermitianCauchyBaseMeasure_eq_realMatrixDensityMeasure (n : ℕ) :
    CauchyMoments.hermitianCauchyBaseMeasure (n + 1) =
      JointMoments.realMatrixDensityMeasure (n + 1) 0 := by
  unfold CauchyMoments.hermitianCauchyBaseMeasure CauchyMoments.hermitianCauchyBaseDensity
    JointMoments.realMatrixDensityMeasure
  have h := JointMoments.matrixNormalizer_eq_printed_ofReal 0 (Nat.succ_pos n)
    zeroParameter_admissible
  rw [h, zero_add]

/-- Under normalized Haar, the rotated Cayley trace has the exact finite
endpoint trace law, expressed after the absolute value. -/
theorem map_haarNormalizedAbsTrace (n : ℕ) :
    (JointMoments.unitaryHaar (n + 1)).map (haarNormalizedAbsTrace (n + 1)) =
      (finiteTraceLaw 0 zeroParameter_admissible n).toMeasure.map (fun x : ℝ => |x|) := by
  let T := haarNormalizedAbsTrace (n + 1)
  let S := JointMoments.selfAdjointNormalizedTrace (n + 1)
  let R := JointMoments.negativeTranslate (N := n + 1)
  let C := CauchyMoments.hermitianCayley (N := n + 1)
  let ν := CauchyMoments.hermitianCauchyBaseMeasure (n + 1)
  let μ := JointMoments.unitaryHaar (n + 1)
  have hT : Measurable T := measurable_haarNormalizedAbsTrace _
  have hR : Measurable R := by unfold R JointMoments.negativeTranslate; fun_prop
  have hC : MeasurePreserving C ν μ :=
    CauchyMoments.measurePreserving_hermitianCayley_haar (n + 1) μ
  have hRC : μ = (ν.map C).map R := by
    rw [hC.map_eq]
    exact (JointMoments.map_unitaryHaar_negativeTranslate (n + 1)).symm
  have hTS : (T ∘ R) ∘ C = (fun x : ℝ => |x|) ∘ S := by
    funext H
    have htrace : JointMoments.unitaryTraceResolvent (R (C H)) = H.val :=
      JointMoments.negativeTranslateResolvent_cayley H
    simp only [Function.comp_apply, T, haarNormalizedAbsTrace, htrace, S,
      JointMoments.selfAdjointNormalizedTrace, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
  change μ.map T = _
  rw [hRC, Measure.map_map hT hR, Measure.map_map (hT.comp hR) hC.measurable, hTS,
    ← Measure.map_map continuous_abs.measurable
      (JointMoments.measurable_selfAdjointNormalizedTrace (n + 1))]
  change ((CauchyMoments.hermitianCauchyBaseMeasure (n + 1)).map
    (JointMoments.selfAdjointNormalizedTrace (n + 1))).map _ = _
  rw [hermitianCauchyBaseMeasure_eq_realMatrixDensityMeasure,
    JointMoments.map_realMatrixDensityMeasure_normalizedTrace 0 zeroParameter_admissible,
    finiteTraceLaw_toMeasure]

/-- On the regular Haar chart the characteristic derivative is the
characteristic value times one half of the Cayley trace. -/
private theorem deriv_unitaryModifiedCharacteristic_zero_eq_resolvent {N : ℕ}
    (U : JointMoments.UnitaryMatrix N)
    (hU : IsUnit (1 - (U : Matrix (Fin N) (Fin N) ℂ))) :
    deriv (JointMoments.unitaryModifiedCharacteristic U) 0 =
      JointMoments.unitaryModifiedCharacteristic U 0 *
        ((JointMoments.unitaryTraceResolvent U).trace.re / 2) := by
  have hsurj : Function.Surjective (JointMoments.negativeTranslate (N := N)) := by
    intro U
    refine ⟨(JointMoments.negativeIdentity N)⁻¹ * U, ?_⟩
    simp [JointMoments.negativeTranslate, ← mul_assoc]
  obtain ⟨V, rfl⟩ := hsurj U
  have hsine (i : Fin N) :
      Real.sin (JointMoments.principalAngle
        (JointMoments.unitaryEigenvalues (JointMoments.negativeTranslate V) i) / 2) ≠ 0 :=
    JointMoments.sin_principalAngle_half_ne_zero
      (JointMoments.unitaryEigenvalue_ne_one_of_regular _ hU i)
  have hTrace : (JointMoments.unitaryTraceResolvent
      (JointMoments.negativeTranslate V)).trace.re =
      (JointMoments.negativeTranslateResolvent V).trace.re := rfl
  rw [hTrace, JointMoments.trace_negativeTranslateResolvent_re_eq_neg_cotangent_sum V hU]
  exact JointMoments.deriv_modifiedCharacteristic_zero_eq_cotangent _ hsine

/-- The pointwise complex-power transport. The cancelled characteristic
value is nonzero on the chart. The trace factor can vanish. -/
theorem finiteJointIntegrand_zero_eq_haarNormalizedAbsTrace {N : ℕ}
    (hN : 0 < N) (h : ℂ) (U : JointMoments.UnitaryMatrix N)
    (hU : IsUnit (1 - (U : Matrix (Fin N) (Fin N) ℂ))) :
    finiteJointIntegrand 0 h U =
      ((N : ℂ) ^ (2 * h) * (2 : ℂ) ^ (-2 * h)) *
        absComplexPower (haarNormalizedAbsTrace N U) (2 * h) := by
  let w : ℝ := JointMoments.unitaryModifiedCharacteristic U 0
  let T : ℝ := (JointMoments.unitaryTraceResolvent U).trace.re
  let p : ℂ := 2 * h
  have hw : 0 < |w| := by
    rw [show w = JointMoments.unitaryModifiedCharacteristic U 0 from rfl,
      JointMoments.unitaryModifiedCharacteristic_abs_eq_det_sub]
    exact norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
  have hwC : ((|w| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hTrace : 0 ≤ haarNormalizedAbsTrace N U := div_nonneg (abs_nonneg _) hNreal.le
  have hscale : |T| / 2 = ((N : ℝ) / 2) * haarNormalizedAbsTrace N U := by
    change |T| / 2 = ((N : ℝ) / 2) * (|T| / (N : ℝ))
    field_simp [hNreal.ne']
  unfold finiteJointIntegrand
  rw [deriv_unitaryModifiedCharacteristic_zero_eq_resolvent U hU]
  change absComplexPower w (2 * (0 : ℂ) - p) * absComplexPower (w * (T / 2)) p =
    ((N : ℂ) ^ p * (2 : ℂ) ^ (-2 * h)) *
      absComplexPower (haarNormalizedAbsTrace N U) p
  unfold absComplexPower
  rw [mul_zero, zero_sub, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (abs_nonneg _)
      (div_nonneg (abs_nonneg _) (by norm_num)), ← mul_assoc, ← Complex.cpow_add _ _ hwC,
    neg_add_cancel, Complex.cpow_zero, one_mul, hscale, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (div_nonneg hNreal.le (by norm_num)) hTrace,
    Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hNreal.le (by norm_num : (0 : ℝ) ≤ 2),
    Complex.ofReal_natCast, Complex.ofReal_ofNat, div_eq_mul_inv, ← Complex.cpow_neg]
  rw [show -p = -2 * h by dsimp [p]; ring, abs_of_nonneg hTrace]

/-- The finite complex Haar identity in (58), including Haar integrability.
Here the index `n` represents the rank `n + 1`. -/
theorem finiteJointMoment_zero_eq_normalizedTraceMoment (n : ℕ)
    (h : ℂ) (hh : h ∈ momentStrip 0) :
    Integrable (finiteJointIntegrand 0 h) (JointMoments.unitaryHaar (n + 1)) ∧
      finiteJointMoment (n + 1) 0 h / ((n + 1 : ℕ) : ℂ) ^ (2 * h) =
        (2 : ℂ) ^ (-2 * h) *
          ∫ x, absComplexPower x (2 * h) ∂(finiteTraceLaw 0 zeroParameter_admissible n).toMeasure := by
  let μ := JointMoments.unitaryHaar (n + 1)
  let ν := (finiteTraceLaw 0 zeroParameter_admissible n).toMeasure
  let g : ℝ → ℂ := fun x => absComplexPower x (2 * h)
  let T := haarNormalizedAbsTrace (n + 1)
  let k : ℂ := ((n + 1 : ℕ) : ℂ) ^ (2 * h) * (2 : ℂ) ^ (-2 * h)
  have hg : Measurable g := by unfold g absComplexPower; fun_prop
  have hT : Measurable T := measurable_haarNormalizedAbsTrace _
  have hMap : μ.map T = ν.map (fun x : ℝ => |x|) := map_haarNormalizedAbsTrace n
  have hAbs : (fun x : ℝ => g |x|) = g := by funext x; simp [g, absComplexPower]
  have hν : Integrable g ν := by
    unfold ν
    rw [finiteTraceLaw_zero_parameter_eq_xLaw]
    exact (complexJointMoment_zero h hh).1
  have hTg : Integrable (g ∘ T) μ := by
    rw [← integrable_map_measure (g := g) hg.aestronglyMeasurable hT.aemeasurable, hMap,
      integrable_map_measure hg.aestronglyMeasurable continuous_abs.measurable.aemeasurable]
    simpa only [Function.comp_def, hAbs] using hν
  have hEq : finiteJointIntegrand (N := n + 1) 0 h =ᵐ[μ] fun U => k * g (T U) :=
    (JointMoments.ae_isUnit_one_sub (n + 1)).mono fun U hU =>
      finiteJointIntegrand_zero_eq_haarNormalizedAbsTrace (Nat.succ_pos n) h U hU
  have hInt : (∫ U, g (T U) ∂μ) = ∫ x, g x ∂ν := by
    rw [← integral_map hT.aemeasurable hg.aestronglyMeasurable, hMap,
      integral_map continuous_abs.measurable.aemeasurable hg.aestronglyMeasurable, hAbs]
  refine ⟨(hTg.const_mul k).congr hEq.symm, ?_⟩
  have hNpow : ((((n + 1 : ℕ) : ℂ) ^ (2 * h)) : ℂ) ≠ 0 := by
    intro hzero
    have hzero' := (Complex.cpow_eq_zero_iff _ _).mp hzero
    exact (by exact_mod_cast (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℂ) ≠ 0) hzero'.1
  rw [finiteJointMoment, integral_congr_ae hEq, integral_const_mul, hInt]
  change k * (∫ x, g x ∂ν) / ((n + 1 : ℕ) : ℂ) ^ (2 * h) =
    (2 : ℂ) ^ (-2 * h) * ∫ x, g x ∂ν
  unfold k
  field_simp

/-- At zero tilt the exact finite normalized trace law is already the law of
`X(0)`. Equation (58) therefore gives the same moment at every positive rank. -/
theorem finiteJointMoment_zero_eq_complexJointMoment (N : ℕ) (hN : 0 < N)
    (h : ℂ) (hh : h ∈ momentStrip 0) :
    Integrable (finiteJointIntegrand (N := N) 0 h) (JointMoments.unitaryHaar N) ∧
      finiteJointMoment N 0 h / (N : ℂ) ^ (2 * h) =
        complexJointMoment 0 zeroParameter_admissible h := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨hI, hM⟩ := finiteJointMoment_zero_eq_normalizedTraceMoment n h hh
  refine ⟨hI, ?_⟩
  rw [finiteTraceLaw_zero_parameter_eq_xLaw] at hM
  simpa only [complexJointMoment, JointMoments.barnesConstant, mul_zero, zero_add,
    JointMoments.barnesG_one, one_pow, div_one, Complex.ofReal_one, one_mul] using hM

/-- Theorem 1.4 with the density, complex limiting moment, and every
positive-rank complex Haar equality. -/
theorem theorem1_4 : Theorem1_4 := by
  refine ⟨xLaw_zero_hasDensity, fun h hh => ?_⟩
  exact ⟨(complexJointMoment_zero h hh).1, (complexJointMoment_zero h hh).2,
    fun N hN => finiteJointMoment_zero_eq_complexJointMoment N hN h hh⟩

end

end DistinguishedPainleve
