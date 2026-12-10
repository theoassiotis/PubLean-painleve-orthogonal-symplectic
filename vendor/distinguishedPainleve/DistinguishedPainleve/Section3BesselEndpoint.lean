import DistinguishedPainleve.Section3BesselAnalytic
import CauchyMoments.InverseGammaIntegral
import OrbitalBeta.Foundations.DiagonalMoments
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The rank-one inverse-Gamma moment and the right endpoint assertions
in (94), (101), and (84) of arXiv:2009.04760v3. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace DistinguishedPainleve
noncomputable section

private theorem map_withDensity_comp {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {T : E → F} (hT : Measurable T) (hmap : μ.map T = ν)
    (w : F → ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity (w ∘ T)).map T = ν.withDensity w := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs]
  rw [← hmap, setLIntegral_map hs hw hT]
  rfl

private def inverseGammaRaw (ν : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun x => ENNReal.ofReal (x ^ (-ν - 2) * Real.exp (-2 / x)))

private theorem inverseLaguerre_one_map_eval (ν : ℝ) :
    (InverseWishart.inverseLaguerreEigenvalueLaw ν 1).map (fun x => x 0) =
      InverseWishart.normalize (inverseGammaRaw ν) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have he : Measurable e := e.measurable
  have hevol : (volume : Measure (Fin 1 → ℝ)).map e = volume := by
    simpa only [volume_pi] using (measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))).map_eq
  have hCh : InverseWishart.positiveChamber 1 = e ⁻¹' Ioi 0 := by
    ext x
    simp only [InverseWishart.positiveChamber, mem_ofPred_eq, mem_preimage, mem_Ioi]
    constructor
    · exact fun h => h.2 0
    · intro h
      refine ⟨fun i j hij => by simpa only [Subsingleton.elim i j] using le_refl (x j), fun i => ?_⟩
      simpa [e, Subsingleton.elim i (0 : Fin 1)] using h
  have hRestricted : ((volume : Measure (Fin 1 → ℝ)).restrict (InverseWishart.positiveChamber 1)).map e =
      volume.restrict (Ioi 0) := by
    rw [hCh, ← Measure.restrict_map he measurableSet_Ioi, hevol]
  have hWeight (x : Fin 1 → ℝ) :
      ENNReal.ofReal (InverseWishart.vandermonde x ^ 2 * ∏ i, InverseWishart.inverseLaguerreWeight ν 1 (x i)) =
        ENNReal.ofReal ((e x) ^ (-ν - 2) * Real.exp (-2 / e x)) := by
    have hPairs : InverseWishart.indexPairs 1 = ∅ := by
      ext p
      simp [InverseWishart.indexPairs, Subsingleton.elim p.1 p.2]
    simp [InverseWishart.vandermonde, hPairs, InverseWishart.inverseLaguerreWeight, e]
  have hRaw := map_withDensity_comp he hRestricted
    (fun x => ENNReal.ofReal (x ^ (-ν - 2) * Real.exp (-2 / x))) (by fun_prop)
  simp only [Function.comp_def] at hRaw
  simp_rw [← hWeight] at hRaw
  have hMass := congrArg (fun m : Measure ℝ => m univ) hRaw
  rw [Measure.map_apply he MeasurableSet.univ, preimage_univ] at hMass
  change (InverseWishart.normalize _).map e = InverseWishart.normalize _
  rw [InverseWishart.normalize, Measure.map_smul _ he.aemeasurable, hRaw, hMass]
  rfl

private theorem inverseGammaRaw_moment (ν : ℝ) (k : ℕ) (hk : (k : ℝ) < ν + 1) :
    Integrable (fun x : ℝ => x ^ k) (inverseGammaRaw ν) ∧
      (∫ x : ℝ, x ^ k ∂inverseGammaRaw ν) =
        (2 : ℝ) ^ (- (ν + 1 - k)) * Real.Gamma (ν + 1 - k) := by
  let w (x : ℝ) := x ^ (-ν - 2) * Real.exp (-2 / x)
  have hw : Measurable (fun x => ENNReal.ofReal (w x)) := by fun_prop
  have htop : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioi 0), ENNReal.ofReal (w x) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have heq : (fun x => (ENNReal.ofReal (w x)).toReal • x ^ k) =ᵐ[volume.restrict (Ioi 0)]
      (fun x : ℝ => x ^ (-(ν + 1 - k) - 1) * Real.exp (-2 / x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have hw₀ : 0 ≤ w x := by dsimp [w]; positivity
    rw [ENNReal.toReal_ofReal hw₀, smul_eq_mul]
    dsimp [w]
    rw [mul_right_comm, ← Real.rpow_natCast x k, ← Real.rpow_add hx']
    congr 2
    push_cast
    ring
  have hi := CauchyMoments.integrableOn_inverseGamma (ν + 1 - k) 2 (by linarith) (by norm_num)
  have hI : Integrable (fun x : ℝ => x ^ k) (inverseGammaRaw ν) := by
    rw [inverseGammaRaw, integrable_withDensity_iff_integrable_smul' hw htop]
    exact hi.congr heq.symm
  refine ⟨hI, ?_⟩
  rw [inverseGammaRaw, integral_withDensity_eq_integral_toReal_smul hw htop, integral_congr_ae heq]
  exact CauchyMoments.integral_inverseGamma (ν + 1 - k) 2 (by linarith) (by norm_num)

private theorem inverseGammaRaw_mass (ν : ℝ) (hν : -1 < ν) :
    inverseGammaRaw ν univ = ENNReal.ofReal ((2 : ℝ) ^ (-(ν + 1)) * Real.Gamma (ν + 1)) := by
  have hi := (inverseGammaRaw_moment ν 0 (by norm_num; linarith)).1
  have he := (inverseGammaRaw_moment ν 0 (by norm_num; linarith)).2
  simp only [pow_zero, Nat.cast_zero, sub_zero] at hi he
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => zero_le_one)]
  simp

/-- The exact normalized inverse-Gamma density (94) of a rank-one entry. -/
theorem inverseLaguerre_one_map_eq_inverseGammaDensity (ν : ℝ) (hν : -1 < ν) :
    (InverseWishart.inverseLaguerreEigenvalueLaw ν 1).map (fun x => x 0) =
      (volume.restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal ((2 : ℝ) ^ (ν + 1) / Real.Gamma (ν + 1) *
          x ^ (-ν - 2) * Real.exp (-2 / x))) := by
  have hC : 0 < (2 : ℝ) ^ (-(ν + 1)) * Real.Gamma (ν + 1) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hCinv : ((2 : ℝ) ^ (-(ν + 1)) * Real.Gamma (ν + 1))⁻¹ =
      (2 : ℝ) ^ (ν + 1) / Real.Gamma (ν + 1) := by
    rw [Real.rpow_neg (by norm_num), mul_inv, inv_inv, div_eq_mul_inv]
  rw [inverseLaguerre_one_map_eval, InverseWishart.normalize, inverseGammaRaw_mass ν hν]
  unfold inverseGammaRaw
  rw [← withDensity_smul _ (by fun_prop)]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_inv_of_pos hC, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le), hCinv, mul_assoc]

private theorem inverseGammaRaw_absRpow (ν p : ℝ) (hp : p < ν + 1) :
    Integrable (fun x : ℝ => |x| ^ p) (inverseGammaRaw ν) ∧
      (∫ x : ℝ, |x| ^ p ∂inverseGammaRaw ν) =
        (2 : ℝ) ^ (-(ν + 1 - p)) * Real.Gamma (ν + 1 - p) := by
  let w (x : ℝ) := x ^ (-ν - 2) * Real.exp (-2 / x)
  have hw : Measurable (fun x => ENNReal.ofReal (w x)) := by fun_prop
  have htop : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioi 0), ENNReal.ofReal (w x) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have heq : (fun x => (ENNReal.ofReal (w x)).toReal • |x| ^ p) =ᵐ[volume.restrict (Ioi 0)]
      (fun x : ℝ => x ^ (-(ν + 1 - p) - 1) * Real.exp (-2 / x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have hw₀ : 0 ≤ w x := by dsimp [w]; positivity
    rw [ENNReal.toReal_ofReal hw₀, smul_eq_mul, abs_of_pos hx']
    dsimp [w]
    rw [mul_right_comm, ← Real.rpow_add hx']
    congr 2
    ring
  have hi := CauchyMoments.integrableOn_inverseGamma (ν + 1 - p) 2 (by linarith) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [inverseGammaRaw, integrable_withDensity_iff_integrable_smul' hw htop]
    exact hi.congr heq.symm
  · rw [inverseGammaRaw, integral_withDensity_eq_integral_toReal_smul hw htop, integral_congr_ae heq]
    exact CauchyMoments.integral_inverseGamma (ν + 1 - p) 2 (by linarith) (by norm_num)

/-- The inverse-Gamma moment from (94), with the corrected Gamma quotient
in (97). The real exponent allows a strictly higher moment arbitrarily
close to the endpoint of its range. -/
theorem inverseLaguerre_one_absRpow_moment (ν p : ℝ) (hν : -1 < ν) (hp0 : 0 ≤ p) (hp : p < ν + 1) :
    Integrable (fun x : Fin 1 → ℝ => |x 0| ^ p) (InverseWishart.inverseLaguerreEigenvalueLaw ν 1) ∧
      (∫ x, |x 0| ^ p ∂InverseWishart.inverseLaguerreEigenvalueLaw ν 1) =
        (2 : ℝ) ^ p * Real.Gamma (ν + 1 - p) / Real.Gamma (ν + 1) := by
  have hi := inverseGammaRaw_absRpow ν p hp
  have hm := inverseGammaRaw_mass ν hν
  have hpos : 0 < (2 : ℝ) ^ (-(ν + 1)) * Real.Gamma (ν + 1) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by linarith))
  have hI : Integrable (fun x : ℝ => |x| ^ p) (InverseWishart.normalize (inverseGammaRaw ν)) :=
    hi.1.smul_measure (by rw [hm]; exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hpos))
  have hMap := inverseLaguerre_one_map_eval ν
  refine ⟨?_, ?_⟩
  · rw [← hMap] at hI
    exact hI.comp_measurable (measurable_pi_apply 0)
  · have hEqInt := integral_map (μ := InverseWishart.inverseLaguerreEigenvalueLaw ν 1)
      (φ := fun x : Fin 1 → ℝ => x 0) (f := fun x : ℝ => |x| ^ p)
      (measurable_pi_apply 0).aemeasurable ((Real.continuous_rpow_const hp0).comp continuous_abs).aestronglyMeasurable
    rw [← hEqInt, hMap, InverseWishart.normalize, integral_smul_measure, hm,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_eq_mul, hi.2]
    have hpow : (2 : ℝ) ^ (-(ν + 1 - p)) = (2 : ℝ) ^ (-(ν + 1)) * (2 : ℝ) ^ p := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [hpow]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(ν + 1))).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < ν + 1)).ne']

/-- The first moment of the actual rank-one inverse-Laguerre law (94). -/
theorem integrable_inverseLaguerre_one (ν : ℝ) (hν : 0 < ν) :
    Integrable (fun x : Fin 1 → ℝ => x 0) (InverseWishart.inverseLaguerreEigenvalueLaw ν 1) ∧
      (∫ x, x 0 ∂InverseWishart.inverseLaguerreEigenvalueLaw ν 1) = 2 / ν := by
  have hν' : -1 < ν := by linarith
  have hi := inverseGammaRaw_moment ν 1 (by norm_num; linarith)
  have hm₀ := inverseGammaRaw_mass ν hν'
  have hp₀ : 0 < (2 : ℝ) ^ (-(ν + 1)) * Real.Gamma (ν + 1) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by linarith))
  have hi' : Integrable (id : ℝ → ℝ) (inverseGammaRaw ν) := by
    change Integrable (fun x : ℝ => x) _
    simpa only [pow_one] using hi.1
  have hI : Integrable (id : ℝ → ℝ) (InverseWishart.normalize (inverseGammaRaw ν)) := by
    exact hi'.smul_measure (by rw [hm₀]; exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hp₀))
  have hMap := inverseLaguerre_one_map_eval ν
  refine ⟨?_, ?_⟩
  · rw [← hMap] at hI
    exact hI.comp_measurable (measurable_pi_apply 0)
  · have hm := inverseGammaRaw_mass ν hν'
    have hpos : 0 < (2 : ℝ) ^ (-(ν + 1)) * Real.Gamma (ν + 1) := by
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by linarith))
    have hEqInt := integral_map (μ := InverseWishart.inverseLaguerreEigenvalueLaw ν 1)
      (φ := fun x : Fin 1 → ℝ => x 0) (f := fun x : ℝ => x)
      (measurable_pi_apply 0).aemeasurable measurable_id.aestronglyMeasurable
    rw [← hEqInt,
      hMap, InverseWishart.normalize, integral_smul_measure, hm, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hpos.le]
    simp only [smul_eq_mul, id_eq, show (ν + 1 - (1 : ℕ) : ℝ) = ν by push_cast; ring] at hi
    rw [show (∫ x : ℝ, x ∂inverseGammaRaw ν) = (2 : ℝ) ^ (-ν) * Real.Gamma ν by simpa using hi.2,
      Real.Gamma_add_one hν.ne']
    have hp : (2 : ℝ) ^ (-(ν + 1)) = (2 : ℝ) ^ (-ν) / 2 := by
      rw [show -(ν + 1) = -ν - 1 by ring, Real.rpow_sub (by norm_num), Real.rpow_one]
    rw [hp]
    simp only [smul_eq_mul]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-ν)).ne',
      (Real.Gamma_pos_of_pos hν).ne']

private theorem positiveBoundaryLink_one_mean (a : ISDE.OmegaPlus) :
    (∫ x : ISDE.WFin 1, x.val 0 ∂ISDE.positiveBoundaryLink 0 a) = (ISDE.gamma a : ℝ) := by
  have hEval : Measurable (fun b : OrbitalBeta.Draft.Row 1 => b.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have he := congrArg (Measure.map (fun b : OrbitalBeta.Draft.Row 1 => b.val 0))
    (ISDE.map_positiveBoundaryLink 0 a)
  rw [Measure.map_map hEval ISDE.continuous_orbitalRow.measurable,
    ISDE.boundaryDACorner_bottom] at he
  have hInt := congrArg (fun ρ : Measure ℝ => ∫ x : ℝ, x ∂ρ) he
  rw [integral_map (μ := ISDE.positiveBoundaryLink 0 a)
    (φ := (fun b : OrbitalBeta.Draft.Row 1 => b.val 0) ∘ ISDE.orbitalRow) (f := fun x : ℝ => x)
    (hEval.comp ISDE.continuous_orbitalRow.measurable).aemeasurable
    measurable_id.aestronglyMeasurable,
    OrbitalBeta.Foundations.integral_id_finiteDiagonalLaw] at hInt
  exact hInt.trans (ISDE.orbitalPositive_gamma1 a)

/-- The native boundary trace inherits the inverse-Gamma rank-one mean.
This is the conditional-mean transfer behind (94) and (101). -/
theorem nativeBesselBoundary_integrable_gamma (ν : ℝ) (hν : 0 < ν) :
    let hν' : -1 < ν := by linarith
    let m := ISDE.nativeInverseLaguerrePositiveBoundary ⟨ν, hν'⟩
    Integrable (fun a => (ISDE.gamma a : ℝ)) m.toMeasure ∧
      (∫ a, (ISDE.gamma a : ℝ) ∂m.toMeasure) = 2 / ν := by
  dsimp only
  let η : OV.Ensembles.ILParameter := ⟨ν, by linarith⟩
  let m := ISDE.nativeInverseLaguerrePositiveBoundary η
  let K := ISDE.positiveBoundaryLink 0
  let g (x : ISDE.WFin 1) := x.val 0
  have hg : Measurable g := (measurable_pi_apply 0).comp measurable_subtype_coe
  have hMarg : K ∘ₘ m.toMeasure = (ISDE.nativeInverseLaguerrePositiveRow η 1).toMeasure := by
    rw [← ISDE.coe_coherentFiniteInitialLaw,
      ISDE.coherentFiniteInitialLaw_nativeInverseLaguerrePositiveBoundary]
  have hI : Integrable g (K ∘ₘ m.toMeasure) := by
    rw [hMarg]
    have hi := (integrable_inverseLaguerre_one ν hν).1
    rw [← ISDE.nativeInverseLaguerrePositiveRow_map_val_eq ν η.admissible 1] at hi
    exact hi.comp_measurable measurable_subtype_coe
  have hNorm (a : ISDE.OmegaPlus) : (∫ x, ‖g x‖ ∂K a) = (ISDE.gamma a : ℝ) := by
    rw [show (fun x : ISDE.WFin 1 => ‖g x‖) = g from funext fun x =>
      Real.norm_of_nonneg (x.property.2 0)]
    exact positiveBoundaryLink_one_mean a
  have hGammaI : Integrable (fun a => (ISDE.gamma a : ℝ)) m.toMeasure := by
    simpa only [hNorm] using Measure.integrable_integral_norm_of_integrable_comp hI
  have hInt : (∫ x, g x ∂K ∘ₘ m.toMeasure) = ∫ a, (ISDE.gamma a : ℝ) ∂m.toMeasure := by
    have he := ProbabilityTheory.Kernel.integral_comp
      (κ := Kernel.const Unit m.toMeasure) (η := K) (a := ()) (f := g) hI
    change (∫ x, g x ∂K ∘ₘ m.toMeasure) = ∫ a, ∫ x, g x ∂K a ∂m.toMeasure at he
    simpa only [g, K, positiveBoundaryLink_one_mean] using he
  refine ⟨hGammaI, ?_⟩
  rw [← hInt, hMarg]
  have he := congrArg (fun ρ : Measure (Fin 1 → ℝ) => ∫ x, x 0 ∂ρ)
    (ISDE.nativeInverseLaguerrePositiveRow_map_val_eq ν η.admissible 1)
  rw [integral_map (μ := (ISDE.nativeInverseLaguerrePositiveRow η 1).toMeasure)
    (φ := Subtype.val) (f := fun x : Fin 1 → ℝ => x 0)
    measurable_subtype_coe.aemeasurable (measurable_pi_apply 0).aestronglyMeasurable] at he
  exact he.trans (integrable_inverseLaguerre_one ν hν).2

open private orderedLaw_eq_besselBoundary from DistinguishedPainleve.Section3BesselLaw


 
theorem integrable_four_besselPointSum {ν : ℝ} (hν : 0 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ) :
    Integrable (fun ω => 4 * besselPointSum ω) μ.toMeasure ∧
      (∫ ω, 4 * besselPointSum ω ∂μ.toMeasure) = 1 / ν := by
  have hν' : -1 < ν := by linarith
  let m := ISDE.nativeInverseLaguerrePositiveBoundary ⟨ν, hν'⟩
  have hGamma := nativeBesselBoundary_integrable_gamma ν hν
  have hMassI : Integrable (fun x : ISDE.WPlus => ISDE.mass x / 2) (ISDE.particleLaw m).toMeasure := by
    rw [ISDE.particleLaw, ProbabilityMeasure.toMeasure_map,
      integrable_map_measure (ISDE.measurable_mass.div_const 2).aestronglyMeasurable
        ISDE.continuous_particles.measurable.aemeasurable]
    apply (hGamma.1.div_const 2).congr
    filter_upwards [ISDE.ae_exactMass_nativeInverseLaguerrePositiveBoundary ⟨ν, hν'⟩] with a ha
    exact congrArg (fun x : ℝ => x / 2) ha.symm
  rw [← orderedLaw_eq_besselBoundary hν' hμ] at hMassI
  have hI := hMassI.comp_measurable ISDE.measurable_inverseWishartOrderedRow
  have heq (ω : InverseWishart.Omega) :
      ISDE.mass (ISDE.inverseWishartOrderedRow ω) / 2 = 4 * besselPointSum ω := by
    unfold ISDE.mass ISDE.inverseWishartOrderedRow besselPointSum
    ring
  refine ⟨by simpa only [Function.comp_def, heq] using hI, ?_⟩
  rw [integral_four_besselPointSum_eq_besselBoundary hν' hμ (f := fun x : ℝ => x) measurable_id, integral_div, hGamma.2]
  ring

/-- A first integrable moment suffices for the right endpoint of the
scaled logarithmic derivative of a nonnegative Laplace transform. -/
theorem nonnegativeLaplace_scaledLogDerivative_endpoint {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (X : E → ℝ) (hX : Measurable X)
    (hX₀ : ∀ᵐ x ∂μ, 0 ≤ X x) (hXI : Integrable X μ) :
    let L (t : ℝ) := ∫ x, Real.exp (-t * X x) ∂μ
    let Q (t : ℝ) := t * derivWithin (fun u => Real.log (L u)) (Ici 0) t
    ContinuousWithinAt Q (Ici 0) 0 ∧ Q 0 = 0 ∧
      HasDerivWithinAt Q (-(∫ x, X x ∂μ)) (Ici 0) 0 := by
  dsimp only
  let L (t : ℝ) := ∫ x, Real.exp (-t * X x) ∂μ
  let D (t : ℝ) := ∫ x, -X x * Real.exp (-t * X x) ∂μ
  let Q (t : ℝ) := t * derivWithin (fun u => Real.log (L u)) (Ici 0) t
  have hL₀ : L 0 = 1 := by simp [L]
  have hD₀ : D 0 = -(∫ x, X x ∂μ) := by
    simp only [D, neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact integral_neg X
  have hExp (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂μ, Real.exp (-t * X x) ≤ 1 :=
    hX₀.mono fun x hx => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx)
  have hFmeas (t : ℝ) : AEStronglyMeasurable (fun x => Real.exp (-t * X x)) μ :=
    (Real.continuous_exp.measurable.comp (hX.const_mul (-t))).aestronglyMeasurable
  have hDmeas (t : ℝ) : AEStronglyMeasurable (fun x => -X x * Real.exp (-t * X x)) μ :=
    (hX.neg.mul (Real.continuous_exp.measurable.comp (hX.const_mul (-t)))).aestronglyMeasurable
  have hFint (t : ℝ) (ht : 0 ≤ t) : Integrable (fun x => Real.exp (-t * X x)) μ := by
    refine (integrable_const 1).mono' (hFmeas t) ?_
    exact (hExp t ht).mono fun x hx => by simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using hx
  have hBound (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂μ, ‖-X x * Real.exp (-t * X x)‖ ≤ X x := by
    filter_upwards [hX₀, hExp t ht] with x hx he
    rw [norm_mul, norm_neg, Real.norm_of_nonneg hx, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right hx he
  have hLc : ContinuousWithinAt L (Ici 0) 0 := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall hFmeas)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hExp t ht).mono fun x hx => by simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using hx
    · exact integrable_const 1
    · exact ae_of_all _ fun x => (show Continuous (fun t : ℝ => Real.exp (-t * X x)) by fun_prop).continuousWithinAt.tendsto
  have hDc : ContinuousWithinAt D (Ici 0) 0 := by
    apply tendsto_integral_filter_of_dominated_convergence X (Eventually.of_forall hDmeas)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hBound t ht
    · exact hXI
    · exact ae_of_all _ fun x =>
        (show Continuous (fun t : ℝ => -X x * Real.exp (-t * X x)) by fun_prop).continuousWithinAt.tendsto
  have hLp (t : ℝ) (ht : 0 ≤ t) : 0 < L t := integral_exp_pos (hFint t ht)
  have hLd (t : ℝ) (ht : 0 < t) : HasDerivAt L (D t) t := by
    have hb : ∀ᵐ x ∂μ, ∀ u ∈ Ioi (0 : ℝ), ‖-X x * Real.exp (-u * X x)‖ ≤ X x := by
      filter_upwards [hX₀] with x hx u hu
      rw [norm_mul, norm_neg, Real.norm_of_nonneg hx, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hu' : 0 < u := hu
      exact mul_le_of_le_one_right hx (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu'.le) hx))
    have hd : ∀ᵐ x ∂μ, ∀ u ∈ Ioi (0 : ℝ),
        HasDerivAt (fun v => Real.exp (-v * X x)) (-X x * Real.exp (-u * X x)) u := by
      filter_upwards [] with x u hu
      convert (((hasDerivAt_id u).neg.mul_const (X x)).exp) using 1 <;>
        simp only [Pi.neg_apply, id_eq, neg_mul, one_mul] <;> ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds ht)
      (Eventually.of_forall hFmeas) (hFint t ht.le) (hDmeas t) hb hXI hd).2
  have hQeq (t : ℝ) (ht : 0 ≤ t) : Q t = t * (D t / L t) := by
    rcases ht.eq_or_lt with rfl | ht
    · simp [Q]
    · dsimp only [Q]
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), ((hLd t ht).log (hLp t ht.le).ne').deriv]
  have hc : ContinuousWithinAt (fun t => D t / L t) (Ici 0) 0 :=
    hDc.div hLc (by rw [hL₀]; exact one_ne_zero)
  have hQc : ContinuousWithinAt Q (Ici 0) 0 := by
    apply (continuousWithinAt_id.mul hc).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hQeq t ht
    · simp [Q]
  refine ⟨hQc, by simp [Q], ?_⟩
  change HasDerivWithinAt Q (-(∫ x, X x ∂μ)) (Ici 0) 0
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  have ht : Tendsto (fun t => D t / L t) (𝓝[Ici (0 : ℝ) \ {0}] 0) (𝓝 (-(∫ x, X x ∂μ))) := by
    have h : Tendsto (fun t => D t / L t) (𝓝[Ici (0 : ℝ) \ {0}] 0) (𝓝 (D 0 / L 0)) :=
      hc.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) (by exact sdiff_subset))
    simpa only [hD₀, hL₀, div_one] using h
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : t ≠ 0 := by simpa using ht.2
  rw [slope_def_field, show Q 0 = 0 by simp [Q], hQeq t ht.1]
  field_simp [ht₀]
  ring

/-- Right endpoint data for the Bessel logarithmic derivative, with the
first moment exhibited explicitly. -/
theorem besselSigma_endpoint_of_integrable {ν : ℝ}
    (μ : ProbabilityMeasure InverseWishart.Omega)
    (hI : Integrable (fun ω => 4 * besselPointSum ω) μ.toMeasure) :
    ContinuousWithinAt (besselSigma ν μ) (Ici 0) 0 ∧
      besselSigma ν μ 0 = ν ^ 2 / 4 ∧
      HasDerivWithinAt (besselSigma ν μ) (-(∫ ω, 4 * besselPointSum ω ∂μ.toMeasure)) (Ici 0) 0 := by
  have hLaplace (t : ℝ) : besselLaplace μ t =
      ∫ ω, Real.exp (-t * (4 * besselPointSum ω)) ∂μ.toMeasure := by
    apply integral_congr_ae
    filter_upwards [] with ω
    congr 1
    ring
  have h := nonnegativeLaplace_scaledLogDerivative_endpoint μ.toMeasure
    (fun ω => 4 * besselPointSum ω) (measurable_besselPointSum.const_mul 4)
    (ae_of_all _ fun ω => mul_nonneg (by norm_num) (besselPointSum_nonneg ω)) hI
  dsimp only at h
  simp_rw [← hLaplace] at h
  unfold besselSigma
  exact ⟨continuousWithinAt_const.add h.1, by simp, h.2.2.const_add _⟩

/-- The endpoint value and right continuity in (84), with its first-moment threshold. -/
theorem besselSigma_continuousWithinAt_zero {ν : ℝ} (hν : 0 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ) :
    ContinuousWithinAt (besselSigma ν μ) (Ici 0) 0 ∧ besselSigma ν μ 0 = ν ^ 2 / 4 := by
  have h := besselSigma_endpoint_of_integrable (ν := ν) μ (integrable_four_besselPointSum hν hμ).1
  exact ⟨h.1, h.2.1⟩

 
theorem besselSigma_hasDerivWithinAt_zero {ν : ℝ} (hν : 1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ) :
    HasDerivWithinAt (besselSigma ν μ) (-1 / ν) (Ici 0) 0 := by
  have h := integrable_four_besselPointSum (show 0 < ν by linarith) hμ
  simpa only [h.2, neg_div] using (besselSigma_endpoint_of_integrable (ν := ν) μ h.1).2.2

end
end DistinguishedPainleve
