import JointMoments.FredholmFeatureCompression
import JointMoments.ExteriorFredholmSmallMarks

/-! Endpoint-null and mass-transfer inputs for the actual exterior
compression. The strict exterior used in the void mark and the complement
of the open inside interval differ only at two Lebesgue-null endpoints. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace JointMoments
noncomputable section

/-- The strict exterior and the complement of the open inside interval
are Lebesgue-a.e. equal, for every real radius. -/
theorem strictExterior_ae_compl_inside (R : ℝ) :
    {x : ℝ | R < |x|} =ᵐ[volume] {x : ℝ | |x| < R}ᶜ := by
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ R by simp [ae_iff],
    show ∀ᵐ x : ℝ ∂volume, x ≠ -R by simp [ae_iff]] with x hx hnx
  have habs : |x| ≠ R := by
    intro he
    have hR : 0 ≤ R := he ▸ abs_nonneg x
    rcases (abs_eq hR).mp he with he | he
    · exact hx he
    · exact hnx he
  apply propext
  change R < |x| ↔ ¬ |x| < R
  constructor
  · exact fun h => not_lt_of_ge h.le
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt h) habs.symm

/-- Integration and integrability can use either endpoint convention. -/
theorem integrableOn_strictExterior_iff_compl_inside {H : Type*}
    [NormedAddCommGroup H] (R : ℝ) (f : ℝ → H) :
    IntegrableOn f {x : ℝ | R < |x|} ↔ IntegrableOn f {x : ℝ | |x| < R}ᶜ := by
  unfold IntegrableOn
  rw [Measure.restrict_congr_set (strictExterior_ae_compl_inside R)]

theorem integral_strictExterior_eq_compl_inside {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (R : ℝ) (f : ℝ → H) :
    (∫ x in {x : ℝ | R < |x|}, f x) = ∫ x in {x : ℝ | |x| < R}ᶜ, f x := by
  rw [Measure.restrict_congr_set (strictExterior_ae_compl_inside R)]

/-- The finite-dimensional mark and the actual void mark agree pointwise;
this identity itself does not require the interior-support hypothesis. -/
theorem finiteExteriorMark_strictExterior_eq_exteriorVoidMark (R : ℝ) (q : ℝ → ℝ) :
    finiteExteriorMark {x : ℝ | R < |x|} q = exteriorVoidMark R q := by
  classical
  funext x
  simp only [finiteExteriorMark, exteriorVoidMark, mem_ofPred_eq]

/-- With an interior mark, the absolute void-marked diagonal splits into
the exterior diagonal and the absolute marked diagonal. -/
theorem exteriorVoidMark_abs_mul_eq_add (R : ℝ) (q D : ℝ → ℝ)
    (hqE : ∀ x : ℝ, R < |x| → q x = 0) :
    (fun x => |exteriorVoidMark R q x| * D x) =
      fun x => {y : ℝ | R < |y|}.indicator D x + |q x| * D x := by
  funext x
  by_cases hx : R < |x|
  · simp [exteriorVoidMark, hx, hqE x hx]
  · simp [exteriorVoidMark, hx]

/-- Combined absolute diagonal integrability and smallness supply each
separate mass and their exact sum bound. -/
theorem exteriorVoidMark_diagonal_split (R : ℝ) (q D : ℝ → ℝ)
    (hq : Measurable q) (hD : Measurable D) (hD₀ : ∀ x, 0 ≤ D x)
    (hqE : ∀ x : ℝ, R < |x| → q x = 0)
    (hi : Integrable (fun x => |exteriorVoidMark R q x| * D x))
    (hsmall : (∫ x, |exteriorVoidMark R q x| * D x) < 1) :
    IntegrableOn D {x : ℝ | R < |x|} ∧
      Integrable (fun x => |q x| * D x) ∧
      (∫ x in {x : ℝ | R < |x|}, D x) + (∫ x, |q x| * D x) < 1 := by
  let E := {x : ℝ | R < |x|}
  have hEm : MeasurableSet E := (isOpen_lt continuous_const continuous_abs).measurableSet
  have he := exteriorVoidMark_abs_mul_eq_add R q D hqE
  have hE₀ (x : ℝ) : 0 ≤ E.indicator D x := indicator_nonneg (fun x _ => hD₀ x) x
  have hq₀ (x : ℝ) : 0 ≤ |q x| * D x := mul_nonneg (abs_nonneg _) (hD₀ x)
  have hEI : Integrable (E.indicator D) := hi.mono' (hD.indicator hEm).aestronglyMeasurable (by
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (hE₀ x), congrFun he x]
    exact le_add_of_nonneg_right (hq₀ x))
  have hqI : Integrable (fun x => |q x| * D x) := hi.mono'
    ((continuous_abs.measurable.comp hq).mul hD).aestronglyMeasurable (by
      filter_upwards [] with x
      rw [Real.norm_of_nonneg (hq₀ x), congrFun he x]
      exact le_add_of_nonneg_left (hE₀ x))
  refine ⟨(integrable_indicator_iff hEm).mp hEI, hqI, ?_⟩
  rw [he, integral_add hEI hqI, integral_indicator hEm] at hsmall
  exact hsmall

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The strict exterior row covariance equals the actual P(1−Q)P
compression under the original row-pairing realization hypotheses. -/
theorem featureCovariance_strictExterior_eq_compression (R : ℝ)
    (P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (hP : IsStarProjection P) (r : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hr : StronglyMeasurable r) (hI : IntegrableOn (fun x => ‖r x‖ ^ 2) {x : ℝ | R < |x|})
    (hact : ∀ f : Lp ℝ 2 (volume : Measure ℝ), P f =ᵐ[volume] fun x => ⟪r x, f⟫_ℝ) :
    featureCovariance volume r ({x : ℝ | R < |x|}.indicator (fun _ => (1 : ℝ))) =
      P * (1 - huaPickrellInsideProjection R) * P := by
  let A := {x : ℝ | |x| < R}
  have hAm : MeasurableSet A := (isOpen_lt continuous_abs continuous_const).measurableSet
  have hIc : IntegrableOn (fun x => ‖r x‖ ^ 2) Aᶜ :=
    (integrableOn_strictExterior_iff_compl_inside R _).mp hI
  have hInd : Integrable (fun x => Aᶜ.indicator (fun _ => (1 : ℝ)) x * ‖r x‖ ^ 2) := by
    convert (integrable_indicator_iff hAm.compl).mpr hIc using 1
    funext x
    by_cases hx : x ∈ Aᶜ <;> simp [hx]
  change _ = P * (1 - indicatorOnL2 A hAm) * P
  rw [← featureCovariance_exterior_eq_compression A hAm P hP r hr hInd hact]
  unfold featureCovariance
  apply integral_congr_ae
  filter_upwards [indicator_ae_eq_of_ae_eq_set (f := fun _ => (1 : ℝ))
    (strictExterior_ae_compl_inside R)] with x hx
  rw [hx]


/-- The strict exterior covariance in the feature-compression API is
exactly P(1−Q)P under the supplied original row pairing. -/
theorem featureExteriorCovariance_eq_compression (R : ℝ)
    (P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (hP : IsStarProjection P) (r : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hr : StronglyMeasurable r) (hI : IntegrableOn (fun x => ‖r x‖ ^ 2) {x : ℝ | R < |x|})
    (hact : ∀ f : Lp ℝ 2 (volume : Measure ℝ), P f =ᵐ[volume] fun x => ⟪r x, f⟫_ℝ) :
    featureExteriorCovariance {x : ℝ | R < |x|} r =
      P * (1 - huaPickrellInsideProjection R) * P :=
  featureCovariance_strictExterior_eq_compression R P hP r hr hI hact

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- An actual diagonal envelope transfers the combined small-mark input
to the separate exterior and marked row-feature masses, with their sum. -/
theorem feature_masses_of_exteriorVoidMark_diagonal (R : ℝ) (q D : ℝ → ℝ)
    (hq : Measurable q) (hD : Measurable D) (hD₀ : ∀ x, 0 ≤ D x)
    (hqE : ∀ x : ℝ, R < |x| → q x = 0)
    (r : ℝ → H) (hr : StronglyMeasurable r)
    (hrow : ∀ᵐ x : ℝ ∂volume, ‖r x‖ ^ 2 ≤ D x)
    (hi : Integrable (fun x => |exteriorVoidMark R q x| * D x))
    (hsmall : (∫ x, |exteriorVoidMark R q x| * D x) < 1) :
    IntegrableOn (fun x => ‖r x‖ ^ 2) {x : ℝ | R < |x|} ∧
      Integrable (fun x => |q x| * ‖r x‖ ^ 2) ∧
      (∫ x in {x : ℝ | R < |x|}, ‖r x‖ ^ 2) +
        (∫ x, |q x| * ‖r x‖ ^ 2) < 1 := by
  obtain ⟨hEI, hqI, hsum⟩ := exteriorVoidMark_diagonal_split R q D hq hD hD₀ hqE hi hsmall
  have hmr : Measurable (fun x => ‖r x‖ ^ 2) :=
    ((continuous_norm.pow 2).comp_stronglyMeasurable hr).measurable
  have hrowE : ∀ᵐ x ∂(volume.restrict {x : ℝ | R < |x|}), ‖r x‖ ^ 2 ≤ D x :=
    Measure.restrict_le_self.absolutelyContinuous.ae_le hrow
  have hrI : IntegrableOn (fun x => ‖r x‖ ^ 2) {x : ℝ | R < |x|} :=
    hEI.mono' hmr.aestronglyMeasurable (hrowE.mono fun x hx => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hqrow : ∀ᵐ x : ℝ ∂volume, |q x| * ‖r x‖ ^ 2 ≤ |q x| * D x :=
    hrow.mono fun x hx => mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hqrI : Integrable (fun x => |q x| * ‖r x‖ ^ 2) :=
    hqI.mono' (((continuous_abs.measurable.comp hq).mul hmr).aestronglyMeasurable)
      (hqrow.mono fun x hx => by
        rwa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))])
  refine ⟨hrI, hqrI, ?_⟩
  exact (add_le_add (integral_mono_ae hrI hEI hrowE)
    (integral_mono_ae hqrI hqI hqrow)).trans_lt hsum

/-- Specialization to the actual Hua–Pickrell diagonal. The combined
absolute void-mark input supplies both separate diagonal masses. -/
theorem huaPickrell_exteriorVoidMark_diagonal_split {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (q : ℝ → ℝ) (hq : Measurable q)
    (hqE : ∀ x : ℝ, R < |x| → q x = 0)
    (hi : Integrable (fun x => |exteriorVoidMark R q x| * huaPickrellKernel s x x))
    (hsmall : (∫ x, |exteriorVoidMark R q x| * huaPickrellKernel s x x) < 1) :
    IntegrableOn (fun x => huaPickrellKernel s x x) {x : ℝ | R < |x|} ∧
      Integrable (fun x => |q x| * huaPickrellKernel s x x) ∧
      (∫ x in {x : ℝ | R < |x|}, huaPickrellKernel s x x) +
        (∫ x, |q x| * huaPickrellKernel s x x) < 1 := by
  apply exteriorVoidMark_diagonal_split R q (fun x => huaPickrellKernel s x x) hq
    ((measurable_huaPickrellKernel s).comp (measurable_id.prodMk measurable_id)) _ hqE hi hsmall
  intro x
  by_cases hx : x = 0
  · subst x
    simp [huaPickrellKernel_zero_left]
  · exact huaPickrellKernel_diagonal_nonneg s hs hx

/-- The annular small-test theorem supplies the separate actual diagonal
masses required by feature compression at one common interval of scales. -/
theorem exists_pos_exterior_compression_diagonal_inputs {s R ε : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hε : 0 < ε) (hεR : ε ≤ R)
    (htrace : (∫⁻ x in {x : ℝ | R < |x|},
      ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1)
    (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M)
    (hfs : ∀ x, ¬ (ε < |x| ∧ |x| ≤ R) → f x = 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      IntegrableOn (fun x => huaPickrellKernel s x x) {x : ℝ | R < |x|} ∧
      Integrable (fun x => |t * f x| * huaPickrellKernel s x x) ∧
      (∫ x in {x : ℝ | R < |x|}, huaPickrellKernel s x x) +
        (∫ x, |t * f x| * huaPickrellKernel s x x) < 1 := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_exteriorVoidMark_diagonal_lt_one
    hs hε hεR htrace f hf M hM hfs
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨hi, hb⟩ := hsmall t ht
  apply huaPickrell_exteriorVoidMark_diagonal_split hs (fun x => t * f x) (hf.const_mul t) _ hi hb
  intro x hx
  rw [hfs x (fun h => (not_le_of_gt hx) h.2), mul_zero]

end
end JointMoments
