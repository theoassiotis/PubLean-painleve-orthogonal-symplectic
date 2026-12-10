module

public import SineBetaBKT.FiniteFlowIBP
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Terminal solutions that translate for each parameter also translate on a
common full-measure event, under pathwise parameter continuity. This lets the
derivatives used in the Gaussian weights translate on the same event. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.GaussianIBP

open Filter MeasureTheory Set ProbabilityTheory WeightExpression SineBetaBKT.Fourier
open scoped ENNReal Topology

/-- Promote equality at each parameter to simultaneous equality on the
parameter line, using a countable dense subset. -/
theorem ae_flow_translation_of_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → Ω} (hτ : QuasiMeasurePreserving τ P P) (η : ℝ)
    {F : ℝ → Ω → ℝ} (hF : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (htrans : ∀ t : ℝ, (fun ω => F t (τ ω)) =ᵐ[P] F (t + η)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, F t (τ ω) = F (t + η) ω := by
  let u := TopologicalSpace.denseSeq ℝ
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq ℝ
  filter_upwards [hτ.ae hF, hF, ae_all_iff.mpr (fun k => htrans (u k))] with ω hleft hright hω
  have hr : Continuous (fun t => F (t + η) ω) := hright.comp (continuous_id.add continuous_const)
  have h := hu.equalizer hleft hr (funext fun k => hω k)
  exact fun t => congrFun h t

/-- All reciprocal jets of the terminal parameter derivative, at each sample. -/
noncomputable def phaseFlowJet {Ω : Type*} (F : ℝ → Ω → ℝ)
    (k : ℕ) (ell : ℝ) (ω : Ω) : ℝ :=
  reciprocalJet (fun j => iteratedDeriv (j + 1) (fun t => F t ω)) k ell

/-- The source integration-by-parts weight in the parameter family. -/
noncomputable def phaseFlowWeight {Ω : Type*} (Z : Ω → ℝ) (F : ℝ → Ω → ℝ)
    (j : ℕ) (ell : ℝ) (ω : Ω) : ℝ :=
  (sourceWeight j).eval (Z ω + ell) (fun k => phaseFlowJet F k ell ω)

def sourceRatioExpression (j : ℕ) : WeightExpression :=
  mul (sourceWeight j) (reciprocalDeriv 0)

/-- The weight divided by the terminal parameter derivative. -/
noncomputable def phaseFlowRatio {Ω : Type*} (Z : Ω → ℝ) (F : ℝ → Ω → ℝ)
    (j : ℕ) (ell : ℝ) (ω : Ω) : ℝ :=
  (sourceRatioExpression j).eval (Z ω + ell) (fun k => phaseFlowJet F k ell ω)

/-- Derivative of the source weight ratio, evaluated as the corresponding polynomial. -/
noncomputable def phaseFlowRatioDeriv {Ω : Type*} (Z : Ω → ℝ) (F : ℝ → Ω → ℝ)
    (j : ℕ) (ell : ℝ) (ω : Ω) : ℝ :=
  (sourceRatioExpression j).derivative.eval (Z ω + ell) (fun k => phaseFlowJet F k ell ω)

/-- The integrand on the left of the tilted weight comparison. -/
noncomputable def phaseFlowWeightedCharacter {Ω : Type*} (Z : Ω → ℝ) (F : ℝ → Ω → ℝ)
    (n : ℤ) (j : ℕ) (ell : ℝ) (ω : Ω) : ℂ :=
  phaseCharacter n (F ell ω) *
    (phaseFlowRatio Z F j ell ω : ℂ)

set_option backward.isDefEq.respectTransparency false in
theorem phaseFlowJet_translate {Ω : Type*} {F : ℝ → Ω → ℝ} {ω ω' : Ω} {η : ℝ}
    (h : ∀ t, F t ω' = F (t + η) ω) (j : ℕ) (t : ℝ) :
    phaseFlowJet F j t ω' = phaseFlowJet F j (t + η) ω := by
  have hjets (k : ℕ) :
      iteratedDeriv k (fun s => F s ω') = fun s => iteratedDeriv k (fun z => F z ω) (s + η) :=
    (congrArg (iteratedDeriv k) (funext h)).trans
      (iteratedDeriv_comp_add_const k (fun z : ℝ => F z ω) η)
  unfold phaseFlowJet reciprocalJet
  simp only [hjets]

/-- The Fourier character and its entire source weight ratio commute with a
sample-space shift that moves both the phase parameter and the endpoint. -/
theorem phaseFlowWeightedCharacter_translate
    {Ω : Type*} {F : ℝ → Ω → ℝ} {Z : Ω → ℝ} {ω ω' : Ω} {η : ℝ}
    (h : ∀ t, F t ω' = F (t + η) ω) (hZ : Z ω' = Z ω + η)
    (n : ℤ) (j : ℕ) (t : ℝ) :
    phaseFlowWeightedCharacter Z F n j t ω' =
      phaseFlowWeightedCharacter Z F n j (t + η) ω := by
  simp only [phaseFlowWeightedCharacter, phaseFlowRatio, h, hZ, phaseFlowJet_translate h]
  rw [add_right_comm (Z ω) η t, add_assoc]

/-- Change of measure for the exact weighted character. The canonical Brownian
translation supplies the endpoint shift and the density identity. Parameter
continuity is used only to select one full-measure event for all derivatives. -/
theorem phaseFlowWeightedCharacter_tilt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → Ω} (hτ : Measurable τ) (η : ℝ)
    {F : ℝ → Ω → ℝ} {Z : Ω → ℝ} (hZ : Measurable Z)
    (hMap : P.map τ = P.withDensity (fun ω => ENNReal.ofReal (gaussianTilt η (Z ω))))
    (hEnd : ∀ᵐ ω ∂P, Z (τ ω) = Z ω + η)
    (hF : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (htrans : ∀ t : ℝ, (fun ω => F t (τ ω)) =ᵐ[P] F (t + η)) (n : ℤ) (j : ℕ)
    (hG : AEStronglyMeasurable (phaseFlowWeightedCharacter Z F n j 0) P) :
    (∫ ω, phaseFlowWeightedCharacter Z F n j η ω ∂P) =
      tiltedExpectation P (phaseFlowWeightedCharacter Z F n j 0) Z η := by
  let G := phaseFlowWeightedCharacter Z F n j 0
  have hAC : P.map τ ≪ P := by rw [hMap]; exact withDensity_absolutelyContinuous _ _
  have hQ : QuasiMeasurePreserving τ P P := ⟨hτ, hAC⟩
  have he : (fun ω => G (τ ω)) =ᵐ[P] phaseFlowWeightedCharacter Z F n j η := by
    filter_upwards [ae_flow_translation_of_pointwise hQ η hF htrans, hEnd] with ω h hω
    simpa only [G, zero_add] using phaseFlowWeightedCharacter_translate h hω n j 0
  have hd : Measurable (fun ω => ENNReal.ofReal (gaussianTilt η (Z ω))) :=
    ((measurable_gaussianTilt η).comp hZ).ennreal_ofReal
  calc
    _ = ∫ ω, G (τ ω) ∂P := (integral_congr_ae he).symm
    _ = ∫ ω, G ω ∂P.map τ := (integral_map hτ.aemeasurable (hG.mono_ac hAC)).symm
    _ = tiltedExpectation P G Z η := by
      rw [hMap, integral_withDensity_eq_integral_toReal_smul hd
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) G]
      simp only [tiltedExpectation, tiltKernel, gaussianTilt, Real.exp_nonneg,
        ENNReal.toReal_ofReal, Complex.real_smul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun ω => mul_comm _ _)

theorem phaseFlowExpression_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {F : ℝ → Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hJet : ∀ k, UniformAbsMoments P
      (fun (t : Icc (-1 : ℝ) 1) ω => phaseFlowJet F k t.val ω))
    (e : WeightExpression) :
    UniformAbsMoments P
      (fun (t : Icc (-1 : ℝ) 1) ω => e.eval (Z ω + t.val) (fun k => phaseFlowJet F k t.val ω)) := by
  have hZ0 : UniformAbsMoments P (fun (_ : Icc (-1 : ℝ) 1) ω => Z ω) :=
    UniformAbsMoments.of_standardGaussian (fun _ => hZ)
  have hEl : UniformAbsMoments P (fun (t : Icc (-1 : ℝ) 1) (_ : Ω) => t.val) :=
    UniformAbsMoments.of_bounded (fun _ => aemeasurable_const) (by norm_num : (0 : ℝ) ≤ 1)
      (fun t _ => abs_le.mpr t.property)
  exact uniformAbsMoments_eval (hZ0.add hEl) hJet e

theorem phaseFlowWeightedCharacter_aestronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {F : ℝ → Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hF : AEStronglyMeasurable (F 0) P)
    (hJet : ∀ k, UniformAbsMoments P
      (fun (t : Icc (-1 : ℝ) 1) ω => phaseFlowJet F k t.val ω))
    (n : ℤ) (j : ℕ) :
    AEStronglyMeasurable (phaseFlowWeightedCharacter Z F n j 0) P := by
  have hi := phaseFlowExpression_moments hZ hJet (sourceRatioExpression j)
  have hr : AEStronglyMeasurable (phaseFlowRatio Z F j 0) P :=
    (hi.aemeasurable ⟨0, by norm_num⟩).aestronglyMeasurable
  exact ((continuous_phaseCharacter n).comp_aestronglyMeasurable hF).mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hr)

theorem hasDerivAt_phaseFlowExpression
    {Ω : Type*} {Z : Ω → ℝ} {F : ℝ → Ω → ℝ} {ω : Ω} {t : ℝ}
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s => F s ω))
    (hnz : deriv (fun s => F s ω) t ≠ 0) (e : WeightExpression) :
    HasDerivAt (fun s => e.eval (Z ω + s) (fun k => phaseFlowJet F k s ω))
      (e.derivative.eval (Z ω + t) (fun k => phaseFlowJet F k t ω)) t := by
  have hD k : HasDerivAt (iteratedDeriv (k + 1) (fun s => F s ω))
      (iteratedDeriv (k + 1 + 1) (fun s => F s ω) t) t := by
    have hk : (((k + 1 : ℕ) : WithTop ℕ∞)) < (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
      rw [← WithTop.coe_natCast]
      exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)
    have h := (hF.differentiable_iteratedDeriv (k + 1) hk t).hasDerivAt
    rwa [← iteratedDeriv_succ (n := k + 1)] at h
  have hL : iteratedDeriv (0 + 1) (fun s => F s ω) t ≠ 0 := by
    simpa only [Nat.zero_add, iteratedDeriv_one] using hnz
  exact hasDerivAt_eval (Z := Z ω) (fun k => hasDerivAt_reciprocalJet hL hD k) e

/-- The exact recursive identity of the finite terminal phase family. The
remaining analytic premises describe its smooth parameter version, reciprocal
jet moments, and local domination of the differentiated weight expression. -/
theorem phaseFlow_recursive_ibp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {F : ℝ → Ω → ℝ} (hZm : Measurable Z)
    (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hF : ∀ t, AEStronglyMeasurable (F t) P)
    (hSmooth : ∀ᵐ ω ∂P, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => F t ω) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, deriv (fun s => F s ω) t ≠ 0)
    (hJet : ∀ k, UniformAbsMoments P
      (fun (t : Icc (-1 : ℝ) 1) ω => phaseFlowJet F k t.val ω))
    (n : ℤ) (j : ℕ)
    (hDom : ∃ bound : Ω → ℝ, Integrable bound P ∧ ∀ᵐ ω ∂P, ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      ‖(Complex.I * (n : ℂ) * phaseCharacter n (F t ω)) * (phaseFlowWeight Z F j t ω : ℂ) +
        phaseCharacter n (F t ω) * (phaseFlowRatioDeriv Z F j t ω : ℂ)‖ ≤ bound ω)
    (hShift : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∫ ω, phaseFlowWeightedCharacter Z F n j t ω ∂P) =
        tiltedExpectation P (phaseFlowWeightedCharacter Z F n j 0) Z t) :
    (∫ ω, (Complex.I * (n : ℂ) * phaseCharacter n (F 0 ω)) * (phaseFlowWeight Z F j 0 ω : ℂ) ∂P) =
      ∫ ω, phaseCharacter n (F 0 ω) * (phaseFlowWeight Z F (j + 1) 0 ω : ℂ) ∂P := by
  let L := fun (t : ℝ) (ω : Ω) => deriv (fun s => F s ω) t
  let R := phaseFlowRatio Z F j
  let D := phaseFlowRatioDeriv Z F j
  let H := phaseFlowWeight Z F j
  let zeroParam : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hR := phaseFlowExpression_moments hZ hJet (sourceRatioExpression j)
  have hD := phaseFlowExpression_moments hZ hJet (sourceRatioExpression j).derivative
  have hH := phaseFlowExpression_moments hZ hJet (sourceWeight j)
  have hsub : Ioo (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1 : ℝ) 1 :=
    Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hRm t (ht : t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : AEStronglyMeasurable (R t) P :=
    (hR.aemeasurable ⟨t, Ioo_subset_Icc_self (hsub ht)⟩).aestronglyMeasurable
  obtain ⟨_, _, hR₂⟩ := hR.bound 2
  obtain ⟨_, _, hD₁⟩ := hD.bound 1
  obtain ⟨_, _, hH₁⟩ := hH.bound 1
  have hRi : Integrable (fun ω => |R 0 ω| ^ 2) P := (hR₂ zeroParam).1
  have hDi : Integrable (D 0) P := by
    apply (integrable_norm_iff (hD.aemeasurable zeroParam).aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs, pow_one] using (hD₁ zeroParam).1
  have hHi : Integrable (H 0) P := by
    apply (integrable_norm_iff (hH.aemeasurable zeroParam).aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs, pow_one] using (hH₁ zeroParam).1
  have hd : ∀ᵐ ω ∂P, ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt (fun s => F s ω) (L t ω) t ∧
      HasDerivAt (fun s => R s ω) (D t ω) t ∧ L t ω * R t ω = H t ω := by
    filter_upwards [hSmooth] with ω hω
    intro t ht
    have hnz := hω.2 t (hsub ht)
    refine ⟨(hω.1.differentiable (by norm_num) t).hasDerivAt,
      hasDerivAt_phaseFlowExpression hω.1 hnz (sourceRatioExpression j), ?_⟩
    simp only [L, R, H, phaseFlowRatio, sourceRatioExpression, eval, phaseFlowWeight,
      phaseFlowJet, reciprocalJet_zero, Nat.zero_add, iteratedDeriv_one]
    rw [mul_left_comm, mul_inv_cancel₀ hnz, mul_one]
  have hi := fourier_step_of_flow_differentiation hZm hZ F L R D H n hF hRm hRi hd hDom hShift hDi hHi
  rw [hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    simp [R, D, phaseFlowRatio, phaseFlowRatioDeriv, phaseFlowWeight, sourceWeight,
      sourceRatioExpression, eval, sub_eq_add_neg]

end SineBetaBKT.GaussianIBP
