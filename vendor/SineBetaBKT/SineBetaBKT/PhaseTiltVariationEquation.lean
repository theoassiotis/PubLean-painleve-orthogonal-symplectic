module

public import SineBetaBKT.PhaseJacobianEquation
public import SineBetaBKT.PhaseVariation
public import MatrixBougerol.ContinuousFiniteDriverItoProduct

/-! The genuine inhomogeneous tilt-variation equation for the integrating-factor
candidate. Identification with a tilt derivative of the phase is separate. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SineBetaBKT.PhaseJacobian
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal SineBetaPhaseFinite
open MatrixBougerol.ContinuousFiniteDriverItoProduct MatrixBougerol.LocalFiniteDriverItoSums
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell : ℝ)

/-- The finite-variation source divided by the positive Jacobian candidate. -/
def tiltIntegrand (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Real.cos (α t ω) - 1) / candidate B hB ℱ hBa hind α ha hc a ell (t : ℝ) ω

lemma tiltIntegrand_adapted : StronglyAdapted ℱ (tiltIntegrand B hB ℱ hBa hind α ha hc a ell) := by
  intro t
  apply Measurable.stronglyMeasurable
  exact ((Real.continuous_cos.comp_stronglyMeasurable (ha t)).measurable.sub_const 1).div
    (candidate_stronglyAdapted B hB ℱ hBa hind α ha hc a ell t).measurable

lemma tiltIntegrand_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t => tiltIntegrand B hB ℱ hBa hind α ha hc a ell t ω) := by
  filter_upwards [hc, candidate_continuous B hB ℱ hBa hind α ha hc a ell] with ω hα hJ
  exact ((Real.continuous_cos.comp hα).sub continuous_const).div
    (hJ.comp NNReal.continuous_coe) (fun t => ne_of_gt (candidate_pos B hB ℱ hBa hind α ha hc a ell t ω))

/-- Adapted version of the literal integrating factor integral. -/
def tiltPrimitive : ℝ≥0 → Ω → ℝ :=
  adaptedTimePrimitive (tiltIntegrand B hB ℱ hBa hind α ha hc a ell)

lemma tiltPrimitive_adapted : StronglyAdapted ℱ (tiltPrimitive B hB ℱ hBa hind α ha hc a ell) :=
  adaptedTimePrimitive_stronglyAdapted ℱ _ (tiltIntegrand_adapted B hB ℱ hBa hind α ha hc a ell)

lemma tiltPrimitive_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t => tiltPrimitive B hB ℱ hBa hind α ha hc a ell t ω) :=
  (adaptedTimePrimitive_spec P _ (tiltIntegrand_continuous B hB ℱ hBa hind α ha hc a ell)).2

lemma tiltPrimitive_eq_integral : ∀ᵐ ω ∂P, ∀ T,
    tiltPrimitive B hB ℱ hBa hind α ha hc a ell T ω =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), tiltIntegrand B hB ℱ hBa hind α ha hc a ell r.toNNReal ω :=
  (adaptedTimePrimitive_spec P _ (tiltIntegrand_continuous B hB ℱ hBa hind α ha hc a ell)).1

/-- The actual integrating-factor candidate for the first tilt variation. -/
def tiltCandidate (t : ℝ≥0) (ω : Ω) : ℝ :=
  candidate B hB ℱ hBa hind α ha hc a ell (t : ℝ) ω *
    tiltPrimitive B hB ℱ hBa hind α ha hc a ell t ω

lemma tiltCandidate_adapted : StronglyAdapted ℱ (tiltCandidate B hB ℱ hBa hind α ha hc a ell) := by
  intro t
  exact (candidate_stronglyAdapted B hB ℱ hBa hind α ha hc a ell t).mul
    (tiltPrimitive_adapted B hB ℱ hBa hind α ha hc a ell t)

lemma tiltCandidate_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t => tiltCandidate B hB ℱ hBa hind α ha hc a ell t ω) := by
  filter_upwards [candidate_continuous B hB ℱ hBa hind α ha hc a ell,
    tiltPrimitive_continuous B hB ℱ hBa hind α ha hc a ell] with ω hJ hA
  exact (hJ.comp NNReal.continuous_coe).mul hA

lemma tiltCandidate_zero : tiltCandidate B hB ℱ hBa hind α ha hc a ell 0 = 0 := by
  funext ω
  simp only [tiltCandidate, tiltPrimitive, adaptedTimePrimitive_zero, Pi.zero_apply, mul_zero]

lemma tiltCandidate_eq_integral : ∀ᵐ ω ∂P, ∀ T,
    tiltCandidate B hB ℱ hBa hind α ha hc a ell T ω =
      candidate B hB ℱ hBa hind α ha hc a ell (T : ℝ) ω *
        ∫ r in Ioc (0 : ℝ) (T : ℝ),
          (Real.cos (α r.toNNReal ω) - 1) / candidate B hB ℱ hBa hind α ha hc a ell r ω := by
  filter_upwards [tiltPrimitive_eq_integral B hB ℱ hBa hind α ha hc a ell] with ω hω
  intro T
  rw [tiltCandidate, hω T]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [tiltIntegrand, Real.coe_toNNReal r hr.1.le]

/-- Diffusion coefficients of the actual tilt candidate. -/
def tiltDiffusion (j : Fin 2) (t : ℝ≥0) (ω : Ω) : ℝ :=
  tiltCandidate B hB ℱ hBa hind α ha hc a ell t ω * noise α j t ω

lemma tiltDiffusion_adapted (j : Fin 2) : StronglyAdapted ℱ
    (tiltDiffusion B hB ℱ hBa hind α ha hc a ell j) := by
  intro t
  exact (tiltCandidate_adapted B hB ℱ hBa hind α ha hc a ell t).mul (noise_adapted ℱ α ha j t)

lemma tiltDiffusion_continuous (j : Fin 2) :
    ∀ᵐ ω ∂P, Continuous (fun t => tiltDiffusion B hB ℱ hBa hind α ha hc a ell j t ω) := by
  filter_upwards [tiltCandidate_continuous B hB ℱ hBa hind α ha hc a ell,
    noise_continuous α hc j] with ω hL hn
  exact hL.mul hn

/-- Canonical stochastic term in the inhomogeneous tilt equation. -/
def tiltVariationIto (j : Fin 2) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB j) ℱ (hBa j) (hind j)
    (tiltDiffusion B hB ℱ hBa hind α ha hc a ell j)
    (tiltDiffusion_adapted B hB ℱ hBa hind α ha hc a ell j)
    (tiltDiffusion_continuous B hB ℱ hBa hind α ha hc a ell j)

/-- Exact terminal variation formula in the paper's source coordinates. -/
theorem tiltCandidate_terminal_formula : ∀ᵐ ω ∂P,
    tiltCandidate B hB ℱ hBa hind α ha hc a ell 1 ω =
      -candidate B hB ℱ hBa hind α ha hc a ell 1 ω *
        ∫ u in (-1 : ℝ)..0, (1 - Real.cos (α (u + 1).toNNReal ω)) /
          candidate B hB ℱ hBa hind α ha hc a ell (u + 1) ω := by
  filter_upwards [tiltCandidate_eq_integral B hB ℱ hBa hind α ha hc a ell] with ω hω
  have h := hω 1
  simp only [NNReal.coe_one] at h
  rw [h, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  let f : ℝ → ℝ := fun r => (Real.cos (α r.toNNReal ω) - 1) /
    candidate B hB ℱ hBa hind α ha hc a ell r ω
  have hshift := intervalIntegral.integral_comp_add_right (f := f) (a := (-1 : ℝ)) (b := 0) 1
  simp only [neg_add_cancel, zero_add] at hshift
  change candidate B hB ℱ hBa hind α ha hc a ell 1 ω * (∫ r in (0 : ℝ)..1, f r) = _
  rw [← hshift]
  have hf : (fun u => f (u + 1)) = fun u => -((1 - Real.cos (α (u + 1).toNNReal ω)) /
      candidate B hB ℱ hBa hind α ha hc a ell (u + 1) ω) := by
    funext u
    dsimp only [f]
    ring
  rw [hf, intervalIntegral.integral_neg]
  ring

/-- The canonical candidate has the source sign at every nonnegative time. -/
theorem tiltCandidate_nonpos : ∀ᵐ ω ∂P, ∀ T,
    tiltCandidate B hB ℱ hBa hind α ha hc a ell T ω ≤ 0 := by
  filter_upwards [tiltPrimitive_eq_integral B hB ℱ hBa hind α ha hc a ell] with ω hω
  intro T
  have hF : tiltPrimitive B hB ℱ hBa hind α ha hc a ell T ω ≤ 0 := by
    rw [hω T]
    apply integral_nonpos_of_ae
    exact Eventually.of_forall fun r => div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.cos_le_one _))
      (candidate_pos B hB ℱ hBa hind α ha hc a ell _ ω).le
  exact mul_nonpos_of_nonneg_of_nonpos (candidate_pos B hB ℱ hBa hind α ha hc a ell _ ω).le hF

/-- Positive occupation makes the terminal candidate strictly negative,
which is the nondegeneracy used for reciprocal variations. -/
theorem tiltCandidate_terminal_lt_zero_of_occupation : ∀ᵐ ω ∂P,
    0 < pathOccupation (fun u => α (u + 1).toNNReal ω) →
      tiltCandidate B hB ℱ hBa hind α ha hc a ell 1 ω < 0 := by
  filter_upwards [hc, candidate_continuous B hB ℱ hBa hind α ha hc a ell,
    tiltCandidate_terminal_formula B hB ℱ hBa hind α ha hc a ell,
    tiltCandidate_nonpos B hB ℱ hBa hind α ha hc a ell] with ω hα hJ hformula hnonpos
  intro hocc
  have hαs : ContinuousOn (fun u : ℝ => α (u + 1).toNNReal ω) (Icc (-1 : ℝ) 0) :=
    (hα.comp (continuous_real_toNNReal.comp (continuous_id.add continuous_const))).continuousOn
  have hp t (_ : t ∈ Icc (0 : ℝ) 1) :
      0 < candidate B hB ℱ hBa hind α ha hc a ell t ω :=
    candidate_pos B hB ℱ hBa hind α ha hc a ell t ω
  have hb := terminal_bound_of_shifted_variation hαs hJ.continuousOn hp hformula
  have hK1 := (unitIntervalJacobianBound_eq_sup_and_one_le hJ.continuousOn hp).2
  have hKp : 0 < unitIntervalJacobianBound
      (fun t (_ : Unit) => candidate B hB ℱ hBa hind α ha hc a ell t ω) () :=
    zero_lt_one.trans_le hK1
  have hpos := (div_pos hocc (pow_pos hKp 2)).trans_le hb
  rw [abs_of_nonpos (hnonpos 1)] at hpos
  linarith

/-- Tilt candidate along coordinate zero of an actual augmented finite phase. -/
def augmentedTiltCandidate (X : ℝ≥0 → Ω → Fin 2 → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (a ell : ℝ) : ℝ≥0 → Ω → ℝ :=
  tiltCandidate B hB ℱ hBa hind (fun t ω => X t ω 0)
    (fun t => (continuous_apply 0).comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ hx => (continuous_apply 0).comp hx) a ell

private lemma tilt_zero_ito
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : StronglyAdapted ℱ W)
    (hi : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (hK0 : ∀ t ω, K t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, continuousLocalIto hW ℱ hWa hi K hKa hKc t ω = 0 := by
  have h := ExponentialIto.continuousLocalIto_const_mul hW ℱ hWa hi K hKa hKc 0
  have he : (fun t ω => (0 : ℝ) * K t ω) = K := by
    funext t ω
    rw [hK0]
    exact zero_mul 0
  have heq : continuousLocalIto hW ℱ hWa hi (fun t ω => (0 : ℝ) * K t ω)
      (fun t => (hKa t).const_mul 0) (hKc.mono fun _ hc => hc.const_mul 0) =
      continuousLocalIto hW ℱ hWa hi K hKa hKc := by
    congr 1
  filter_upwards [h] with ω hω
  intro t
  exact (congrFun (congrFun heq t) ω).symm.trans ((hω t).trans (zero_mul _))

variable (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)

include hcross hjoint in
/-- Genuine unrestricted finite-driver Itô product calculus gives the source
inhomogeneous scalar variational equation for the integrating-factor candidate,
on one full-measure event for every nonnegative time. -/
theorem tiltCandidate_variational_equation_all_times :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      tiltCandidate B hB ℱ hBa hind α ha hc a ell T ω -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          (-a * Real.cos (α r.toNNReal ω) - ell * Real.sin (α r.toNNReal ω)) *
            tiltCandidate B hB ℱ hBa hind α ha hc a ell r.toNNReal ω +
            (Real.cos (α r.toNNReal ω) - 1)) =
        ∑ j : Fin 2, tiltVariationIto B hB ℱ hBa hind α ha hc a ell j T ω := by
  let J : ℝ≥0 → Ω → ℝ := fun t => candidate B hB ℱ hBa hind α ha hc a ell (t : ℝ)
  let F := tiltPrimitive B hB ℱ hBa hind α ha hc a ell
  let d : ℝ≥0 → Ω → ℝ := fun t ω =>
    (-a * Real.cos (α t ω) - ell * Real.sin (α t ω)) * J t ω
  let b := tiltIntegrand B hB ℱ hBa hind α ha hc a ell
  let K := candidateDiffusion B hB ℱ hBa hind α ha hc a ell
  let O : ℝ≥0 → Ω → ℝ := fun _ _ => 0
  have hJa := candidate_stronglyAdapted B hB ℱ hBa hind α ha hc a ell
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω) :=
    (candidate_continuous B hB ℱ hBa hind α ha hc a ell).mono fun _ h => h.comp NNReal.continuous_coe
  have hFa := tiltPrimitive_adapted B hB ℱ hBa hind α ha hc a ell
  have hFc := tiltPrimitive_continuous B hB ℱ hBa hind α ha hc a ell
  have hOa : StronglyAdapted ℱ O := fun _ => stronglyMeasurable_const
  have hOc : ∀ᵐ ω ∂P, Continuous (fun t => O t ω) := Eventually.of_forall fun _ => continuous_const
  have hd : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => d r.toNNReal ω) volume s t := by
    filter_upwards [hc, hJc] with ω hα hJ
    intro s t
    exact (((((Real.continuous_cos.comp hα).const_mul (-a)).sub
      ((Real.continuous_sin.comp hα).const_mul ell)).mul hJ).comp continuous_real_toNNReal).intervalIntegrable s t
  have hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t :=
    (tiltIntegrand_continuous B hB ℱ hBa hind α ha hc a ell).mono fun _ h s t =>
      (h.comp continuous_real_toNNReal).intervalIntegrable s t
  have hOz j := tilt_zero_ito (hB j) ℱ (hBa j) (hind j) O hOa hOc (fun _ _ => rfl)
  have hJI S : (fun ω => J S ω - J 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), d r.toNNReal ω) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j)
        (candidateDiffusion_adapted B hB ℱ hBa hind α ha hc a ell j)
        (candidateDiffusion_continuous B hB ℱ hBa hind α ha hc a ell j) S ω := by
    filter_upwards [candidate_variational_equation B hB ℱ hBa hind α ha hc a ell hcross hjoint S,
      candidate_initial_one B hB ℱ hBa hind α ha hc a ell] with ω hω h0
    have h0' : J 0 ω = 1 := by simpa only [J, NNReal.coe_zero] using h0
    rw [h0']
    convert hω using 1
    · apply congrArg (fun z : ℝ => candidate B hB ℱ hBa hind α ha hc a ell (S : ℝ) ω - 1 - z)
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      simp only [d, J, Real.coe_toNNReal r hr.1.le]
    · rfl
  have hFI S : (fun ω => F S ω - F 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P]
      fun ω => ∑ j : Fin 2, continuousLocalIto (hB j) ℱ (hBa j) (hind j) O hOa hOc S ω := by
    filter_upwards [tiltPrimitive_eq_integral B hB ℱ hBa hind α ha hc a ell,
      ae_all_iff.mpr hOz] with ω hF hO
    have h0 : F 0 ω = 0 := congrFun (adaptedTimePrimitive_zero _) ω
    rw [h0]
    dsimp only [F, b]
    rw [hF S]
    simp only [sub_zero, sub_self, hO, Finset.sum_const_zero]
  have hprod := continuous_finite_driver_product_ito B hB ℱ hBa hind hcross hjoint
    J F d b hJa hFa hJc hFc hd hb K (fun _ : Fin 2 => O)
    (candidateDiffusion_adapted B hB ℱ hBa hind α ha hc a ell) (fun _ => hOa)
    (candidateDiffusion_continuous B hB ℱ hBa hind α ha hc a ell) (fun _ => hOc) hJI hFI
  have hno j := tilt_zero_ito (hB j) ℱ (hBa j) (hind j) (fun t ω => J t ω * O t ω)
    (fun t => (hJa t).mul (hOa t)) ((hJc.and hOc).mono fun _ h => h.1.mul h.2)
    (fun _ _ => mul_zero _)
  have he j : weightedLocalIto (hB j) ℱ (hBa j) (hind j) F (K j) hFa
      (candidateDiffusion_adapted B hB ℱ hBa hind α ha hc a ell j) hFc
      (candidateDiffusion_continuous B hB ℱ hBa hind α ha hc a ell j) =
      tiltVariationIto B hB ℱ hBa hind α ha hc a ell j := by
    have hh : (fun t ω => F t ω * K j t ω) = tiltDiffusion B hB ℱ hBa hind α ha hc a ell j := by
      funext t ω
      dsimp only [F, K, candidateDiffusion, tiltDiffusion, tiltCandidate]
      ring
    unfold weightedLocalIto tiltVariationIto
    congr 1
  filter_upwards [hprod, ae_all_iff.mpr hno] with ω hp hn
  intro T
  have hF0 : F 0 ω = 0 := congrFun (adaptedTimePrimitive_zero _) ω
  have hzero : (∑ j : Fin 2, weightedLocalIto (hB j) ℱ (hBa j) (hind j) J O hJa hOa hJc hOc T ω) = 0 := by
    exact Finset.sum_eq_zero fun j _ => hn j T
  have hsame : (∫ r in Ioc (0 : ℝ) (T : ℝ), J r.toNNReal ω * b r.toNNReal ω +
      F r.toNNReal ω * d r.toNNReal ω + ∑ j : Fin 2, K j r.toNNReal ω * O r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ),
        (-a * Real.cos (α r.toNNReal ω) - ell * Real.sin (α r.toNNReal ω)) *
          tiltCandidate B hB ℱ hBa hind α ha hc a ell r.toNNReal ω + (Real.cos (α r.toNNReal ω) - 1) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    have hJp : J r.toNNReal ω ≠ 0 := ne_of_gt (candidate_pos B hB ℱ hBa hind α ha hc a ell _ ω)
    dsimp only [b, tiltIntegrand, d, O]
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    change J r.toNNReal ω * ((Real.cos (α r.toNNReal ω) - 1) / J r.toNNReal ω) + _ = _
    rw [mul_div_cancel₀ _ hJp]
    dsimp only [F, J, tiltCandidate]
    ring
  have hpT := hp T
  rw [hF0, mul_zero, sub_zero, hsame, hzero, add_zero] at hpT
  have hs : (∑ j : Fin 2, weightedLocalIto (hB j) ℱ (hBa j) (hind j) F (K j) hFa
      (candidateDiffusion_adapted B hB ℱ hBa hind α ha hc a ell j) hFc
      (candidateDiffusion_continuous B hB ℱ hBa hind α ha hc a ell j) T ω) =
      ∑ j : Fin 2, tiltVariationIto B hB ℱ hBa hind α ha hc a ell j T ω :=
    Finset.sum_congr rfl fun j _ => congrFun (congrFun (he j) T) ω
  rw [hs] at hpT
  change J T ω * F T ω - _ = _
  linarith only [hpT]

include hcross hjoint in
/-- The actual finite-source occupation estimate and the explicit candidate
variation formula give all uniform reciprocal moments of the terminal tilt
candidate. No identification with an actual flow derivative is assumed. -/
theorem uniform_augmentedTiltCandidate_terminal_inverse_moments
    {ι : Type*} (a : ℝ) (ha : 0 < a) (x θ ell : ι → ℝ)
    (hx : ∀ i, 1 ≤ x i) (hell : ∀ i, |ell i| ≤ 1)
    (X : ι → ℝ≥0 → Ω → State) (hXa : ∀ i, StronglyAdapted ℱ (X i))
    (hXc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => X i t ω))
    (heq : ∀ i, ∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 →
      X i T ω 0 - θ i -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          (a * x i / 2 * Real.exp (a * (r - 1) / 2) -
            a * Real.sin (X i r.toNNReal ω 0) +
            ell i * (Real.cos (X i r.toNNReal ω 0) - 1))) =
        phaseIto B hB ℱ hBa hind (X i) (hXa i) (hXc i) 0 0 T ω +
        phaseIto B hB ℱ hBa hind (X i) (hXa i) (hXc i) 0 1 T ω) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => ((|augmentedTiltCandidate B hB ℱ hBa hind (X i) (hXa i) (hXc i) a (ell i) 1 ω|)⁻¹) ^ m) P ∧
      (∫ ω, ((|augmentedTiltCandidate B hB ℱ hBa hind (X i) (hXa i) (hXc i) a (ell i) 1 ω|)⁻¹) ^ m ∂P) ≤ C := by
  apply uniform_terminal_reciprocal_moments_of_canonical_phase B hB ℱ hBa hind hcross hjoint
    a ha x θ ell hx hell X hXa hXc heq
    (fun i => augmentedTiltCandidate B hB ℱ hBa hind (X i) (hXa i) (hXc i) a (ell i) 1)
  · intro i
    exact ((tiltCandidate_adapted B hB ℱ hBa hind (fun t ω => X i t ω 0)
      (fun t => (continuous_apply 0).comp_stronglyMeasurable (hXa i t))
      ((hXc i).mono fun _ h => (continuous_apply 0).comp h) a (ell i) 1).mono (ℱ.le 1)).measurable
  · intro i
    simpa only [augmentedTiltCandidate, augmentedCandidate, sourcePhasePath] using
      tiltCandidate_terminal_formula B hB ℱ hBa hind (fun t ω => X i t ω 0)
        (fun t => (continuous_apply 0).comp_stronglyMeasurable (hXa i t))
        ((hXc i).mono fun _ h => (continuous_apply 0).comp h) a (ell i)

end SineBetaBKT.PhaseJacobian
