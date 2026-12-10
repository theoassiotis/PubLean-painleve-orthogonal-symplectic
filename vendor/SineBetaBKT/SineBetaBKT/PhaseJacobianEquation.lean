module

public import SineBetaBKT.PhaseJacobian

/-! The concrete exponential Jacobian candidate solves the actual first
linear variational SDE. Identification with a parameter derivative is separate. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SineBetaBKT.PhaseJacobian
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal ExponentialIto
open MatrixBougerol.GeneralContinuousVectorIto MatrixBougerol.LocalFiniteDriverItoSums
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell : ℝ)

lemma candidate_stronglyAdapted : StronglyAdapted ℱ
    (fun t : ℝ≥0 => candidate B hB ℱ hBa hind α ha hc a ell (t : ℝ)) := by
  have hA := adaptedTimePrimitive_stronglyAdapted ℱ (logDrift a ell α)
    (logDrift_adapted ℱ α ha a ell)
  have hM := logMartingale_adapted B hB ℱ hBa hind α ha hc
  intro t
  convert Real.continuous_exp.comp_stronglyMeasurable ((hA t).add (hM t)) using 1
  funext ω
  simp only [candidate, Real.toNNReal_coe, logVariation, Pi.add_apply]

def candidateDiffusion (j : Fin 2) (t : ℝ≥0) (ω : Ω) : ℝ :=
  candidate B hB ℱ hBa hind α ha hc a ell (t : ℝ) ω * noise α j t ω

lemma candidateDiffusion_adapted (j : Fin 2) : StronglyAdapted ℱ
    (candidateDiffusion B hB ℱ hBa hind α ha hc a ell j) := by
  intro t
  exact (candidate_stronglyAdapted B hB ℱ hBa hind α ha hc a ell t).mul (noise_adapted ℱ α ha j t)

lemma candidateDiffusion_continuous (j : Fin 2) :
    ∀ᵐ ω ∂P, Continuous (fun t => candidateDiffusion B hB ℱ hBa hind α ha hc a ell j t ω) := by
  filter_upwards [candidate_continuous B hB ℱ hBa hind α ha hc a ell,
    noise_continuous α hc j] with ω hj hn
  exact (hj.comp NNReal.continuous_coe).mul hn

/-- The actual stochastic term in the first linear variational equation. -/
def candidateVariationIto (j : Fin 2) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB j) ℱ (hBa j) (hind j)
    (candidateDiffusion B hB ℱ hBa hind α ha hc a ell j)
    (candidateDiffusion_adapted B hB ℱ hBa hind α ha hc a ell j)
    (candidateDiffusion_continuous B hB ℱ hBa hind α ha hc a ell j)

variable (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)

include hcross hjoint in
/-- Genuine arbitrary-C² Itô calculus proves that the positive candidate,
initially one, solves the first linear variational SDE at every fixed time. -/
theorem candidate_variational_equation (T : ℝ≥0) :
    (fun ω => candidate B hB ℱ hBa hind α ha hc a ell (T : ℝ) ω - 1 -
      ∫ r in Ioc (0 : ℝ) (T : ℝ),
        (-a * Real.cos (α r.toNNReal ω) - ell * Real.sin (α r.toNNReal ω)) *
          candidate B hB ℱ hBa hind α ha hc a ell r ω) =ᵐ[P]
      fun ω => ∑ j : Fin 2, candidateVariationIto B hB ℱ hBa hind α ha hc a ell j T ω := by
  let U : ℝ≥0 → Ω → ℝ := fun t ω => logVariation a ell α t ω +
    logMartingale B hB ℱ hBa hind α ha hc t ω
  let X : ℝ≥0 → Ω → Unit → ℝ := fun t ω _ => U t ω
  let av : ℝ≥0 → Ω → Unit → ℝ := fun t ω _ => logDrift a ell α t ω
  let Kv : Unit → Fin 2 → ℝ≥0 → Ω → ℝ := fun _ => noise α
  have hAa := adaptedTimePrimitive_stronglyAdapted ℱ (logDrift a ell α)
    (logDrift_adapted ℱ α ha a ell)
  have hAc := (adaptedTimePrimitive_spec P _ (logDrift_continuous α hc a ell)).2
  have hMa := logMartingale_adapted B hB ℱ hBa hind α ha hc
  have hMc := logMartingale_continuous B hB ℱ hBa hind α ha hc
  have hUa : StronglyAdapted ℱ U := fun t => (hAa t).add (hMa t)
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := by
    filter_upwards [hAc, hMc] with ω hA hM
    exact hA.add hM
  have hXa : StronglyAdapted ℱ X := fun t =>
    (show Continuous (fun x : ℝ => fun _ : Unit => x) from continuous_pi fun _ => continuous_id)
      |>.comp_stronglyMeasurable (hUa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hUc.mono fun _ h => continuous_pi fun _ => h
  have hav (_ : Unit) : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => av r.toNNReal ω ()) volume s t := by
    filter_upwards [logDrift_continuous α hc a ell] with ω hω
    intro s t
    exact (hω.comp continuous_real_toNNReal).intervalIntegrable s t
  have hXI (_ : Unit) (S : ℝ≥0) :
      (fun ω => X S ω () - X 0 ω () - ∫ r in Ioc (0 : ℝ) (S : ℝ), av r.toNNReal ω ()) =ᵐ[P]
        fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
          (Kv () j) (noise_adapted ℱ α ha j) (noise_continuous α hc j) S ω := by
    filter_upwards [(adaptedTimePrimitive_spec P _ (logDrift_continuous α hc a ell)).1,
      logMartingale_zero B hB ℱ hBa hind α ha hc] with ω hA hM0
    dsimp only [X, U, av, Kv]
    rw [show logVariation a ell α 0 ω = 0 from congrFun (adaptedTimePrimitive_zero _) ω, hM0]
    change adaptedTimePrimitive (logDrift a ell α) S ω + _ - (0 + 0) - _ = _
    rw [hA S]
    dsimp only [logMartingale]
    ring
  have hf := continuous_vector_ito_C2_fixedTime B hB ℱ hBa hind hcross hjoint
    X av Kv hXa hXc hav (fun _ => noise_adapted ℱ α ha) (fun _ => noise_continuous α hc)
    hXI scalarExp scalarExp_contDiff T
  have hp j : partialIto (hB j) ℱ (hBa j) (hind j) X hXa hXc
      (Kv () j) (noise_adapted ℱ α ha j) (noise_continuous α hc j)
      scalarExp scalarExp_contDiff () T = candidateVariationIto B hB ℱ hBa hind α ha hc a ell j T := by
    have he : (fun t ω => vectorPartial scalarExp () (X t ω) * noise α j t ω) =
        candidateDiffusion B hB ℱ hBa hind α ha hc a ell j := by
      funext t ω
      simp only [scalarExp_partial, scalarExp, X, U, candidateDiffusion, candidate, Real.toNNReal_coe]
    simp only [partialIto, weightedLocalIto, Kv, candidateVariationIto]
    congr 1
  filter_upwards [hf, candidate_initial_one B hB ℱ hBa hind α ha hc a ell,
    candidate_continuous B hB ℱ hBa hind α ha hc a ell, hc, hUc] with ω hω hJ0 hJc hαc hucont
  simp only [Finset.univ_unique, Finset.sum_singleton, scalarExp_partial_all,
    scalarExp_secondPartial_all] at hω
  simp only [Kv, ← pow_two, noise_sum_sq, mul_one, av] at hω
  have hps : (∑ j : Fin 2, partialIto (hB j) ℱ (hBa j) (hind j) X hXa hXc
      (Kv () j) (noise_adapted ℱ α ha j) (noise_continuous α hc j)
      scalarExp scalarExp_contDiff () T ω) =
      ∑ j : Fin 2, candidateVariationIto B hB ℱ hBa hind α ha hc a ell j T ω := by
    exact Finset.sum_congr rfl fun j _ => congrFun (hp j) ω
  have hJ (t : ℝ≥0) : scalarExp (X t ω) = candidate B hB ℱ hBa hind α ha hc a ell (t : ℝ) ω := by
    simp only [scalarExp, X, U, candidate, Real.toNNReal_coe]
  have hNcont : Continuous (fun r : ℝ => scalarExp (X r.toNNReal ω)) :=
    Real.continuous_exp.comp (hucont.comp continuous_real_toNNReal)
  have hbcont : Continuous (fun r : ℝ => logDrift a ell α r.toNNReal ω) :=
    (((Real.continuous_cos.comp (hαc.comp continuous_real_toNNReal)).const_mul (-a)).sub
      ((Real.continuous_sin.comp (hαc.comp continuous_real_toNNReal)).const_mul ell)).sub continuous_const
  have hNint : IntegrableOn (fun r : ℝ => scalarExp (X r.toNNReal ω)) (Ioc 0 (T : ℝ)) :=
    hNcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hbint : IntegrableOn (fun r : ℝ => scalarExp (X r.toNNReal ω) * logDrift a ell α r.toNNReal ω)
      (Ioc 0 (T : ℝ)) := (hNcont.mul hbcont).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcombine : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      (-a * Real.cos (α r.toNNReal ω) - ell * Real.sin (α r.toNNReal ω)) *
        candidate B hB ℱ hBa hind α ha hc a ell r ω) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), scalarExp (X r.toNNReal ω) * logDrift a ell α r.toNNReal ω) +
        (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), scalarExp (X r.toNNReal ω) := by
    calc
      _ = ∫ r in Ioc (0 : ℝ) (T : ℝ),
          scalarExp (X r.toNNReal ω) * logDrift a ell α r.toNNReal ω +
          (1 / 2 : ℝ) * scalarExp (X r.toNNReal ω) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        change (-a * Real.cos (α r.toNNReal ω) - ell * Real.sin (α r.toNNReal ω)) *
          candidate B hB ℱ hBa hind α ha hc a ell r ω =
          scalarExp (X r.toNNReal ω) * logDrift a ell α r.toNNReal ω +
            (1 / 2 : ℝ) * scalarExp (X r.toNNReal ω)
        rw [hJ, Real.coe_toNNReal r hr.1.le]
        dsimp only [logDrift]
        ring
      _ = _ := by rw [integral_add hbint (hNint.const_mul _), integral_const_mul]
  change scalarExp (X T ω) - scalarExp (X 0 ω) =
    (∑ j, partialIto (hB j) ℱ (hBa j) (hind j) X hXa hXc (Kv () j)
      (noise_adapted ℱ α ha j) (noise_continuous α hc j) scalarExp scalarExp_contDiff () T ω) +
    (∫ r in Ioc (0 : ℝ) (T : ℝ), scalarExp (X r.toNNReal ω) * logDrift a ell α r.toNNReal ω) +
    (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), scalarExp (X r.toNNReal ω)) at hω
  rw [hps, hJ T, hJ 0] at hω
  simp only [NNReal.coe_zero] at hω
  rw [hJ0] at hω
  rw [hcombine]
  linarith only [hω]

include hcross hjoint in
/-- The first linear variational SDE holds simultaneously at all nonnegative
times on one full-measure event. -/
theorem candidate_variational_equation_all_times :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      candidate B hB ℱ hBa hind α ha hc a ell (T : ℝ) ω - 1 -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          (-a * Real.cos (α r.toNNReal ω) - ell * Real.sin (α r.toNNReal ω)) *
            candidate B hB ℱ hBa hind α ha hc a ell r ω) =
        ∑ j : Fin 2, candidateVariationIto B hB ℱ hBa hind α ha hc a ell j T ω := by
  apply continuous_process_indistinguishable
  · filter_upwards [candidate_continuous B hB ℱ hBa hind α ha hc a ell, hc] with ω hJ hα
    have hb : Continuous (fun r : ℝ =>
        (-a * Real.cos (α r.toNNReal ω) - ell * Real.sin (α r.toNNReal ω)) *
          candidate B hB ℱ hBa hind α ha hc a ell r ω) := by
      exact (((Real.continuous_cos.comp (hα.comp continuous_real_toNNReal)).const_mul (-a)).sub
        ((Real.continuous_sin.comp (hα.comp continuous_real_toNNReal)).const_mul ell)).mul hJ
    have hi := timeIntegralPrimitive_continuous _ (fun s t => hb.intervalIntegrable s t)
    exact ((hJ.comp NNReal.continuous_coe).sub continuous_const).sub hi
  · have hj j := (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j)
      (candidateDiffusion B hB ℱ hBa hind α ha hc a ell j)
      (candidateDiffusion_adapted B hB ℱ hBa hind α ha hc a ell j)
      (candidateDiffusion_continuous B hB ℱ hBa hind α ha hc a ell j)).2.1
    filter_upwards [ae_all_iff.mpr hj] with ω hω
    exact continuous_finsetSum _ fun j _ => hω j
  · exact candidate_variational_equation B hB ℱ hBa hind α ha hc a ell hcross hjoint

end SineBetaBKT.PhaseJacobian
