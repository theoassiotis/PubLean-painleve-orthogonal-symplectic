module

public import MatrixBougerol.ScalarFiniteDriverContinuousIto
public import MatrixBougerol.ContinuousPredictableL2
public import LaguerreEvolution.Internal.BoundedProcessExpectation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An expectation adapter for the actual finite-driver scalar Itô formula at the
pinned Matrix Bougerol revision. This is the step used for the phase characters. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.PhaseIto

open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.ScalarFiniteDriverContinuousIto MatrixBougerol.ContinuousPredictableL2
open scoped NNReal ENNReal ProbabilityTheory BigOperators

set_option backward.isDefEq.respectTransparency false in
/-- For bounded continuous coefficients and a bounded C² test with bounded derivatives,
the Itô expectation identity follows from the actual canonical stochastic integrals. -/
theorem scalar_ito_expectation_of_bounded_coefficients
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (U a : ℝ≥0 → Ω → ℝ)
    (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (haA : StronglyAdapted ℱ a) (haC : ∀ᵐ ω ∂P, Continuous (fun t => a t ω))
    (Ca : ℝ≥0) (haB : ∀ᵐ ω ∂P, ∀ t, ‖a t ω‖ ≤ (Ca : ℝ))
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (C : α → ℝ≥0) (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C j : ℝ))
    (hUI : ∀ T, (fun ω => U T ω - U 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω)
    (g dg ddg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : ∀ x, HasDerivAt dg (ddg x) x)
    (G D E : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ (G : ℝ))
    (hd : ∀ x, ‖dg x‖ ≤ (D : ℝ)) (he : ∀ x, ‖ddg x‖ ≤ (E : ℝ))
    (T : ℝ≥0) :
    (∫ ω, g (U T ω) ∂P) - (∫ ω, g (U 0 ω) ∂P) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, dg (U r.toNNReal ω) * a r.toNNReal ω ∂P)) +
      (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        (∫ ω, ddg (U r.toNNReal ω) *
          ∑ j, K j r.toNNReal ω * K j r.toNNReal ω ∂P)) := by
  have hai : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t :=
    haC.mono (fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t)
  obtain ⟨hLa, hLc, hI⟩ := continuous_finite_driver_scalar_ito_C2 B hB ℱ hBa hind
    hcross hjoint U a hai hUa hUc K hKa hKc hUI g dg ddg hgc hg hdg D E hd he
  let L : α → ℝ≥0 → Ω → ℝ := fun j t ω => dg (U t ω) * K j t ω
  let J := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j)
  have hLb j : ∀ᵐ ω ∂P, ∀ t, ‖L j t ω‖ ≤ ((D * C j : ℝ≥0) : ℝ) := by
    filter_upwards [hKb j] with ω hω
    intro t
    simp only [L, norm_mul, NNReal.coe_mul]
    exact mul_le_mul (hd _) (hω t) (norm_nonneg _) (NNReal.coe_nonneg D)
  have hMart j : Martingale (J j) ℱ P :=
    continuousLocalIto_martingale_of_memLp (hB j) ℱ (hBa j) (hind j)
      (L j) (hLa j) (hLc j) (fun S =>
        horizonIntegrand_memLp_two ℱ (L j) (hLa j) (hLc j) (D * C j) S (hLb j))
  have hJ0 j : J j 0 =ᵐ[P] fun _ => 0 :=
    continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j)
  have hJint j : ∫ ω, J j T ω ∂P = 0 := by
    have heq := integral_congr_ae ((hMart j).2 0 T bot_le)
    rw [integral_condExp (ℱ.le 0)] at heq
    rw [heq, integral_congr_ae (hJ0 j), integral_zero]
  have hdgc : Continuous dg := continuous_iff_continuousAt.mpr fun x => (hdg x).continuousAt
  have hddgc : Continuous ddg := by
    have h₂ : ContDiff ℝ (1 + 1) g := by simpa only [one_add_one_eq_two] using hgc
    have hdiff : ContDiff ℝ 1 (deriv g) := h₂.deriv'
    have hderiv : deriv g = dg := funext fun x => (hg x).deriv
    rw [hderiv] at hdiff
    have hderiv' : deriv dg = ddg := funext fun x => (hdg x).deriv
    rw [← hderiv']
    have h₁ : ContDiff ℝ (0 + 1) dg := by simpa using hdiff
    exact h₁.deriv'.continuous
  let A : ℝ≥0 → Ω → ℝ := fun t ω => dg (U t ω) * a t ω
  let V : ℝ≥0 → Ω → ℝ := fun t ω => ddg (U t ω) * ∑ j, K j t ω * K j t ω
  have hAm t : AEStronglyMeasurable (A t) P :=
    (((hdgc.comp_stronglyMeasurable (hUa t)).mul (haA t)).mono (ℱ.le t)).aestronglyMeasurable
  have hVm t : AEStronglyMeasurable (V t) P := by
    have h : StronglyMeasurable[ℱ t] (V t) := by
      unfold V
      exact (hddgc.comp_stronglyMeasurable (hUa t)).mul
        (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hKa j t).mul (hKa j t))
    exact (h.mono (ℱ.le t)).aestronglyMeasurable
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [hUc, haC] with ω hu ha
    exact (hdgc.comp hu).mul ha
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) := by
    filter_upwards [hUc, ae_all_iff.mpr hKc] with ω hu hk
    exact (hddgc.comp hu).mul (continuous_finsetSum _ (fun j _ => (hk j).mul (hk j)))
  have hAb : ∀ᵐ ω ∂P, ∀ t, ‖A t ω‖ ≤ ((D * Ca : ℝ≥0) : ℝ) := by
    filter_upwards [haB] with ω hω
    intro t
    simp only [A, norm_mul, NNReal.coe_mul]
    exact mul_le_mul (hd _) (hω t) (norm_nonneg _) (NNReal.coe_nonneg D)
  have hVb : ∀ᵐ ω ∂P, ∀ t, ‖V t ω‖ ≤ ((E * ∑ j, C j * C j : ℝ≥0) : ℝ) := by
    filter_upwards [ae_all_iff.mpr hKb] with ω hω
    intro t
    simp only [V, norm_mul, NNReal.coe_mul, NNReal.coe_sum]
    apply mul_le_mul (he _) _ (norm_nonneg _) (NNReal.coe_nonneg E)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => by
      rw [norm_mul]
      exact mul_le_mul (hω j t) (hω j t) (norm_nonneg _) (NNReal.coe_nonneg _)))
  obtain ⟨hAi, hAE⟩ := bounded_process_time_expectation A hAm hAc (D * Ca) hAb T
  obtain ⟨hVi, hVE⟩ := bounded_process_time_expectation V hVm hVc (E * ∑ j, C j * C j) hVb T
  have hGi t : Integrable (fun ω => g (U t ω)) P :=
    (integrable_const (G : ℝ)).mono'
      (((hgc.continuous.comp_stronglyMeasurable (hUa t)).mono (ℱ.le t)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => hgb _)
  rw [← integral_sub (hGi T) (hGi 0)]
  have hEq : ∀ᵐ ω ∂P, g (U T ω) - g (U 0 ω) =
      (∑ j, J j T ω) +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), A r.toNNReal ω) +
        (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), V r.toNNReal ω) :=
    hI.mono (fun _ h => h T)
  rw [integral_congr_ae hEq]
  have hSum : Integrable (fun ω => ∑ j, J j T ω) P :=
    integrable_finsetSum _ (fun j _ => (hMart j).integrable T)
  have hSumA : Integrable (fun ω => (∑ j, J j T ω) +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), A r.toNNReal ω)) P := hSum.add hAi
  rw [integral_add hSumA (hVi.const_mul (1 / 2)),
    integral_add hSum hAi, integral_const_mul,
    integral_finsetSum _ (fun j _ => (hMart j).integrable T)]
  simp only [hJint, Finset.sum_const_zero, zero_add]
  exact congrArg₂ (· + ·) hAE (congrArg ((1 / 2 : ℝ) * ·) hVE)

end SineBetaBKT.PhaseIto
