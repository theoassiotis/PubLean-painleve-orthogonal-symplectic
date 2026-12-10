module

public import SineBetaBKT.CanonicalItoConvergence
public import SineBetaBKT.ExponentialIto
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Differentiating a canonical scalar equation in a smooth sample parameter.
The Ito limits use pathwise compact bounds, so no derivative moments are
assumed in obtaining the differentiated equations. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteDriverDifferenceEnergy
open SineBetaBKT.CanonicalItoConvergence SineBetaBKT.ExponentialIto

namespace SineBetaBKT.ItoParameterDifferentiation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The process derivative with a common event of parameter differentiation
and joint continuity of the derivative in parameter and elapsed time. -/
def IsParameterDerivative (P : Measure Ω) (U V : ℝ → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ w ∂P, (∀ l t, HasDerivAt (fun s => U s t w) (V l t w) l) ∧
    Continuous (fun p : ℝ × ℝ≥0 => V p.1 p.2 w)

/-- Positive deterministic difference step tending to zero. -/
def differenceStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem differenceStep_pos (n : ℕ) : 0 < differenceStep n := by unfold differenceStep; positivity

theorem differenceStep_le_one (n : ℕ) : differenceStep n ≤ 1 := by
  unfold differenceStep
  apply div_le_one (by positivity) |>.mpr
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem tendsto_differenceStep : Tendsto differenceStep atTop (𝓝[≠] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => (differenceStep_pos n).ne'⟩
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)

/-- Ordinary difference quotients on the same sample. -/
def quotient (U : ℝ → ℝ≥0 → Ω → ℝ) (l δ : ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  δ⁻¹ * (U (l+δ) t w - U l t w)

theorem IsParameterDerivative.quotient_tendsto {U V : ℝ → ℝ≥0 → Ω → ℝ}
    (h : IsParameterDerivative P U V) (l : ℝ) :
    ∀ᵐ w ∂P, ∀ t, Tendsto (fun n => quotient U l (differenceStep n) t w) atTop (𝓝 (V l t w)) := by
  apply h.mono
  intro w hw t
  exact (hw.1 l t).tendsto_slope_zero.comp tendsto_differenceStep

theorem IsParameterDerivative.quotient_prefix_bound {U V : ℝ → ℝ≥0 → Ω → ℝ}
    (h : IsParameterDerivative P U V) (l : ℝ) (T : ℝ≥0) :
    ∀ᵐ w ∂P, ∃ M : ℕ, (∀ t ≤ T, ‖V l t w‖ ≤ (M : ℝ)) ∧
      ∀ n t, t ≤ T → ‖quotient U l (differenceStep n) t w‖ ≤ (M : ℝ) := by
  apply h.mono
  intro w hw
  have hc : IsCompact (Icc l (l+1) ×ˢ Icc (0 : ℝ≥0) T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hw.2.continuousOn
  let M := ⌈C⌉₊
  have hm s (hs : s ∈ Icc l (l+1)) t (ht : t ≤ T) : ‖V s t w‖ ≤ (M : ℝ) :=
    (hC (s,t) ⟨hs, bot_le, ht⟩).trans (Nat.le_ceil C)
  refine ⟨M, fun t ht => hm l ⟨le_rfl, by linarith⟩ t ht, ?_⟩
  intro n t ht
  let δ := differenceStep n
  have hd := differenceStep_pos n
  have hδ : l+δ ≤ l+1 := by gcongr; exact differenceStep_le_one n
  have hb := (convex_Icc l (l+δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hw.1 s t).hasDerivWithinAt)
    (fun s hs => hm s ⟨hs.1, hs.2.trans hδ⟩ t ht)
    ⟨le_rfl, le_add_of_nonneg_right hd.le⟩ ⟨le_add_of_nonneg_right hd.le, le_rfl⟩
  rw [add_sub_cancel_left, Real.norm_of_nonneg hd.le] at hb
  unfold quotient
  change ‖δ⁻¹ * (U (l+δ) t w - U l t w)‖ ≤ (M : ℝ)
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← div_eq_inv_mul]
  exact (div_le_iff₀ hd).mpr hb

/-- The ordinary integral derivative on a finite prefix. The pathwise
derivative is bounded on a compact parameter box. -/
theorem IsParameterDerivative.integral_quotient_tendsto {U V : ℝ → ℝ≥0 → Ω → ℝ}
    (h : IsParameterDerivative P U V)
    (hUc : ∀ l, ∀ᵐ w ∂P, Continuous (fun t => U l t w)) (l : ℝ) (T : ℝ≥0) :
    ∀ᵐ w ∂P, Tendsto (fun n => ∫ r in Ioc (0 : ℝ) (T : ℝ), quotient U l (differenceStep n) r.toNNReal w)
      atTop (𝓝 (∫ r in Ioc (0 : ℝ) (T : ℝ), V l r.toNNReal w)) := by
  filter_upwards [h.quotient_tendsto l, h.quotient_prefix_bound l T, hUc l,
    ae_all_iff.mpr (fun n : ℕ => hUc (l+differenceStep n))] with w hlim hbound hc hnc
  obtain ⟨M, _, hM⟩ := hbound
  apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (M : ℝ))
  · intro n
    exact (((((hnc n).sub hc).const_mul (differenceStep n)⁻¹).comp continuous_real_toNNReal).stronglyMeasurable
      ).aestronglyMeasurable
  · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hM n r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hlim r.toNNReal

/-- Adaptation and time continuity for a scalar equation and its coefficients. -/
structure ScalarData (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) where
  state : ℝ≥0 → Ω → ℝ
  drift : ℝ≥0 → Ω → ℝ
  noise : Fin 2 → ℝ≥0 → Ω → ℝ
  state_adapted : StronglyAdapted ℱ state
  drift_adapted : StronglyAdapted ℱ drift
  noise_adapted : ∀ j, StronglyAdapted ℱ (noise j)
  state_continuous : ∀ᵐ w ∂P, Continuous (fun t => state t w)
  drift_continuous : ∀ᵐ w ∂P, Continuous (fun t => drift t w)
  noise_continuous : ∀ j, ∀ᵐ w ∂P, Continuous (fun t => noise j t w)

namespace ScalarData

variable {ℱ : Filtration ℝ≥0 mΩ}

/-- Difference of two sets of actual scalar data, divided by the step. -/
def quotient (U : ℝ → ScalarData P ℱ) (l δ : ℝ) : ScalarData P ℱ where
  state := ItoParameterDifferentiation.quotient (fun s => (U s).state) l δ
  drift := ItoParameterDifferentiation.quotient (fun s => (U s).drift) l δ
  noise j := ItoParameterDifferentiation.quotient (fun s => (U s).noise j) l δ
  state_adapted t := (((U (l+δ)).state_adapted t).sub ((U l).state_adapted t)).const_mul _
  drift_adapted t := (((U (l+δ)).drift_adapted t).sub ((U l).drift_adapted t)).const_mul _
  noise_adapted j t := (((U (l+δ)).noise_adapted j t).sub ((U l).noise_adapted j t)).const_mul _
  state_continuous := ((U (l+δ)).state_continuous.and (U l).state_continuous).mono
    fun _ h => (h.1.sub h.2).const_mul _
  drift_continuous := ((U (l+δ)).drift_continuous.and (U l).drift_continuous).mono
    fun _ h => (h.1.sub h.2).const_mul _
  noise_continuous j := (((U (l+δ)).noise_continuous j).and ((U l).noise_continuous j)).mono
    fun _ h => (h.1.sub h.2).const_mul _

variable [IsProbabilityMeasure P]
variable (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun w => B j t w - B j s w) inferInstance) (ℱ s) P)

def ito (U : ScalarData P ℱ) (j : Fin 2) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB j) ℱ (hBa j) (hind j) (U.noise j) (U.noise_adapted j) (U.noise_continuous j)

def residual (U : ScalarData P ℱ) (T : ℝ≥0) (w : Ω) : ℝ :=
  U.state T w - U.state 0 w - ∫ r in Ioc (0 : ℝ) (T : ℝ), U.drift r.toNNReal w

/-- The genuine scalar canonical equation on a single event for all times. -/
def SatisfiesEquation (U : ScalarData P ℱ) : Prop :=
  ∀ᵐ w ∂P, ∀ T : ℝ≥0, U.residual T w = ∑ j, U.ito B hB hBa hind j T w

theorem quotient_equation (U : ℝ → ScalarData P ℱ) (l δ : ℝ)
    (h : ∀ s, SatisfiesEquation B hB hBa hind (U s)) :
    SatisfiesEquation B hB hBa hind (quotient U l δ) := by
  let L := U (l+δ)
  let R := U l
  have hi j : ∀ᵐ w ∂P, ∀ T,
      (quotient U l δ).ito B hB hBa hind j T w =
        δ⁻¹ * (L.ito B hB hBa hind j T w - R.ito B hB hBa hind j T w) := by
    let K := fun t w => L.noise j t w - R.noise j t w
    have hKa : StronglyAdapted ℱ K := fun t => (L.noise_adapted j t).sub (R.noise_adapted j t)
    have hKc : ∀ᵐ w ∂P, Continuous (fun t => K t w) :=
      ((L.noise_continuous j).and (R.noise_continuous j)).mono fun _ h => h.1.sub h.2
    filter_upwards [continuousLocalIto_const_mul (hB j) ℱ (hBa j) (hind j) K hKa hKc δ⁻¹,
      continuousLocalIto_sub (hB j) ℱ (hBa j) (hind j) (L.noise j) (R.noise j)
        (L.noise_adapted j) (R.noise_adapted j) (L.noise_continuous j) (R.noise_continuous j)] with w hm hs
    intro T
    exact (hm T).trans (congrArg (δ⁻¹ * ·) (hs T))
  filter_upwards [h (l+δ), h l, L.drift_continuous, R.drift_continuous, ae_all_iff.mpr hi] with w hL hR hLc hRc hiw
  intro T
  have hDL : IntegrableOn (fun r : ℝ => L.drift r.toNNReal w) (Ioc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hLc.comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hDR : IntegrableOn (fun r : ℝ => R.drift r.toNNReal w) (Ioc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hRc.comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hD : (∫ r in Ioc (0 : ℝ) (T : ℝ), (quotient U l δ).drift r.toNNReal w) =
      δ⁻¹ * ((∫ r in Ioc (0 : ℝ) (T : ℝ), L.drift r.toNNReal w) -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), R.drift r.toNNReal w)) := by
    rw [← integral_sub hDL hDR, ← integral_const_mul]
    rfl
  change (quotient U l δ).residual T w = ∑ j, (quotient U l δ).ito B hB hBa hind j T w
  rw [residual, hD, Finset.sum_congr rfl (fun j _ => hiw j T), ← Finset.mul_sum, Finset.sum_sub_distrib]
  have heL := hL T
  have heR := hR T
  change L.residual T w = _ at heL
  change R.residual T w = _ at heR
  rw [← heL, ← heR]
  unfold residual quotient ItoParameterDifferentiation.quotient
  dsimp only [L,R]
  ring

/-- Under simultaneous samplewise differentiation, the actual stochastic
equation differentiates on the same Brownian model. Only compact sample
path bounds are used to identify the stochastic derivative. -/
theorem differentiate_equation (U V : ℝ → ScalarData P ℱ) (l : ℝ)
    (hEq : ∀ s, SatisfiesEquation B hB hBa hind (U s))
    (hstate : IsParameterDerivative P (fun s => (U s).state) (fun s => (V s).state))
    (hdrift : IsParameterDerivative P (fun s => (U s).drift) (fun s => (V s).drift))
    (hnoise : ∀ j, IsParameterDerivative P (fun s => (U s).noise j) (fun s => (V s).noise j)) :
    SatisfiesEquation B hB hBa hind (V l) := by
  let Q n := quotient U l (differenceStep n)
  apply continuous_process_indistinguishable
  · filter_upwards [(V l).state_continuous, (V l).drift_continuous] with w hZ hD
    have hi := timeIntegralPrimitive_continuous (fun r : ℝ => (V l).drift r.toNNReal w)
      (fun s t => (hD.comp continuous_real_toNNReal).intervalIntegrable s t)
    exact (hZ.sub continuous_const).sub hi
  · have hc j := (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) ((V l).noise j)
      ((V l).noise_adapted j) ((V l).noise_continuous j)).2.1
    filter_upwards [ae_all_iff.mpr hc] with w hw
    exact continuous_finsetSum _ fun j _ => hw j
  · intro T
    have hIto j : TendstoInMeasure P (fun n => (Q n).ito B hB hBa hind j T) atTop ((V l).ito B hB hBa hind j T) :=
      continuousLocalIto_tendstoInMeasure_of_prefix_bound (hB j) ℱ (hBa j) (hind j)
        (fun n => (Q n).noise j) ((V l).noise j) (fun n => (Q n).noise_adapted j) ((V l).noise_adapted j)
        (fun n => (Q n).noise_continuous j) ((V l).noise_continuous j) T
        (((hnoise j).quotient_tendsto l).mono fun _ hw t _ => hw t)
        ((hnoise j).quotient_prefix_bound l T)
    obtain ⟨v, hv, h₀⟩ := (hIto 0).exists_seq_tendsto_ae
    have h₁v := (hIto 1).comp hv.tendsto_atTop
    obtain ⟨u, hu, h₁⟩ := h₁v.exists_seq_tendsto_ae
    have hU := hv.tendsto_atTop.comp hu.tendsto_atTop
    have hI := hdrift.integral_quotient_tendsto (fun s => (U s).drift_continuous) l T
    filter_upwards [h₀, h₁, hstate.quotient_tendsto l, hI,
      ae_all_iff.mpr (fun n : ℕ => quotient_equation B hB hBa hind U l (differenceStep n) hEq)]
      with w hj₀ hj₁ hS hD hR
    have hLeft : Tendsto (fun n => (Q (v (u n))).residual T w) atTop (𝓝 ((V l).residual T w)) :=
      (((hS T).sub (hS 0)).sub hD).comp hU
    have hRight : Tendsto (fun n => (Q (v (u n))).residual T w) atTop
        (𝓝 (∑ j, (V l).ito B hB hBa hind j T w)) := by
      simp_rw [show ∀ n, (Q (v (u n))).residual T w = ∑ j, (Q (v (u n))).ito B hB hBa hind j T w
        from fun n => hR _ T, Fin.sum_univ_two]
      exact (hj₀.comp hu.tendsto_atTop).add hj₁
    exact tendsto_nhds_unique hLeft hRight

end ScalarData

end SineBetaBKT.ItoParameterDifferentiation
