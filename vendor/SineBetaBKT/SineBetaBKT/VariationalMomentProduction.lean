module

public import SineBetaBKT.VariationalEvenMomentCutoff

/-! Moment production from bounded smooth cutoffs and actual canonical Itô
identities. No a priori moment of the evolved state is supplied. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open SineBetaBKT.VariationalMomentEstimate SineBetaBKT.VariationalEvenMomentCutoff

namespace SineBetaBKT.VariationalMomentProduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Time-horizon joint measurability uses only measurable sections and a.s.
continuous paths, with no state moment hypothesis. -/
lemma horizon_aestronglyMeasurable (H : ℝ≥0 → Ω → ℝ)
    (hHm : ∀ t, AEStronglyMeasurable (H t) P)
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) (T : ℝ≥0) :
    AEStronglyMeasurable (horizonIntegrand H T) (volume.prod P) := by
  apply aestronglyMeasurable_of_tendsto_ae atTop _ (predictableStepFunction_tendsto_ae H T hHc)
  intro n
  unfold predictableStepFunction
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  have hi : AEStronglyMeasurable (fun z : ℝ × Ω => H (uniformItoTime T n i) z.2)
      (volume.prod P) := (hHm _).comp_snd
  convert hi.indicator (measurable_fst (measurableSet_Ioc : MeasurableSet
    (Ioc (uniformItoTime T n i : ℝ) (uniformItoTime T n (i+1) : ℝ)))) using 1
  ext z
  by_cases hz : z.1 ∈ Ioc (uniformItoTime T n i : ℝ) (uniformItoTime T n (i+1) : ℝ)
  · simp [hz]
  · simp [hz]

/-- Uniform section first moments produce actual horizon integrability. -/
lemma horizon_integrable_of_uniformL1 (H : ℝ≥0 → Ω → ℝ)
    (hHm : ∀ t, AEStronglyMeasurable (H t) P)
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (hHi : ∀ t, Integrable (H t) P) (T : ℝ≥0) (C : ℝ)
    (hcap : ∀ t, t ≤ T → (∫ ω, ‖H t ω‖ ∂P) ≤ C) :
    Integrable (horizonIntegrand H T) (volume.prod P) := by
  have hm := horizon_aestronglyMeasurable H hHm hHc T
  have hinner (r : ℝ) : Integrable (fun ω => horizonIntegrand H T (r,ω)) P := by
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · simpa [horizonIntegrand, itoTimeWindow, hr] using hHi r.toNNReal
    · simp [horizonIntegrand, itoTimeWindow, hr]
  have hbound (r : ℝ) : (∫ ω, ‖horizonIntegrand H T (r,ω)‖ ∂P) ≤
      (Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => C) r := by
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · simpa [horizonIntegrand, itoTimeWindow, hr] using
        hcap r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    · simp [horizonIntegrand, itoTimeWindow, hr]
  have hci : Integrable ((Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const _)
  have hei : Integrable (fun r : ℝ => ∫ ω, ‖horizonIntegrand H T (r,ω)‖ ∂P) volume := by
    apply hci.mono' hm.norm.integral_prod_right'
    exact Eventually.of_forall fun r => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hbound r
  exact (integrable_prod_iff hm).mpr ⟨Eventually.of_forall hinner, hei⟩

lemma horizon_integral_section (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    (∫ r : ℝ, horizonIntegrand H T (r,ω)) = ∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω := by
  have he : (fun r : ℝ => horizonIntegrand H T (r,ω)) =
      (Ioc (0 : ℝ) (T : ℝ)).indicator (fun r => H r.toNNReal ω) := by
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · simp [horizonIntegrand, itoTimeWindow, hr]
    · simp [horizonIntegrand, itoTimeWindow, hr]
  rw [he, integral_indicator measurableSet_Ioc]

/-- Fubini for the literal finite-horizon time integral. -/
lemma integral_time_integral_eq (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hH : Integrable (horizonIntegrand H T) (volume.prod P)) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω) P ∧
    (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω) ∂P) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, H r.toNNReal ω ∂P) := by
  have hi := hH.integral_prod_right
  simp_rw [horizon_integral_section] at hi
  refine ⟨hi, ?_⟩
  have hs := integral_integral_swap (f := fun r ω => horizonIntegrand H T (r,ω)) hH
  simp_rw [horizon_integral_section] at hs
  rw [← hs]
  have he : (fun r : ℝ => ∫ ω, horizonIntegrand H T (r,ω) ∂P) =
      (Ioc (0 : ℝ) (T : ℝ)).indicator (fun r => ∫ ω, H r.toNNReal ω ∂P) := by
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · simp [horizonIntegrand, itoTimeWindow, hr]
    · simp [horizonIntegrand, itoTimeWindow, hr]
  rw [he, integral_indicator measurableSet_Ioc]

/-- The genuine canonical Itô terminal has zero expectation under its actual
product L² condition. -/
lemma canonicalIto_integral_zero
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hK : ∀ T, MemLp (horizonIntegrand K T) 2 (volume.prod P)) (T : ℝ≥0) :
    (∫ ω, continuousLocalIto hB ℱ hBa hind K hKa hKc T ω ∂P) = 0 := by
  have hm := MatrixBougerol.ContinuousPredictableL2.continuousLocalIto_martingale_of_memLp
    hB ℱ hBa hind K hKa hKc hK
  have hz := continuousLocalIto_zero_time hB ℱ hBa hind K hKa hKc
  have he := hm.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [Measure.restrict_univ] at he
  rw [← he]
  change (∫ ω, continuousLocalIto hB ℱ hBa hind K hKa hKc 0 ω ∂P) = 0
  rw [integral_congr_ae hz]
  simp



lemma integrable_and_mean_norm_of_growth (H F : Ω → ℝ)
    (hHm : AEStronglyMeasurable H P) (hFi : Integrable F P)
    (A B : ℝ) (hbound : ∀ᵐ ω ∂P, ‖H ω‖ ≤ A+B*F ω) :
    Integrable H P ∧ (∫ ω, ‖H ω‖ ∂P) ≤ A+B*(∫ ω, F ω ∂P) := by
  have hmajor := (integrable_const A).add (hFi.const_mul B)
  have hi := hmajor.mono' hHm hbound
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, A+B*F ω ∂P := integral_mono_ae hi.norm hmajor hbound
    _ = _ := by rw [integral_add (integrable_const A) (hFi.const_mul B), integral_const_mul]; simp

lemma horizon_integrable_of_growth
    (H F : ℝ≥0 → Ω → ℝ) (hHa : ∀ t, AEStronglyMeasurable (H t) P)
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) (hFi : ∀ t, Integrable (F t) P)
    (hcap : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t, t ≤ T → (∫ ω, F t ω ∂P) ≤ C)
    (A B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ A+B*F t ω) :
    (∀ t, Integrable (H t) P) ∧
    (∀ T, Integrable (horizonIntegrand H T) (volume.prod P)) := by
  have hh t := integrable_and_mean_norm_of_growth (H t) (F t) (hHa t) (hFi t) A B
    (hbound.mono fun _ h => h t)
  refine ⟨fun t => (hh t).1, fun T => ?_⟩
  obtain ⟨C, hC⟩ := hcap T
  apply horizon_integrable_of_uniformL1 H hHa hHc (fun t => (hh t).1) T (A+B*C)
  intro t ht
  exact (hh t).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC t ht) hB))

/-- The forcing's matching even moment supplies its second moment, rather
than assuming an extra L² input. -/
lemma memLp_two_of_even_moment (m : ℕ) (hm : 1 ≤ m) (F : Ω → ℝ)
    (hFm : AEStronglyMeasurable F P) (hFi : Integrable (fun ω => |F ω|^(2*m)) P) :
    MemLp F 2 P ∧ (∫ ω, F ω^2 ∂P) ≤ 1+(∫ ω, |F ω|^(2*m) ∂P) := by
  have hb (ω) : F ω^2 ≤ 1+|F ω|^(2*m) := by
    simpa only [sq_abs] using lower_power_le_one_add |F ω| (abs_nonneg _) 2 (2*m) (by omega)
  have hsq : Integrable (fun ω => F ω^2) P := by
    apply ((integrable_const (1 : ℝ)).add hFi).mono' (hFm.pow 2)
    exact Eventually.of_forall fun ω => by simpa only [Pi.pow_apply, Pi.add_apply, Real.norm_eq_abs, abs_sq] using hb ω
  refine ⟨(memLp_two_iff_integrable_sq hFm).mpr hsq, ?_⟩
  calc
    _ ≤ ∫ ω, 1+|F ω|^(2*m) ∂P := integral_mono hsq ((integrable_const (1 : ℝ)).add hFi) hb
    _ = _ := by rw [integral_add (integrable_const (1 : ℝ)) hFi]; simp

/-- Expected scalar Itô formula for a bounded smooth test, retaining the
actual canonical transformed diffusion and its genuine product-L² input. -/
theorem bounded_test_expectation
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (Z D : ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted ℱ Z)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (heq : ∀ᵐ ω ∂P, ∀ t, Z t ω-Z 0 ω-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t ω)
    (g dg ddg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : ∀ x, HasDerivAt dg (ddg x) x)
    (C A E : ℝ≥0) (hgb : ∀ x, ‖g x‖ ≤ (C : ℝ))
    (hd : ∀ x, ‖dg x‖ ≤ (A : ℝ)) (he : ∀ x, ‖ddg x‖ ≤ (E : ℝ))
    (hL : ∀ j T, MemLp (horizonIntegrand (fun t ω => dg (Z t ω)*K j t ω) T) 2 (volume.prod P))
    (hD : ∀ T, Integrable (horizonIntegrand (fun t ω => dg (Z t ω)*D t ω) T) (volume.prod P))
    (hQ : ∀ T, Integrable (horizonIntegrand
      (fun t ω => ddg (Z t ω)*(∑ j, K j t ω*K j t ω)) T) (volume.prod P)) (T : ℝ≥0) :
    (∫ ω, g (Z T ω) ∂P) = (∫ ω, g (Z 0 ω) ∂P)+
      (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, dg (Z r.toNNReal ω)*D r.toNNReal ω ∂P)+
      (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∫ ω, ddg (Z r.toNNReal ω)*(∑ j, K j r.toNNReal ω*K j r.toNNReal ω) ∂P) := by
  have hpath : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => D r.toNNReal ω) volume s t :=
    hDc.mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  obtain ⟨hLa, hLc, hIto⟩ :=
    MatrixBougerol.ScalarFiniteDriverContinuousIto.continuous_finite_driver_scalar_ito_C2
      B hB ℱ hBa hind hcross hjoint Z D hpath hZa hZc K hKa hKc
      (fun t => heq.mono fun _ h => h t) g dg ddg hgc hg hdg A E hd he
  let L := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j)
    (fun t ω => dg (Z t ω)*K j t ω) (hLa j) (hLc j)
  have hLi j : Integrable (L j T) P :=
    (MatrixBougerol.ContinuousPredictableL2.continuousLocalIto_memLp_of_memLp
      (hB j) ℱ (hBa j) (hind j) _ (hLa j) (hLc j) T (hL j T)).integrable (by norm_num)
  have hLzero j : (∫ ω, L j T ω ∂P) = 0 :=
    canonicalIto_integral_zero (hB j) ℱ (hBa j) (hind j) _ (hLa j) (hLc j) (hL j) T
  have hgi t : Integrable (fun ω => g (Z t ω)) P :=
    (integrable_const (C : ℝ)).mono'
      ((hgc.continuous.comp_stronglyMeasurable ((hZa t).mono (ℱ.le t))).aestronglyMeasurable)
      (Eventually.of_forall fun ω => hgb (Z t ω))
  obtain ⟨hDi, hDE⟩ := integral_time_integral_eq _ T (hD T)
  obtain ⟨hQi, hQE⟩ := integral_time_integral_eq _ T (hQ T)
  have hequal := integral_congr_ae (hIto.mono fun _ h => h T)
  change (∫ ω, g (Z T ω)-g (Z 0 ω) ∂P) =
    ∫ ω, (∑ j, L j T ω)+(∫ r in Ioc (0 : ℝ) (T : ℝ), dg (Z r.toNNReal ω)*D r.toNNReal ω)+
      (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
        ddg (Z r.toNNReal ω)*(∑ j, K j r.toNNReal ω*K j r.toNNReal ω)) ∂P at hequal
  simp_rw [Fin.sum_univ_two] at hequal hQi hQE ⊢
  have hs1 := integral_add (((hLi 0).add (hLi 1)).add hDi) (hQi.const_mul (1/2 : ℝ))
  have hs2 := integral_add ((hLi 0).add (hLi 1)) hDi
  have hs3 := integral_add (hLi 0) (hLi 1)
  simp only [Pi.add_apply] at hs1 hs2 hs3
  rw [integral_sub (hgi T) (hgi 0), hs1, hs2, hs3,
    integral_const_mul, hLzero 0, hLzero 1, hDE, hQE] at hequal
  linarith only [hequal]




lemma horizon_mean_profile_integrable (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hH : Integrable (horizonIntegrand H T) (volume.prod P)) :
    IntegrableOn (fun r : ℝ => ∫ ω, H r.toNNReal ω ∂P) (Ioc 0 (T : ℝ)) := by
  apply hH.integral_prod_left.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp [horizonIntegrand, itoTimeWindow, hr]

omit [IsProbabilityMeasure P] in
/-- Bounded cutoff profiles satisfy Grönwall before any unbounded state
moment is known. The cutoff-dependent cap disappears. -/
lemma bounded_profile_gronwall (G H Q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (A I C F : ℝ) (hA : 0 ≤ A) (hI : 0 ≤ I) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hG0 : ∀ t, t ≤ T → 0 ≤ ∫ ω, G t ω ∂P)
    (hcap : ∀ t, t ≤ T → (∫ ω, G t ω ∂P) ≤ A)
    (hGi : ∀ t, t ≤ T → IntegrableOn (fun r : ℝ => ∫ ω, G r.toNNReal ω ∂P) (Ioc 0 (t : ℝ)))
    (hHi : ∀ t, t ≤ T → IntegrableOn (fun r : ℝ => ∫ ω, H r.toNNReal ω ∂P) (Ioc 0 (t : ℝ)))
    (hQi : ∀ t, t ≤ T → IntegrableOn (fun r : ℝ => ∫ ω, Q r.toNNReal ω ∂P) (Ioc 0 (t : ℝ)))
    (hinit : (∫ ω, G 0 ω ∂P) ≤ I)
    (hid : ∀ t, t ≤ T → (∫ ω, G t ω ∂P) = (∫ ω, G 0 ω ∂P)+
      (∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω, H r.toNNReal ω ∂P)+
      (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω, Q r.toNNReal ω ∂P))
    (hmean : ∀ t, t ≤ T → (∫ ω, H t ω ∂P)+(1/2 : ℝ)*(∫ ω, Q t ω ∂P) ≤
      C*(∫ ω, G t ω ∂P)+F) :
    ∀ t, t ≤ T → (∫ ω, G t ω ∂P) ≤
      2*(I+(T : ℝ)*F)*Real.exp ((2*C+1)*(t : ℝ)) := by
  apply bounded_integral_gronwall (fun t => ∫ ω, G t ω ∂P) T (I+(T : ℝ)*F) C A
    (by positivity) hC hA hG0 hcap hGi
  intro t ht
  have hleft := integral_add (hHi t ht) ((hQi t ht).const_mul (1/2 : ℝ))
  have hright := integral_add ((hGi t ht).const_mul C) (integrable_const F)
  have hbound :
      (∫ r in Ioc (0 : ℝ) (t : ℝ), (∫ ω, H r.toNNReal ω ∂P)+(1/2 : ℝ)*(∫ ω, Q r.toNNReal ω ∂P)) ≤
      ∫ r in Ioc (0 : ℝ) (t : ℝ), C*(∫ ω, G r.toNNReal ω ∂P)+F := by
    apply integral_mono_ae ((hHi t ht).add ((hQi t ht).const_mul (1/2 : ℝ)))
      (((hGi t ht).const_mul C).add (integrable_const F))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hmean r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)
  rw [hleft, hright, integral_const_mul, integral_const_mul] at hbound
  have htime : (∫ _r in Ioc (0 : ℝ) (t : ℝ), F) = F*(t : ℝ) := by
    simp [Real.volume_real_Ioc_of_le t.coe_nonneg, mul_comm]
  rw [htime] at hbound
  have htf := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ T from ht) hF
  rw [hid t ht]
  nlinarith only [hbound,hinit,htf]
/-- Finite-prefix moment regularity, intended here for the already produced
lower-order forcing processes, not as a premise on the unknown state. -/
def HasUniformPowerMoment (H : ℝ≥0 → Ω → ℝ) (p : ℕ) : Prop :=
  (∀ t, Integrable (fun ω => |H t ω|^p) P) ∧
    ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, |H t ω|^p ∂P) ≤ C

lemma HasUniformPowerMoment.second (H : ℝ≥0 → Ω → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hHm : ∀ t, AEStronglyMeasurable (H t) P) (hH : HasUniformPowerMoment (P := P) H (2*m)) :
    (∀ t, MemLp (H t) 2 P) ∧
    (∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, H t ω^2 ∂P) ≤ C) := by
  have hh t := memLp_two_of_even_moment m hm (H t) (hHm t) (hH.1 t)
  refine ⟨fun t => (hh t).1, fun T => ?_⟩
  obtain ⟨C, hC, hc⟩ := hH.2 T
  refine ⟨1+C, by positivity, fun t ht => (hh t).2.trans ?_⟩
  linarith [hc t ht]

/-- The cutoff generator coefficient for two drivers. -/
def evenMomentRate (m : ℕ) (M : ℝ) : ℝ :=
  (2*m : ℝ)*(M+1)+6*(2*m : ℝ)^2*(M^2+1)

lemma evenMomentRate_nonneg (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : 0 ≤ evenMomentRate m M := by
  unfold evenMomentRate
  positivity

section CutoffInputs
variable
    (ℱ : Filtration ℝ≥0 mΩ) (Z D : ℝ≥0 → Ω → ℝ)
    (hZa : StronglyAdapted ℱ Z) (hDa : StronglyAdapted ℱ D)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (b : ℝ≥0 → Ω → ℝ) (c : Fin 2 → ℝ≥0 → Ω → ℝ)
    (hca : ∀ j, StronglyAdapted ℱ (c j))
    (m : ℕ) (hm : 1 ≤ m) (M : ℝ) (hM : 0 ≤ M)
    (hb : HasUniformPowerMoment (P := P) b (2*m))
    (hc : ∀ j, HasUniformPowerMoment (P := P) (c j) (2*m))
    (hDgrowth : ∀ᵐ ω ∂P, ∀ t, ‖D t ω‖ ≤ M*‖Z t ω‖+‖b t ω‖)
    (hKgrowth : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ M*‖Z t ω‖+‖c j t ω‖)

include hZa hDa hZc hDc hKa hKc hca hm hM hb hc hDgrowth hKgrowth in
/-- All actual transformed-integral inputs are produced from matching forcing
moments. No evolved-state moment is required. -/
lemma cutoff_integral_inputs (ε : ℝ) (hε : 0 < ε) :
    (∀ j T, MemLp (horizonIntegrand
      (fun t ω => powerCutoffDeriv (2*m) ε (Z t ω)*K j t ω) T) 2 (volume.prod P)) ∧
    (∀ T, Integrable (horizonIntegrand
      (fun t ω => powerCutoffDeriv (2*m) ε (Z t ω)*D t ω) T) (volume.prod P)) ∧
    (∀ T, Integrable (horizonIntegrand
      (fun t ω => powerCutoffSecond (2*m) ε (Z t ω)*(∑ j, K j t ω*K j t ω)) T) (volume.prod P)) ∧
    (∀ t, Integrable (fun ω => powerCutoffDeriv (2*m) ε (Z t ω)*D t ω) P) ∧
    (∀ t, Integrable (fun ω => powerCutoffSecond (2*m) ε (Z t ω)*(∑ j, K j t ω*K j t ω)) P) := by
  have hdgc := powerCutoffDeriv_continuous m ε hε.le
  have hddgc := powerCutoffSecond_continuous m ε hε.le
  have hLa j : StronglyAdapted ℱ (fun t ω => powerCutoffDeriv (2*m) ε (Z t ω)*K j t ω) :=
    fun t => (hdgc.comp_stronglyMeasurable (hZa t)).mul (hKa j t)
  have hLc j : ∀ᵐ ω ∂P, Continuous (fun t => powerCutoffDeriv (2*m) ε (Z t ω)*K j t ω) :=
    (hZc.and (hKc j)).mono fun _ h => (hdgc.comp h.1).mul h.2
  have hc2 j := HasUniformPowerMoment.second (c j) m hm
    (fun t => ((hca j t).mono (ℱ.le t)).aestronglyMeasurable) (hc j)
  have hLbound j : ∀ᵐ ω ∂P, ∀ t,
      (powerCutoffDeriv (2*m) ε (Z t ω)*K j t ω)^2 ≤
        (2*((2*m : ℝ)*(1+ε⁻¹))^2)*(c j t ω)^2+2*(M*(2*m : ℝ)*ε⁻¹)^2 := by
    filter_upwards [hKgrowth j] with ω hk
    intro t
    have hh := norm_cutoff_noise_growth m hm ε (Z t ω) (K j t ω) (c j t ω) M hε hM (hk t)
    rw [add_comm] at hh
    exact SineBetaBKT.VariationalFourthMoment.norm_linear_growth_sq _ _ _ _ hh
  have hLprod j := SineBetaBKT.VariationalFourthMoment.linear_square_growth_moments ℱ
    (fun t ω => powerCutoffDeriv (2*m) ε (Z t ω)*K j t ω) (c j)
    (hLa j) (hLc j) (hc2 j).1 (hc2 j).2 _ _ (by positivity) (by positivity) (hLbound j)
  have hDam t : AEStronglyMeasurable (fun ω => powerCutoffDeriv (2*m) ε (Z t ω)*D t ω) P :=
    (((hdgc.comp_stronglyMeasurable (hZa t)).mul (hDa t)).mono (ℱ.le t)).aestronglyMeasurable
  have hDac : ∀ᵐ ω ∂P, Continuous (fun t => powerCutoffDeriv (2*m) ε (Z t ω)*D t ω) :=
    (hZc.and hDc).mono fun _ h => (hdgc.comp h.1).mul h.2
  have hDbound : ∀ᵐ ω ∂P, ∀ t, ‖powerCutoffDeriv (2*m) ε (Z t ω)*D t ω‖ ≤
      (2*m : ℝ)*(M+1)*ε⁻¹+(2*m : ℝ)*|b t ω|^(2*m) := by
    filter_upwards [hDgrowth] with ω hd
    intro t
    exact (norm_cutoff_drift_growth m hm ε (Z t ω) (D t ω) (b t ω) M hε.le hM (hd t)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (powerCutoff_le_inv m ε (Z t ω) hε) (by positivity)) le_rfl)
  have hDprod := horizon_integrable_of_growth
    (fun t ω => powerCutoffDeriv (2*m) ε (Z t ω)*D t ω) (fun t ω => |b t ω|^(2*m))
    hDam hDac hb.1 (fun T => by obtain ⟨C,_,hC⟩ := hb.2 T; exact ⟨C,hC⟩)
    _ _ (by positivity) hDbound
  have hQam t : AEStronglyMeasurable
      (fun ω => powerCutoffSecond (2*m) ε (Z t ω)*(∑ j, K j t ω*K j t ω)) P :=
    (((hddgc.comp_stronglyMeasurable (hZa t)).mul
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hKa j t).mul (hKa j t))).mono (ℱ.le t)).aestronglyMeasurable
  have hQac : ∀ᵐ ω ∂P, Continuous
      (fun t => powerCutoffSecond (2*m) ε (Z t ω)*(∑ j, K j t ω*K j t ω)) := by
    filter_upwards [hZc, ae_all_iff.mpr hKc] with ω hz hk
    exact (hddgc.comp hz).mul (continuous_finsetSum _ fun j _ => (hk j).mul (hk j))
  have hQbound : ∀ᵐ ω ∂P, ∀ t,
      ‖powerCutoffSecond (2*m) ε (Z t ω)*(∑ j, K j t ω*K j t ω)‖ ≤
        12*(2*m : ℝ)^2*(M^2+1)*ε⁻¹+6*(2*m : ℝ)^2*(|c 0 t ω|^(2*m)+|c 1 t ω|^(2*m)) := by
    filter_upwards [ae_all_iff.mpr hKgrowth] with ω hk
    intro t
    have h0 := norm_cutoff_diffusion_growth m hm ε (Z t ω) (K 0 t ω) (c 0 t ω) M hε.le (hk 0 t)
    have h1 := norm_cutoff_diffusion_growth m hm ε (Z t ω) (K 1 t ω) (c 1 t ω) M hε.le (hk 1 t)
    have hgb := mul_le_mul_of_nonneg_left (powerCutoff_le_inv m ε (Z t ω) hε)
      (show 0 ≤ 12*(2*m : ℝ)^2*(M^2+1) by positivity)
    rw [Fin.sum_univ_two, mul_add]
    have hn := norm_add_le
      (powerCutoffSecond (2*m) ε (Z t ω)*(K 0 t ω*K 0 t ω))
      (powerCutoffSecond (2*m) ε (Z t ω)*(K 1 t ω*K 1 t ω))
    simp only [← pow_two] at hn ⊢
    nlinarith only [h0,h1,hgb,hn]
  have hFi t : Integrable (fun ω => |c 0 t ω|^(2*m)+|c 1 t ω|^(2*m)) P := ((hc 0).1 t).add ((hc 1).1 t)
  have hFcap : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t, t ≤ T →
      (∫ ω, |c 0 t ω|^(2*m)+|c 1 t ω|^(2*m) ∂P) ≤ C := by
    intro T
    obtain ⟨C0,_,hc0⟩ := (hc 0).2 T
    obtain ⟨C1,_,hc1⟩ := (hc 1).2 T
    refine ⟨C0+C1, fun t ht => ?_⟩
    rw [integral_add ((hc 0).1 t) ((hc 1).1 t)]
    exact add_le_add (hc0 t ht) (hc1 t ht)
  have hQprod := horizon_integrable_of_growth _ _ hQam hQac hFi hFcap _ _ (by positivity) hQbound
  exact ⟨fun j => (hLprod j).2.2, hDprod.2, hQprod.2, hDprod.1, hQprod.1⟩


include hZa hm hM hb hc hDgrowth hKgrowth in
lemma cutoff_generator_mean_bound (ε : ℝ) (hε : 0 < ε)
    (hDi : ∀ t, Integrable (fun ω => powerCutoffDeriv (2*m) ε (Z t ω)*D t ω) P)
    (hQi : ∀ t, Integrable (fun ω => powerCutoffSecond (2*m) ε (Z t ω)*(∑ j, K j t ω*K j t ω)) P)
    (t : ℝ≥0) :
    (∫ ω, powerCutoffDeriv (2*m) ε (Z t ω)*D t ω ∂P)+
      (1/2 : ℝ)*(∫ ω, powerCutoffSecond (2*m) ε (Z t ω)*(∑ j, K j t ω*K j t ω) ∂P) ≤
    evenMomentRate m M*(∫ ω, powerCutoff (2*m) ε (Z t ω) ∂P)+
      (2*m : ℝ)*(∫ ω, |b t ω|^(2*m) ∂P)+
      3*(2*m : ℝ)^2*((∫ ω, |c 0 t ω|^(2*m) ∂P)+(∫ ω, |c 1 t ω|^(2*m) ∂P)) := by
  have hgi : Integrable (fun ω => powerCutoff (2*m) ε (Z t ω)) P := by
    apply (integrable_const ε⁻¹).mono'
      (((powerCutoff_contDiff m ε hε.le).continuous.comp_stronglyMeasurable
        ((hZa t).mono (ℱ.le t))).aestronglyMeasurable)
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (powerCutoff_nonneg m ε (Z t ω) hε.le)]
      exact powerCutoff_le_inv m ε (Z t ω) hε
  have hDmean : (∫ ω, powerCutoffDeriv (2*m) ε (Z t ω)*D t ω ∂P) ≤
      (2*m : ℝ)*(M+1)*(∫ ω, powerCutoff (2*m) ε (Z t ω) ∂P)+
        (2*m : ℝ)*(∫ ω, |b t ω|^(2*m) ∂P) := by
    calc
      _ ≤ ∫ ω, (2*m : ℝ)*(M+1)*powerCutoff (2*m) ε (Z t ω)+(2*m : ℝ)*|b t ω|^(2*m) ∂P := by
        apply integral_mono_ae (hDi t) ((hgi.const_mul _).add ((hb.1 t).const_mul _))
        filter_upwards [hDgrowth] with ω hd
        exact (Real.le_norm_self _).trans (norm_cutoff_drift_growth m hm ε (Z t ω) (D t ω) (b t ω) M hε.le hM (hd t))
      _ = _ := by rw [integral_add (hgi.const_mul _) ((hb.1 t).const_mul _), integral_const_mul, integral_const_mul]
  have hQpoint : ∀ᵐ ω ∂P, powerCutoffSecond (2*m) ε (Z t ω)*(∑ j, K j t ω*K j t ω) ≤
      12*(2*m : ℝ)^2*(M^2+1)*powerCutoff (2*m) ε (Z t ω)+
        6*(2*m : ℝ)^2*(|c 0 t ω|^(2*m)+|c 1 t ω|^(2*m)) := by
    filter_upwards [ae_all_iff.mpr hKgrowth] with ω hk
    have h0 := norm_cutoff_diffusion_growth m hm ε (Z t ω) (K 0 t ω) (c 0 t ω) M hε.le (hk 0 t)
    have h1 := norm_cutoff_diffusion_growth m hm ε (Z t ω) (K 1 t ω) (c 1 t ω) M hε.le (hk 1 t)
    rw [Fin.sum_univ_two, mul_add]
    have ha0 := Real.le_norm_self (powerCutoffSecond (2*m) ε (Z t ω)*(K 0 t ω)^2)
    have ha1 := Real.le_norm_self (powerCutoffSecond (2*m) ε (Z t ω)*(K 1 t ω)^2)
    simp only [← pow_two]
    nlinarith only [h0,h1,ha0,ha1]
  have hQmean : (∫ ω, powerCutoffSecond (2*m) ε (Z t ω)*(∑ j, K j t ω*K j t ω) ∂P) ≤
      12*(2*m : ℝ)^2*(M^2+1)*(∫ ω, powerCutoff (2*m) ε (Z t ω) ∂P)+
        6*(2*m : ℝ)^2*((∫ ω, |c 0 t ω|^(2*m) ∂P)+(∫ ω, |c 1 t ω|^(2*m) ∂P)) := by
    calc
      _ ≤ ∫ ω, 12*(2*m : ℝ)^2*(M^2+1)*powerCutoff (2*m) ε (Z t ω)+
          6*(2*m : ℝ)^2*(|c 0 t ω|^(2*m)+|c 1 t ω|^(2*m)) ∂P :=
        integral_mono_ae (hQi t) ((hgi.const_mul _).add ((((hc 0).1 t).add ((hc 1).1 t)).const_mul _)) hQpoint
      _ = _ := by
        have hsumI : Integrable (fun ω => |c 0 t ω|^(2*m)+|c 1 t ω|^(2*m)) P :=
          ((hc 0).1 t).add ((hc 1).1 t)
        rw [integral_add (hgi.const_mul _) (hsumI.const_mul _),
          integral_const_mul, integral_const_mul, integral_add ((hc 0).1 t) ((hc 1).1 t)]
  unfold evenMomentRate
  nlinarith only [hDmean,hQmean]


include hZa hDa hZc hDc hKa hKc hca hm hM hb hc hDgrowth hKgrowth in
/-- Uniform even-power cutoff estimate. Every state-integrability assertion
used here concerns a bounded cutoff, never the unbounded state. -/
theorem cutoff_even_moment_bound
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (heq : ∀ᵐ ω ∂P, ∀ t, Z t ω-Z 0 ω-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t ω)
    (hZi : Integrable (fun ω => Z 0 ω^(2*m)) P)
    (T : ℝ≥0) (Bb Cc : ℝ) (hBb : 0 ≤ Bb) (hCc : 0 ≤ Cc)
    (hbcap : ∀ t, t ≤ T → (∫ ω, |b t ω|^(2*m) ∂P) ≤ Bb)
    (hccap : ∀ j t, t ≤ T → (∫ ω, |c j t ω|^(2*m) ∂P) ≤ Cc)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ t, t ≤ T → (∫ ω, powerCutoff (2*m) ε (Z t ω) ∂P) ≤
      2*((∫ ω, Z 0 ω^(2*m) ∂P)+(T : ℝ)*((2*m : ℝ)*Bb+6*(2*m : ℝ)^2*Cc))*
        Real.exp ((2*evenMomentRate m M+1)*(t : ℝ)) := by
  obtain ⟨hL, hD, hQ, hDi, hQi⟩ := cutoff_integral_inputs ℱ Z D hZa hDa hZc hDc K hKa hKc
    b c hca m hm M hM hb hc hDgrowth hKgrowth ε hε
  let G := fun t ω => powerCutoff (2*m) ε (Z t ω)
  let H := fun t ω => powerCutoffDeriv (2*m) ε (Z t ω)*D t ω
  let Q := fun t ω => powerCutoffSecond (2*m) ε (Z t ω)*(∑ j, K j t ω*K j t ω)
  have hgc := (powerCutoff_contDiff m ε hε.le).continuous
  have hGm t : AEStronglyMeasurable (G t) P :=
    (hgc.comp_stronglyMeasurable ((hZa t).mono (ℱ.le t))).aestronglyMeasurable
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := hZc.mono fun _ h => hgc.comp h
  have hGb (t) (ω) : ‖G t ω‖ ≤ ε⁻¹ := by
    rw [Real.norm_of_nonneg (powerCutoff_nonneg m ε (Z t ω) hε.le)]
    exact powerCutoff_le_inv m ε (Z t ω) hε
  have hGi t : Integrable (G t) P := (integrable_const ε⁻¹).mono' (hGm t) (Eventually.of_forall (hGb t))
  have hGcap t : (∫ ω, G t ω ∂P) ≤ ε⁻¹ := by
    have hh := integral_mono (hGi t) (integrable_const ε⁻¹) fun ω => (Real.le_norm_self _).trans (hGb t ω)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hh
  have hGprod S : Integrable (horizonIntegrand G S) (volume.prod P) :=
    horizon_integrable_of_uniformL1 G hGm hGc hGi S ε⁻¹ (fun t _ => by
      have hh := integral_mono (hGi t).norm (integrable_const ε⁻¹) (hGb t)
      simpa using hh)
  have hinit : (∫ ω, G 0 ω ∂P) ≤ ∫ ω, Z 0 ω^(2*m) ∂P :=
    integral_mono (hGi 0) hZi (fun ω => powerCutoff_le_power m ε (Z 0 ω) hε.le)
  have hid (t : ℝ≥0) : (∫ ω, G t ω ∂P) = (∫ ω, G 0 ω ∂P)+
      (∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω, H r.toNNReal ω ∂P)+
      (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω, Q r.toNNReal ω ∂P) := by
    exact bounded_test_expectation B hB ℱ hBa hind hcross hjoint Z D hZa hZc hDc K hKa hKc heq
      (powerCutoff (2*m) ε) (powerCutoffDeriv (2*m) ε) (powerCutoffSecond (2*m) ε)
      ((powerCutoff_contDiff m ε hε.le).of_le (by simp))
      (fun x => powerCutoff_hasDerivAt m ε x hε.le)
      (fun x => powerCutoffDeriv_hasDerivAt m hm ε x hε.le)
      ⟨ε⁻¹, by positivity⟩ ⟨(2*m : ℝ)*(1+ε⁻¹), by positivity⟩
      ⟨3*(2*m : ℝ)^2*(1+ε⁻¹), by positivity⟩
      (fun x => by rw [Real.norm_of_nonneg (powerCutoff_nonneg m ε x hε.le)]; exact powerCutoff_le_inv m ε x hε)
      (fun x => norm_powerCutoffDeriv_bound m ε x hε)
      (fun x => norm_powerCutoffSecond_bound m hm ε x hε) hL hD hQ t
  have hmean t (ht : t ≤ T) : (∫ ω, H t ω ∂P)+(1/2 : ℝ)*(∫ ω, Q t ω ∂P) ≤
      evenMomentRate m M*(∫ ω, G t ω ∂P)+((2*m : ℝ)*Bb+6*(2*m : ℝ)^2*Cc) := by
    have hh := cutoff_generator_mean_bound ℱ Z D hZa K b c m hm M hM hb hc
      hDgrowth hKgrowth ε hε hDi hQi t
    have hbB := mul_le_mul_of_nonneg_left (hbcap t ht) (show 0 ≤ (2*m : ℝ) by positivity)
    have hcB := mul_le_mul_of_nonneg_left (add_le_add (hccap 0 t ht) (hccap 1 t ht))
      (show 0 ≤ 3*(2*m : ℝ)^2 by positivity)
    dsimp only [G,H,Q]
    nlinarith only [hh,hbB,hcB]
  exact bounded_profile_gronwall G H Q T ε⁻¹ (∫ ω, Z 0 ω^(2*m) ∂P)
    (evenMomentRate m M) ((2*m : ℝ)*Bb+6*(2*m : ℝ)^2*Cc)
    (by positivity) (integral_nonneg fun ω => even_power_nonneg m _) (evenMomentRate_nonneg m M hM)
    (by positivity) (fun _ _ => integral_nonneg fun ω => powerCutoff_nonneg m ε _ hε.le)
    (fun t _ => hGcap t) (fun t _ => horizon_mean_profile_integrable G t (hGprod t))
    (fun t _ => horizon_mean_profile_integrable H t (hD t))
    (fun t _ => horizon_mean_profile_integrable Q t (hQ t)) hinit (fun t _ => hid t) hmean


include hZa hDa hZc hDc hKa hKc hca hm hM hb hc hDgrowth hKgrowth in
/-- Finite-horizon moments of every even order are produced from the matching
initial and additive-forcing moments, with no prior state-moment assumption.
The proof uses the actual canonical Itô equation and bounded smooth cutoffs. -/
theorem scalar_even_moment_bound
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (heq : ∀ᵐ ω ∂P, ∀ t, Z t ω-Z 0 ω-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t ω)
    (hZi : Integrable (fun ω => Z 0 ω^(2*m)) P)
    (T : ℝ≥0) (Bb Cc : ℝ) (hBb : 0 ≤ Bb) (hCc : 0 ≤ Cc)
    (hbcap : ∀ t, t ≤ T → (∫ ω, |b t ω|^(2*m) ∂P) ≤ Bb)
    (hccap : ∀ j t, t ≤ T → (∫ ω, |c j t ω|^(2*m) ∂P) ≤ Cc)
 :
    ∀ t, t ≤ T → Integrable (fun ω => Z t ω^(2*m)) P ∧
      (∫ ω, Z t ω^(2*m) ∂P) ≤
        2*((∫ ω, Z 0 ω^(2*m) ∂P)+(T : ℝ)*((2*m : ℝ)*Bb+6*(2*m : ℝ)^2*Cc))*
          Real.exp ((2*evenMomentRate m M+1)*(t : ℝ)) := by
  have hcut := cutoff_even_moment_bound ℱ Z D hZa hDa hZc hDc K hKa hKc
    b c hca m hm M hM hb hc hDgrowth hKgrowth B hB hBa hind hcross hjoint heq hZi
    T Bb Cc hBb hCc hbcap hccap
  intro t ht
  have hε (n : ℕ) : 0 < 1/((n : ℝ)+1) := by positivity
  have hi (n : ℕ) : Integrable (fun ω => powerCutoff (2*m) (1/((n : ℝ)+1)) (Z t ω)) P := by
    apply (integrable_const (1/((n : ℝ)+1))⁻¹).mono'
      ((((powerCutoff_contDiff m _ (hε n).le).continuous).comp_stronglyMeasurable
        ((hZa t).mono (ℱ.le t))).aestronglyMeasurable)
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (powerCutoff_nonneg m _ _ (hε n).le)]
      exact powerCutoff_le_inv m _ _ (hε n)
  have hZ0nonneg : 0 ≤ ∫ ω, Z 0 ω^(2*m) ∂P := integral_nonneg fun ω => even_power_nonneg m _
  exact nonnegative_integral_limit _ _ hi
    (fun n ω => powerCutoff_nonneg m _ _ (hε n).le) (fun ω => even_power_nonneg m _)
    (Eventually.of_forall fun ω => powerCutoff_tendsto m (Z t ω)) _
    (by positivity)
    (fun n => hcut _ (hε n) t ht)


include hZa hDa hZc hDc hKa hKc hca hm hM hb hc hDgrowth hKgrowth in
/-- Qualitative finite-prefix even moments for the genuine state, produced
from corresponding forcing moments and the actual canonical residual. -/
theorem scalar_hasUniform_even_moment
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (heq : ∀ᵐ ω ∂P, ∀ t, Z t ω-Z 0 ω-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t ω)
    (hZi : Integrable (fun ω => Z 0 ω^(2*m)) P)
 :
    HasUniformPowerMoment (P := P) Z (2*m) := by
  have hlocal (T : ℝ≥0) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t, t ≤ T →
      Integrable (fun ω => |Z t ω|^(2*m)) P ∧ (∫ ω, |Z t ω|^(2*m) ∂P) ≤ A := by
    obtain ⟨Bb,hBb,hbcap⟩ := hb.2 T
    obtain ⟨C0,hC0,hc0⟩ := (hc 0).2 T
    obtain ⟨C1,hC1,hc1⟩ := (hc 1).2 T
    have hccap : ∀ j t, t ≤ T → (∫ ω, |c j t ω|^(2*m) ∂P) ≤ C0+C1 := by
      intro j t ht
      fin_cases j
      · change (∫ ω, |c 0 t ω|^(2*m) ∂P) ≤ C0+C1
        linarith [hc0 t ht]
      · change (∫ ω, |c 1 t ω|^(2*m) ∂P) ≤ C0+C1
        linarith [hc1 t ht]
    have hest := scalar_even_moment_bound ℱ Z D hZa hDa hZc hDc K hKa hKc b c hca m hm M hM
      hb hc hDgrowth hKgrowth B hB hBa hind hcross hjoint heq hZi T Bb (C0+C1)
      hBb (by positivity) hbcap hccap
    let J := (∫ ω, Z 0 ω^(2*m) ∂P)+(T : ℝ)*((2*m : ℝ)*Bb+6*(2*m : ℝ)^2*(C0+C1))
    let rate := 2*evenMomentRate m M+1
    have hJ : 0 ≤ J := by
      have hi : 0 ≤ ∫ ω, Z 0 ω^(2*m) ∂P := integral_nonneg fun ω => even_power_nonneg m _
      dsimp only [J]
      positivity
    have hr : 0 ≤ rate := by dsimp only [rate]; have := evenMomentRate_nonneg m M hM; positivity
    refine ⟨2*J*Real.exp (rate*(T : ℝ)), by positivity, fun t ht => ?_⟩
    have hh := hest t ht
    simp only [abs_even_power]
    refine ⟨hh.1, hh.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ T from ht) hr)) (by positivity)
  refine ⟨fun t => ?_, fun T => ?_⟩
  · obtain ⟨A,_,hA⟩ := hlocal t
    exact (hA t le_rfl).1
  · obtain ⟨A,hA,hcapA⟩ := hlocal T
    exact ⟨A,hA,fun t ht => (hcapA t ht).2⟩

end CutoffInputs

end SineBetaBKT.VariationalMomentProduction
