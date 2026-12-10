module

public import SineBetaBKT.PhaseRestartScalarUniqueness
public import SineBetaBKT.PhaseItoSourceTime

/-! The source character expectation derivative follows from an actual scalar
source equation only on the unit interval. A bounded canonical residual
extension avoids assuming any global clamped equation or initial moments. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.PhaseRestartScalarUniqueness
open SineBetaBKT.Fourier

namespace SineBetaBKT.PhaseIto
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem hasDerivAt_character_of_finite_source
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => B j t w-B j s w) (borel ℝ)) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun w => B i t w-B i s w) (fun w => B j t w-B j s w) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => (B i t w-B i s w, B j t w-B j s w)) inferInstance) (ℱ s) P)
    (a x : ℝ) (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    (heq : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ 1 → Y t w-Y 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w)) =
      ∑ j, scalarSourceIto B hB ℱ hBa hind Y hYa hYc j t w)
    (T : ℝ≥0) (hT0 : 0 < T) (hT1 : T < 1) (n : ℤ) :
    HasDerivAt (fun t : ℝ => ∫ w, phaseCharacter n (Y t.toNNReal w) ∂P)
      (∫ w, phaseItoGenerator a (x*Real.exp (a*((T : ℝ)-1)/2)) n (Y T w) ∂P) (T : ℝ) := by
  let V := fun t w => Y (min t 1) w
  have hVa : StronglyAdapted ℱ V := fun t => (hYa (min t 1)).mono (ℱ.mono (min_le_left _ _))
  have hVc : ∀ᵐ w ∂P, Continuous (fun t => V t w) :=
    hYc.mono fun _ hc => hc.comp (continuous_id.min continuous_const)
  let D := fun (t : ℝ≥0) w => SineBetaPhaseFinite.forcing a x ((min t 1 : ℝ≥0) : ℝ)-a*Real.sin (V t w)
  have hDa : StronglyAdapted ℱ D := fun t => stronglyMeasurable_const.sub
    ((Real.continuous_sin.comp_stronglyMeasurable (hVa t)).const_mul a)
  have hDc : ∀ᵐ w ∂P, Continuous (fun t => D t w) := hVc.mono fun w hc => by
    have hf : Continuous (fun t : ℝ≥0 => forcing a x ((min t 1 : ℝ≥0) : ℝ)) :=
      (lipschitz_forcing a x).continuous.comp
        (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
    convert hf.sub ((Real.continuous_sin.comp hc).const_mul a) using 1
    funext t
    rfl
  let K := fun j t w => restartPhaseNoise j (V t w)
  have hKa j : StronglyAdapted ℱ (K j) := fun t => (continuous_restartPhaseNoise j).comp_stronglyMeasurable (hVa t)
  have hKc j : ∀ᵐ w ∂P, Continuous (fun t => K j t w) := hVc.mono fun _ hc => (continuous_restartPhaseNoise j).comp hc
  let I := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hIa j := (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)).1
  have hIc j := (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)).2.1
  let U := fun t w => Y 0 w+adaptedTimePrimitive D t w+I 0 t w+I 1 t w
  have hUa : StronglyAdapted ℱ U := fun t =>
    ((((hYa 0).mono (ℱ.mono bot_le)).add (adaptedTimePrimitive_stronglyAdapted ℱ D hDa t)).add (hIa 0 t)).add (hIa 1 t)
  have hUc : ∀ᵐ w ∂P, Continuous (fun t => U t w) := by
    filter_upwards [(adaptedTimePrimitive_spec P D hDc).2, hIc 0, hIc 1] with w hd h0 h1
    exact ((continuous_const.add hd).add h0).add h1
  have hU0 : U 0 =ᵐ[P] Y 0 := by
    filter_upwards [continuousLocalIto_zero_time (hB 0) ℱ (hBa 0) (hind 0) _ (hKa 0) (hKc 0),
      continuousLocalIto_zero_time (hB 1) ℱ (hBa 1) (hind 1) _ (hKa 1) (hKc 1)] with w h0 h1
    change I 0 0 w = 0 at h0
    change I 1 0 w = 0 at h1
    change Y 0 w+adaptedTimePrimitive D 0 w+I 0 0 w+I 1 0 w = Y 0 w
    rw [congrFun (adaptedTimePrimitive_zero D) w]
    change Y 0 w+0+I 0 0 w+I 1 0 w = Y 0 w
    rw [h0,h1]; ring
  have hUI (s : ℝ≥0) : (fun w => U s w-U 0 w-
      ∫ r in Ioc (0 : ℝ) (s : ℝ), D r.toNNReal w) =ᵐ[P] (fun w => ∑ j, I j s w) := by
    filter_upwards [(adaptedTimePrimitive_spec P D hDc).1, hU0] with w hd h0
    change U 0 w = Y 0 w at h0
    rw [h0, Fin.sum_univ_two]
    change Y 0 w+adaptedTimePrimitive D s w+I 0 s w+I 1 s w-Y 0 w-_ = _
    rw [hd s]; ring
  have hlocal j := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
    (hB j) ℱ (hBa j) (hind j) (K j) (fun t w => restartPhaseNoise j (Y t w))
    (hKa j) (fun t => (continuous_restartPhaseNoise j).comp_stronglyMeasurable (hYa t))
    (hKc j) (hYc.mono fun _ hc => (continuous_restartPhaseNoise j).comp hc)
  have hUY : ∀ᵐ w ∂P, ∀ s : ℝ≥0, s ≤ 1 → U s w = Y s w := by
    filter_upwards [heq, (adaptedTimePrimitive_spec P D hDc).1, ae_all_iff.2 hlocal] with w he hd hl
    intro s hs
    have hDint : (∫ r in Ioc (0 : ℝ) (s : ℝ), D r.toNNReal w) =
        ∫ r in Ioc (0 : ℝ) (s : ℝ), a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hr1 : r.toNNReal ≤ 1 := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hs
      dsimp only [D, V]
      rw [min_eq_left hr1]
      unfold SineBetaPhaseFinite.forcing
      rw [Real.coe_toNNReal _ hr.1.le,
        clampClock_eq ⟨(le_of_lt hr.1), hr.2.trans (show (s : ℝ) ≤ 1 from hs)⟩]
    have hI j : I j s w = scalarSourceIto B hB ℱ hBa hind Y hYa hYc j s w :=
      hl j s (fun r hr => by dsimp [K,V]; rw [min_eq_left (hr.trans hs)]) s le_rfl
    have hh := he s hs
    rw [Fin.sum_univ_two] at hh
    change Y 0 w+adaptedTimePrimitive D s w+I 0 s w+I 1 s w = Y s w
    rw [hd s, hDint, hI 0, hI 1]
    linarith
  let Cb : ℝ≥0 := ⟨forcingBound a x+|a|, by unfold SineBetaPhaseFinite.forcingBound; positivity⟩
  have hDb : ∀ᵐ w ∂P, ∀ t, ‖D t w‖ ≤ (Cb : ℝ) := by
    apply ae_of_all
    intro w t
    change ‖forcing a x (min t 1)-a*Real.sin (V t w)‖ ≤ forcingBound a x+|a|
    apply (norm_sub_le _ _).trans
    apply add_le_add (norm_forcing_le a x ((min t 1 : ℝ≥0) : ℝ))
    rw [norm_mul, Real.norm_eq_abs a]
    exact mul_le_of_le_one_right (abs_nonneg a) (by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (V t w))
  have hKb j : ∀ᵐ w ∂P, ∀ t, ‖K j t w‖ ≤ ((2 : ℝ≥0) : ℝ) :=
    ae_of_all _ fun w t => restartPhaseNoise_norm_le j (V t w)
  have hbT : ∀ᵐ w ∂P, D T w = a*(x*Real.exp (a*((T : ℝ)-1)/2))/2-a*Real.sin (U T w) := by
    filter_upwards [hUY] with w hw
    rw [hw T hT1.le]
    dsimp only [D,V]
    rw [min_eq_left hT1.le]
    unfold SineBetaPhaseFinite.forcing
    rw [clampClock_eq ⟨T.coe_nonneg, show (T : ℝ) ≤ 1 from hT1.le⟩]
    ring
  have hKT : ∀ᵐ w ∂P, ∑ j, K j T w*K j T w = 2*(1-Real.cos (U T w)) := by
    filter_upwards [hUY] with w hw
    rw [hw T hT1.le, Fin.sum_univ_two]
    dsimp only [K,V]
    rw [min_eq_left hT1.le]
    simpa [restartPhaseNoise, pow_two] using phase_diffusion_sq (Y T w)
  have hD := hasDerivAt_phaseCharacter_expectation B hB ℱ hBa hind hcross hjoint
    U D hUa hUc hDa hDc Cb hDb K hKa hKc (fun _ => 2) hKb hUI hT0 hbT hKT n
  have hgen : (∫ w, phaseItoGenerator a (x*Real.exp (a*((T : ℝ)-1)/2)) n (U T w) ∂P) =
      ∫ w, phaseItoGenerator a (x*Real.exp (a*((T : ℝ)-1)/2)) n (Y T w) ∂P :=
    integral_congr_ae (hUY.mono fun w hw => congrArg _ (hw T hT1.le))
  rw [hgen] at hD
  apply hD.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < T from hT0),
    eventually_lt_nhds (show (T : ℝ) < 1 from hT1)] with t ht0 ht1
  apply integral_congr_ae
  filter_upwards [hUY] with w hw
  exact congrArg (phaseCharacter n) (hw t.toNNReal (Real.toNNReal_le_iff_le_coe.2 ht1.le)).symm

end SineBetaBKT.PhaseIto
