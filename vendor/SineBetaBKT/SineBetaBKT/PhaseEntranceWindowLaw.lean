module

public import SineBetaBKT.PhaseEntranceCanonicalBasis
public import SineBetaBKT.PhaseEntranceRealTime

/-! The law of an actual source phase after one unit is the canonical
restart law at the spectral parameter belonging to the right endpoint. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open SineBetaBKT.PhaseEntranceFuture SineBetaBKT.PhaseRestartLawTransfer
open SineBetaBKT.PhaseRestartScalarUniqueness SineBetaBKT.CanonicalPhaseFamily
open SineBetaBKT.PhaseRestartProductEquation
open MatrixBougerol.RelativeNullAugmentation

namespace SineBetaBKT.PhaseEntranceReceiving

variable {Ω : Type*}

/-- Move the unit window starting at `s` to the source reference window. -/
def toReferenceTime (s u : ℝ) : ℝ := s+(u+1)

private theorem toReferenceTime_start (s : ℝ) : toReferenceTime s (-1) = s := by
  simp [toReferenceTime]

private theorem toReferenceTime_end (s : ℝ) (T : ℝ≥0) :
    toReferenceTime s (-1+(T:ℝ)) = s+(T:ℝ) := by
  unfold toReferenceTime
  ring

theorem absoluteComplexPhaseLeftSum_translate (W : ℝ → Ω → ℂ) (Y : ℝ → Ω → ℝ)
    (s : ℝ) (T : ℝ≥0) (n : ℕ) :
    absoluteComplexPhaseLeftSum
        (fun u => W (toReferenceTime s u)) (fun u => Y (toReferenceTime s u))
        (-1) (-1+(T:ℝ)) n =
      absoluteComplexPhaseLeftSum W Y s (s+(T:ℝ)) n := by
  have hgrid (i : ℕ) :
      toReferenceTime s (absolutePhaseTime (-1) (-1+(T:ℝ)) n i) =
        absolutePhaseTime s (s+(T:ℝ)) n i := by
    rw [absolutePhaseTime_eq, absolutePhaseTime_eq, toReferenceTime_end]
  funext w
  simp only [absoluteComplexPhaseLeftSum, hgrid]

theorem absolutePhaseResidual_translate (a x s : ℝ) (Y : ℝ → Ω → ℝ) (T : ℝ≥0) :
    absolutePhaseResidual a (x*Real.exp (a*(s+1)/2))
        (fun u => Y (toReferenceTime s u)) (-1) (-1+(T:ℝ)) =
      absolutePhaseResidual a x Y s (s+(T:ℝ)) := by
  funext w
  have ht₀ : (-1:ℝ) ≤ -1+(T:ℝ) := le_add_of_nonneg_right T.coe_nonneg
  have ht₁ : s ≤ s+(T:ℝ) := le_add_of_nonneg_right T.coe_nonneg
  let g (r : ℝ) := a*x/2*Real.exp (a*r/2)-a*Real.sin (Y r w)
  have hg (r : ℝ) :
      a*(x*Real.exp (a*(s+1)/2))/2*Real.exp (a*r/2) -
          a*Real.sin (Y (toReferenceTime s r) w) = g ((s+1)+r) := by
    rw [show toReferenceTime s r = (s+1)+r by unfold toReferenceTime; ring]
    exact (phase_drift_translate a x (s+1) r (Y ((s+1)+r) w)).symm
  unfold absolutePhaseResidual
  simp only [toReferenceTime_start, toReferenceTime_end, hg]
  rw [← intervalIntegral.integral_of_le ht₀, ← intervalIntegral.integral_of_le ht₁,
    intervalIntegral.integral_comp_add_left]
  rw [show s+1+(-1)=s by ring, show s+1+(-1+(T:ℝ))=s+(T:ℝ) by ring]

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P}

/-- The common transition at one elapsed unit is defined on the product of
the initial-angle law and the fixed supported Brownian path law. -/
def unitPhaseTransition {a : ℝ} (base : ∀ x θ : ℝ, Family P hB hC hBC a x θ)
    (z : ℝ) (η : Measure ℝ) : Measure ℝ :=
  (η.prod P).map (restartAdaptedPhase (base z) 0 1)

/-- A real-time solution segment agrees pathwise with the canonical restart
at the end of one unit, on the actual source probability space. -/
theorem phase_add_one_ae_eq_restartAdaptedPhase
    {a : ℝ} (base : ∀ x θ : ℝ, Family P hB hC hBC a x θ)
    (x s : ℝ) (W : ℝ → Ω → ℂ) (S : RecenteredFuture (P := P) (μ := μ) W s)
    (Y : ℝ → Ω → ℝ)
    (hY : ∀ r, Measurable[relativeCompletion μ (incrementPast W r)] (Y r))
    (hYc : ∀ᵐ w ∂μ, Continuous (fun r => Y r w))
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (hLeft : ∀ T : ℝ≥0, T ≤ 1 → TendstoInMeasure μ
      (fun n => absoluteComplexPhaseLeftSum W Y s (s+(T:ℝ)) (mesh n)) atTop
      (absolutePhaseResidual a x Y s (s+(T:ℝ)))) :
    Y (s+1) =ᵐ[μ] fun w => restartAdaptedPhase (base (x*Real.exp (a*(s+1)/2))) 0 1
      (Y s w,S.basis.path w) := by
  let F := S.basis
  let z := x*Real.exp (a*(s+1)/2)
  let W' := fun u => W (toReferenceTime s u)
  let Y' := fun (_ : ℝ) u => Y (toReferenceTime s u)
  let X := sourceWindow Y' z
  have hx (t : ℝ≥0) : X t = Y (s+(t:ℝ)) := by
    funext w
    simp only [X, Y', sourceWindow, toReferenceTime, sub_add_cancel]
  have hXa : StronglyAdapted F.filtration X := by
    intro t
    rw [hx, S.filtration_eq]
    exact (hY _).stronglyMeasurable
  have hXc : ∀ᵐ w ∂μ, Continuous (fun t => X t w) := by
    filter_upwards [hYc] with w hw
    simp only [hx]
    have ht : Continuous (fun t : ℝ≥0 => s+(t:ℝ)) := continuous_const.add NNReal.continuous_coe
    exact hw.comp ht
  have hW' (t : ℝ≥0) (w : Ω) : recentered W' (-1) t w = recentered W s t w := by
    simp only [W', recentered, toReferenceTime_start, toReferenceTime_end]
  have hCoord : ∀ᵐ w ∂μ, ∀ t, (recentered W' (-1) t w).re = F.drivers 0 t w ∧
      (recentered W' (-1) t w).im = F.drivers 1 t w := by
    simpa only [hW'] using S.coords
  have hR (T : ℝ≥0) (hT : T ≤ 1) : TendstoInMeasure μ
      (fun n => complexPhaseLeftSum (recentered W' (-1)) X T (mesh n)) atTop
      (windowResidual a z X T) := by
    apply (tendstoInMeasure_absolute_iff mesh a z W' Y' T).mp
    simpa only [W', Y', z, absoluteComplexPhaseLeftSum_translate, absolutePhaseResidual_translate]
      using hLeft T hT
  have he := windowResidual_eq_Ito_all_times (hB := hB) (hC := hC)
    F a z X hXa hXc (recentered W' (-1)) hCoord mesh hmesh hR
  let η := μ.map (Y s)
  let φ : Ω → ℝ × ContinuousPairPath := fun w => (Y s w,F.path w)
  have hYm : Measurable (Y s) := (hY s).mono (relativeCompletion_le μ _) le_rfl
  let _ : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).mpr inferInstance
  have hφ : MeasurePreserving φ μ (η.prod P) :=
    productLaw_of_indep _ _ hYm F.measurable_path (S.initial_independent _ (hY s)) F.path_law
  have hprefix : PrefixMeasurable (productPrefixFiltration (A := ℝ) continuousPathFiltration)
      F.filtration φ := by
    intro t
    have hΘ : Measurable[F.filtration 0] (Y s) := by
      have hzero : s + ((0:ℝ≥0):ℝ) = s := by simp
      rw [S.filtration_eq, hzero]
      exact hY s
    exact (hΘ.mono (F.filtration.mono bot_le) le_rfl).prodMk (F.prefixMeasurable t)
  have hX0 : X 0 =ᵐ[μ] (fun w => (φ w).1) := by
    rw [hx]
    simp only [NNReal.coe_zero, add_zero, φ]
    exact ae_eq_refl _
  have hBfun : futureRestartDrivers φ = F.drivers := rfl
  have hEq := futureRestartPhase_eq_supplied_solution (base z) η φ hφ F.filtration hprefix
    F.increment 0 X hXa hXc hX0 (by simpa only [windowResidual, zero_mul, add_zero, hBfun] using he)
  filter_upwards [hEq] with w hw
  simpa only [hx, NNReal.coe_one, futureRestartPhase, φ, F, z] using (hw 1 le_rfl).symm

/-- A real-time solution segment has the canonical one-unit transition law.
The segment may start from an arbitrary past-measurable angle. -/
theorem map_phase_add_one_eq_unitPhaseTransition
    {a : ℝ} (base : ∀ x θ : ℝ, Family P hB hC hBC a x θ)
    (x s : ℝ) (W : ℝ → Ω → ℂ) (S : RecenteredFuture (P := P) (μ := μ) W s)
    (Y : ℝ → Ω → ℝ)
    (hY : ∀ r, Measurable[relativeCompletion μ (incrementPast W r)] (Y r))
    (hYc : ∀ᵐ w ∂μ, Continuous (fun r => Y r w))
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (hLeft : ∀ T : ℝ≥0, T ≤ 1 → TendstoInMeasure μ
      (fun n => absoluteComplexPhaseLeftSum W Y s (s+(T:ℝ)) (mesh n)) atTop
      (absolutePhaseResidual a x Y s (s+(T:ℝ)))) :
    μ.map (Y (s+1)) = unitPhaseTransition base (x*Real.exp (a*(s+1)/2)) (μ.map (Y s)) := by
  have hEnd := phase_add_one_ae_eq_restartAdaptedPhase base x s W S Y hY hYc mesh hmesh hLeft
  let η := μ.map (Y s)
  let φ : Ω → ℝ × ContinuousPairPath := fun w => (Y s w,S.basis.path w)
  have hYm : Measurable (Y s) := (hY s).mono (relativeCompletion_le μ _) le_rfl
  have hφ : MeasurePreserving φ μ (η.prod P) :=
    productLaw_of_indep _ _ hYm S.basis.measurable_path
      (S.initial_independent _ (hY s)) S.basis.path_law
  rw [Measure.map_congr hEnd]
  change μ.map ((restartAdaptedPhase (base (x*Real.exp (a*(s+1)/2))) 0 1) ∘ φ) = _
  rw [← Measure.map_map (measurable_restartAdaptedPhase _ 0 1) hφ.measurable, hφ.map_eq]
  rfl

end SineBetaBKT.PhaseEntranceReceiving
