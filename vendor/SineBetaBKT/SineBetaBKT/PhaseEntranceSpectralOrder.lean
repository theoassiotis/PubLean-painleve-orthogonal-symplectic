module

public import SineBetaBKT.PhaseEntranceScaling
public import SineBetaBKT.PhaseComparisonCanonical
public import SineBetaBKT.PhasePalmDensityFromCounts

/-! Same-noise order in the spectral parameter follows from the finite
starts. Joint past measurability couples the two restart angles to the
same future Brownian path. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.PhaseEntranceFuture
open SineBetaBKT.PhasePalmCount
open MatrixBougerol.RelativeNullAugmentation

namespace SineBetaBKT.PhaseEntranceReceiving

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}

private theorem canonical_terminal_order {a x y θ ψ : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y)
    (hθψ : θ ≤ ψ) (base : ∀ z r : ℝ, Family P hB hC hBC a z r) :
    ∀ᵐ w ∂P, restartAdaptedPhase (base x) 0 1 (θ,w) ≤
      restartAdaptedPhase (base y) 0 1 (ψ,w) := by
  filter_upwards [phasePath_ae_mono ha hxy hθψ (base x θ) (base y ψ) 0,
    restartAdaptedPhase_ae_eq_phasePath (base x) 0 θ,
    restartAdaptedPhase_ae_eq_phasePath (base y) 0 ψ] with w hw hx hy
  let t : Icc (0:ℝ≥0) 1 := ⟨1,zero_le_one,le_rfl⟩
  exact (hx t).trans_le ((hw 1).trans_eq (hy t).symm)

/-- Two actual source segments with ordered starts stay ordered at the
end of the next unit on their common Brownian basis. -/
theorem phase_add_one_ae_le_of_left_sums {a x y s : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y)
    (base : ∀ z θ : ℝ, Family P hB hC hBC a z θ)
    (W : ℝ → Ω → ℂ) (S : RecenteredFuture (P := P) (μ := μ) W s)
    (X Y : ℝ → Ω → ℝ)
    (hX : ∀ r, Measurable[relativeCompletion μ (incrementPast W r)] (X r))
    (hY : ∀ r, Measurable[relativeCompletion μ (incrementPast W r)] (Y r))
    (hXc : ∀ᵐ w ∂μ, Continuous (fun r => X r w))
    (hYc : ∀ᵐ w ∂μ, Continuous (fun r => Y r w))
    (hinit : ∀ᵐ w ∂μ, X s w ≤ Y s w)
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (hLeftX : ∀ T : ℝ≥0, T ≤ 1 → TendstoInMeasure μ
      (fun n => absoluteComplexPhaseLeftSum W X s (s+(T:ℝ)) (mesh n)) atTop
      (absolutePhaseResidual a x X s (s+(T:ℝ))))
    (hLeftY : ∀ T : ℝ≥0, T ≤ 1 → TendstoInMeasure μ
      (fun n => absoluteComplexPhaseLeftSum W Y s (s+(T:ℝ)) (mesh n)) atTop
      (absolutePhaseResidual a y Y s (s+(T:ℝ)))) :
    ∀ᵐ w ∂μ, X (s+1) w ≤ Y (s+1) w := by
  let zx := x*Real.exp (a*(s+1)/2)
  let zy := y*Real.exp (a*(s+1)/2)
  have hz : zx ≤ zy := mul_le_mul_of_nonneg_right hxy (Real.exp_pos _).le
  have hXend := phase_add_one_ae_eq_restartAdaptedPhase base x s W S X hX hXc mesh hmesh hLeftX
  have hYend := phase_add_one_ae_eq_restartAdaptedPhase base y s W S Y hY hYc mesh hmesh hLeftY
  let A (w : Ω) := (X s w,Y s w)
  have hA : Measurable[relativeCompletion μ (incrementPast W s)] A := (hX s).prodMk (hY s)
  have hAm : Measurable A := hA.mono (relativeCompletion_le μ _) le_rfl
  let ψ (w : Ω) := (A w,S.basis.path w)
  let η := μ.map A
  have hψ : MeasurePreserving ψ μ (η.prod P) :=
    productLaw_of_indep A S.basis.path hAm S.basis.measurable_path
      (S.initial_independent A hA) S.basis.path_law
  have hη : ∀ᵐ p ∂η, p.1 ≤ p.2 :=
    (ae_map_iff hAm.aemeasurable (measurableSet_le measurable_fst measurable_snd)).mpr hinit
  let U (p : (ℝ × ℝ) × ContinuousPairPath) :=
    restartAdaptedPhase (base zx) 0 1 (p.1.1,p.2)
  let V (p : (ℝ × ℝ) × ContinuousPairPath) :=
    restartAdaptedPhase (base zy) 0 1 (p.1.2,p.2)
  have hU : Measurable U := (measurable_restartAdaptedPhase (base zx) 0 1).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hV : Measurable V := (measurable_restartAdaptedPhase (base zy) 0 1).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hOrder : ∀ᵐ p ∂η.prod P, U p ≤ V p := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hU hV)).mpr
    filter_upwards [hη] with p hp
    exact canonical_terminal_order ha hz hp base
  filter_upwards [hXend,hYend,hψ.quasiMeasurePreserving.ae hOrder] with w hx hy hw
  rw [hx,hy]
  exact hw

include hB hC in
/-- For paired integer starts, use the same Brownian increments on
successive unit intervals and pass order to the almost-sure entrance limits. -/
theorem FiniteStartPhaseData.terminal_order {a : ℝ} {W : ℝ → Ω → ℂ}
    {mesh : ℕ → ℕ} {phase : ℝ → ℝ → Ω → ℝ}
    (D : FiniteStartPhaseData (μ := μ) a W mesh phase) (ha : 0 ≤ a)
    (hmesh : Tendsto mesh atTop atTop)
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    (future : ∀ s, RecenteredFuture (P := P) (μ := μ) W s)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ∀ᵐ w ∂μ, phase x 0 w ≤ phase y 0 w := by
  have hy := hx.trans_le hxy
  let base : ∀ z θ : ℝ, Family P hB hC hBC a z θ :=
    fun z θ => canonicalFamily P hB hC hBC a z θ
  have hN (n : ℕ) : ∀ᵐ w ∂μ, D.finite x (-(n:ℝ)) 0 w ≤ D.finite y (-(n:ℝ)) 0 w := by
    let s := -(n:ℝ)
    have hiter (k : ℕ) : ∀ᵐ w ∂μ, D.finite x s (s+k) w ≤ D.finite y s (s+k) w := by
      induction k with
      | zero =>
        filter_upwards [D.zero_start x hx s, D.zero_start y hy s] with w hx' hy'
        simpa only [Nat.cast_zero,add_zero,hx',hy'] using (le_refl (0:ℝ))
      | succ k hk =>
        have hle : s ≤ s+(k:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
        simpa only [Nat.cast_succ, ← add_assoc] using
          phase_add_one_ae_le_of_left_sums ha hxy base W (future (s+(k:ℝ)))
            (D.finite x s) (D.finite y s) (D.adapted x hx s) (D.adapted y hy s)
            (D.continuous x hx s) (D.continuous y hy s) hk mesh hmesh
            (D.left_sums x hx s _ hle) (D.left_sums y hy s _ hle)
    simpa only [s,neg_add_cancel] using hiter n
  filter_upwards [ae_all_iff.mpr hN,D.entrance_limit x hx 0,D.entrance_limit y hy 0] with w hw hx' hy'
  exact le_of_tendsto_of_tendsto hx' hy' (Eventually.of_forall hw)

include hB hC in
theorem FiniteStartPhaseData.rational_terminal_order {a : ℝ} {W : ℝ → Ω → ℂ}
    {mesh : ℕ → ℕ} {phase : ℝ → ℝ → Ω → ℝ}
    (D : FiniteStartPhaseData (μ := μ) a W mesh phase) (ha : 0 ≤ a)
    (hmesh : Tendsto mesh atTop atTop)
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    (future : ∀ s, RecenteredFuture (P := P) (μ := μ) W s) :
    HasRationalTerminalPhaseOrder (μ := μ) (fun r => phase r 0) := by
  intro u v hu huv
  exact D.terminal_order (hB := hB) (hC := hC) ha hmesh hBC future hu (Rat.cast_le.mpr huv.le)

end SineBetaBKT.PhaseEntranceReceiving
