module

public import SineBetaBKT.CircularPalmAnchoredWeakLimit

/-! Uniform first intensity holds for every supplied ordinary vague
limit once the compact factorial square bound is available. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators CompactlySupported Topology
open SineBetaBKT.CircularPalm

namespace SineBetaBKT

local notation "L" => (2*Real.pi)

private theorem labelled_point_test_integrable (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (f : ℝ →C_c ℝ) (c : ℝ) (j : Fin (n+1)) :
    Integrable (fun θ => f (c*θ j)) (circularAngleMeasure (n+1) β) := by
  let _ := isProbabilityMeasure_circularAngleMeasure (n+1) hβ
  exact (integrable_const ‖f.toBoundedContinuousFunction‖).mono'
    (f.continuous.comp (continuous_const.mul (continuous_apply j))).aestronglyMeasurable
    (ae_of_all _ fun θ => f.toBoundedContinuousFunction.norm_coe_le_norm (c*θ j))

private theorem integral_circular_point_test (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (f : ℝ →C_c ℝ) (hf : ∀ x, f x ≠ 0 → |x| < (((n+1:ℕ):ℝ)/L)*Real.pi/2) :
    (∫ θ, pointSum f (circularConfiguration (n+1) θ) ∂circularAngleMeasure (n+1) β) = ∫ r, f r := by
  let N := (n+1:ℕ)
  let c := (N:ℝ)/L
  have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
  have hc : 0 < c := div_pos hN Real.two_pi_pos
  let Q := circularAngleMeasure N β
  let Q₀ := uniformPrincipalMeasure
  let _ := isProbabilityMeasure_anchoredMeasure n hβ
  have hfirst : MeasurePreserving (fun θ : Fin N → ℝ => θ 0) Q Q₀ :=
    measurePreserving_fst.comp (measurePreserving_taggedCircular n hβ)
  have hMarg (j : Fin N) : MeasurePreserving (fun θ : Fin N → ℝ => θ j) Q Q₀ := by
    let e := Equiv.swap (0 : Fin N) j
    have h := hfirst.comp (measurePreserving_circularPerm N hβ e)
    convert h using 1
    funext θ
    dsimp [Function.comp]
    rw [Equiv.swap_apply_left]
  have hI (j : Fin N) : (∫ θ, f (c*θ j) ∂Q) = ∫ r, f (c*r) ∂Q₀ := by
    have h := hMarg j
    rw [← h.map_eq]
    exact (integral_map h.measurable.aemeasurable
      (f.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).symm
  have hEq : (fun θ => pointSum f (circularConfiguration N θ)) =ᵐ[Q]
      fun θ => ∑ j : Fin N, f (c*θ j) := by
    filter_upwards [circularAngleMeasure_ae_injective N hβ] with θ hθ
    rw [pointSum_circularConfiguration_of_injective hθ]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    dsimp [c]
    ring
  change (∫ θ, pointSum f (circularConfiguration N θ) ∂Q) = _
  rw [integral_congr_ae hEq,integral_finsetSum _ (fun j _ => labelled_point_test_integrable n hβ f c j)]
  change (∑ j : Fin N, ∫ θ, f (c*θ j) ∂Q) = _
  simp only [hI]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    integral_uniform_scaled c hc f hf]
  dsimp [c]
  field_simp [hN.ne',Real.two_pi_pos.ne']

private theorem eventually_circular_point_test (β : ℝ) (hβ : 0 < β) (f : ℝ →C_c ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (∫ θ, pointSum f (circularConfiguration (n+1) θ) ∂circularAngleMeasure (n+1) β) = ∫ r, f r := by
  obtain ⟨B,hB⟩ := f.hasCompactSupport.bddAbove_image continuous_abs.continuousOn
  have hN : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hGrowth := hN.atTop_mul_const (show 0 < Real.pi/(2*L) by positivity)
  filter_upwards [hGrowth.eventually (eventually_gt_atTop B)] with n hn
  apply integral_circular_point_test n hβ f
  intro r hr
  calc
    |r| ≤ B := hB (mem_image_of_mem _ (subset_tsupport _ hr))
    _ < ((n+1:ℕ):ℝ)*(Real.pi/(2*L)) := hn
    _ = _ := by ring

/-- The actual unit-intensity identity needs only the ordinary vague
convergence and the compact square bound already used for the Palm route. -/
theorem hasUnitIntensity_of_circular_squareBound {β : ℝ} (hβ : 0 < β) {P : Measure Configuration}
    (hP : IsSineBeta β P) (hSq : HasCircularCompactPairSquareBound β) : HasUnitIntensity P := by
  intro f hf
  let C (n : ℕ) := circularConfiguration (n+1)
  let Q (n : ℕ) := circularAngleMeasure (n+1) β
  let _ : ∀ n, IsProbabilityMeasure (Q n) := fun n =>
    isProbabilityMeasure_circularAngleMeasure (n+1) hβ
  let _ : IsProbabilityMeasure P := hP.1
  let X (n : ℕ) (θ : Fin (n+1) → ℝ) := pointSum f (C n θ)
  let Y := pointSum f
  have hYm := continuous_pointSum f
  have hY (c : Configuration) : 0 ≤ Y c := tsum_nonneg fun r => hf r
  have hCm (n : ℕ) : AEMeasurable (C n) (Q n) := aemeasurable_circularConfiguration (n+1) hβ
  have hXm (n : ℕ) : AEMeasurable (X n) (Q n) := hYm.measurable.comp_aemeasurable (hCm n)
  let F := productPointTest f f
  obtain ⟨M,hM,hB⟩ := hSq F (fun z => mul_nonneg (hf _) (hf _))
  let T := 1+M+∫ r, (f*f) r
  have hT : 0 ≤ T := by
    dsimp only [T]
    have hm : 0 ≤ ∫ r, (f*f) r := integral_nonneg (fun r => mul_nonneg (hf _) (hf _))
    linarith
  have hSquare : ∀ᶠ n in atTop,
      Integrable (fun θ => (X n θ)^2) (Q n) ∧ (∫ θ, (X n θ)^2 ∂Q n) ≤ T := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hB, eventually_circular_point_test β hβ (f*f)]
      with n hn hdiag
    let A (θ : Fin (n+1) → ℝ) := pairSum F (C n θ)
    let D (θ : Fin (n+1) → ℝ) := pointSum (f*f) (C n θ)
    have hDi : Integrable D (Q n) := by
      have h := integrable_finsetSum Finset.univ (fun j _ =>
        labelled_point_test_integrable n hβ (f*f)  (((n+1:ℕ):ℝ)/L) j)
      apply h.congr
      filter_upwards [circularAngleMeasure_ae_injective (n+1) hβ] with θ hθ
      change (∑ j : Fin (n+1), (f*f) ((((n+1:ℕ):ℝ)/L)*θ j)) = pointSum (f*f) (C n θ)
      rw [pointSum_circularConfiguration_of_injective hθ]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ring
    have hEnv := ((integrable_const (1:ℝ)).add hn.1).add hDi
    have hle (θ : Fin (n+1) → ℝ) : (X n θ)^2 ≤ 1+(A θ)^2+D θ := by
      change (pointSum f (C n θ))^2 ≤ _
      rw [pointSum_sq_eq_factorials]
      change A θ+D θ ≤ _
      nlinarith [sq_nonneg (A θ-1)]
    have hInt : Integrable (fun θ => (X n θ)^2) (Q n) := by
      apply hEnv.mono' ((hXm n).pow_const 2).aestronglyMeasurable
      exact ae_of_all _ fun θ => (Real.norm_of_nonneg (sq_nonneg (X n θ))).le.trans (hle θ)
    refine ⟨hInt,(integral_mono hInt hEnv hle).trans ?_⟩
    have hAi : Integrable (fun θ => (A θ)^2) (Q n) := hn.1
    calc
      _ = (∫ θ, (1:ℝ) ∂Q n)+(∫ θ, (A θ)^2 ∂Q n)+(∫ θ, D θ ∂Q n) :=
        (integral_add ((integrable_const (1:ℝ)).add hAi) hDi).trans
          (congrArg (fun z : ℝ => z+(∫ θ, D θ ∂Q n)) (integral_add (integrable_const (1:ℝ)) hAi))
      _ ≤ T := by
        rw [integral_const]
        simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
        change (∫ θ, D θ ∂Q n) = ∫ r, (f*f) r at hdiag
        rw [hdiag]
        have hBound : (∫ θ, (A θ)^2 ∂Q n) ≤ M := hn.2
        dsimp only [T]
        linarith
  have hTrunc (b : ℝ) (hb : 0 ≤ b) :
      Tendsto (fun n => ∫ θ, min b (X n θ) ∂Q n) atTop (𝓝 (∫ c, min b (Y c) ∂P)) :=
    ((hP.2 (nonnegativeTruncation Y hY hYm b hb)).2).comp (tendsto_add_atTop_nat 1)
  obtain ⟨hInt,hMean⟩ := integrable_and_tendsto_integral_of_nonnegative_square_bound Q X Y hXm
    (fun _ => ae_of_all _ fun θ => hY _) hYm.measurable.aemeasurable (ae_of_all _ hY)
    T hT hSquare hTrunc
  have hEq : (fun n => ∫ θ, X n θ ∂Q n) =ᶠ[atTop] fun _ => ∫ r, f r :=
    eventually_circular_point_test β hβ f
  exact ⟨hInt,tendsto_nhds_unique hMean (tendsto_const_nhds.congr' hEq.symm)⟩

end SineBetaBKT
