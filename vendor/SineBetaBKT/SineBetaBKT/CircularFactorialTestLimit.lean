module

public import SineBetaBKT.ConfigurationFactorialTests
public import SineBetaBKT.CircularPalmBulkTests
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The ordinary circular compact factorial limits follow from vague weak
convergence and uniform square bounds. The truncation argument applies
even though the finite-rank variables use different sample spaces. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter MeasureTheory
open scoped BoundedContinuousFunction CompactlySupported ENNReal Topology

namespace SineBetaBKT

/-- Truncation of a nonnegative continuous statistic as a bounded
continuous test of its law. -/
def nonnegativeTruncation {S : Type*} [TopologicalSpace S] (Y : S → ℝ)
    (hY : ∀ w, 0 ≤ Y w) (hC : Continuous Y) (b : ℝ) (hb : 0 ≤ b) : S →ᵇ ℝ :=
  ⟨⟨fun w => min b (Y w), continuous_const.min hC⟩,⟨2*b,fun c d => by
    have h (w : S) : ‖min b (Y w)‖ ≤ b := by
      rw [Real.norm_of_nonneg (le_min hb (hY w))]
      exact min_le_left _ _
    calc
      _ ≤ ‖min b (Y c)‖+‖min b (Y d)‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by linarith [h c,h d]⟩⟩

private theorem integrable_of_bounded_truncation_means
    {S : Type*} [MeasurableSpace S] (P : Measure S) [IsFiniteMeasure P]
    (Z : S → ℝ) (hZm : AEMeasurable Z P) (hZ : 0 ≤ᵐ[P] Z) (K : ℝ)
    (hB : ∀ b : ℕ, (∫ w, min (b:ℝ) (Z w) ∂P) ≤ K) :
    Integrable Z P := by
  let F (b : ℕ) (w : S) := ENNReal.ofReal (min (b:ℝ) (Z w))
  have hFm (b : ℕ) : AEMeasurable (F b) P :=
    (aemeasurable_const.min hZm).ennreal_ofReal
  have hMon : Monotone F := by
    intro b c hbc w
    exact ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hbc))
  have hSup (w : S) : (⨆ b : ℕ, F b w) = ENNReal.ofReal (Z w) := by
    apply le_antisymm
    · exact iSup_le fun b => ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · obtain ⟨b,hb⟩ := exists_nat_ge (Z w)
      simpa only [F,min_eq_right hb] using (le_iSup (fun b : ℕ => F b w) b)
  have hLim (b : ℕ) : (∫⁻ w, F b w ∂P) ≤ ENNReal.ofReal K := by
    have hNonneg : 0 ≤ᵐ[P] fun w => min (b:ℝ) (Z w) :=
      hZ.mono fun w hw => le_min (Nat.cast_nonneg b) hw
    have hI : Integrable (fun w => min (b:ℝ) (Z w)) P := by
      apply (integrable_const (b:ℝ)).mono' (aemeasurable_const.min hZm).aestronglyMeasurable
      exact hNonneg.mono fun w hw => (Real.norm_of_nonneg hw).le.trans (min_le_left _ _)
    exact (ofReal_integral_eq_lintegral_ofReal hI hNonneg).ge.trans (ENNReal.ofReal_le_ofReal (hB b))
  apply (lintegral_ofReal_ne_top_iff_integrable hZm.aestronglyMeasurable hZ).1
  exact (calc
    (∫⁻ w, ENNReal.ofReal (Z w) ∂P) = ∫⁻ w, ⨆ b, F b w ∂P := lintegral_congr fun w => (hSup w).symm
    _ = ⨆ b, ∫⁻ w, F b w ∂P :=
      lintegral_iSup' hFm (ae_of_all _ fun w _ _ h => hMon h w)
    _ ≤ ENNReal.ofReal K := iSup_le hLim
    _ < ∞ := ENNReal.ofReal_lt_top).ne

/-- Uniform square bounds transport convergence of bounded truncations to
convergence of the true means for nonnegative tests. -/
theorem tendsto_integral_of_nonnegative_square_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {S : Type*} [MeasurableSpace S]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] {P : Measure S}
    (X : ∀ n, Ω n → ℝ) (Z : S → ℝ)
    (hm : ∀ n, AEMeasurable (X n) (μ n)) (hX : ∀ n, 0 ≤ᵐ[μ n] X n)
    (hZ : 0 ≤ᵐ[P] Z) (hZi : Integrable Z P)
    (M : ℝ) (hM : 0 ≤ M)
    (hSq : ∀ᶠ n in atTop, Integrable (fun ω => (X n ω)^2) (μ n) ∧
      (∫ ω, (X n ω)^2 ∂μ n) ≤ M)
    (hTrunc : ∀ b : ℝ, 0 ≤ b →
      Tendsto (fun n => ∫ ω, min b (X n ω) ∂μ n) atTop (𝓝 (∫ w, min b (Z w) ∂P))) :
    Tendsto (fun n => ∫ ω, X n ω ∂μ n) atTop (𝓝 (∫ w, Z w ∂P)) := by
  have hCut : Tendsto (fun b : ℝ => ∫ w, min b (Z w) ∂P) atTop (𝓝 (∫ w, Z w ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖Z w‖)
    · exact Eventually.of_forall fun b => (aemeasurable_const.min hZi.aemeasurable).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
      filter_upwards [hZ] with w hw
      rw [Real.norm_of_nonneg (le_min hb hw), Real.norm_of_nonneg hw]
      exact min_le_right _ _
    · exact hZi.norm
    · apply ae_of_all
      intro w
      exact tendsto_nhds_of_eventually_eq
        ((eventually_ge_atTop (Z w)).mono fun b hb => min_eq_right hb)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε' : 0 < ε/3 := by linarith
  obtain ⟨b,hb⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1+M/(ε/3))).and (Metric.tendsto_nhds.1 hCut _ hε'))
  obtain ⟨hbM,hbErr⟩ := hb b le_rfl
  have hb1 : 1 ≤ b := (le_add_of_nonneg_right (div_nonneg hM hε'.le)).trans hbM
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hSmall : M/b < ε/3 := by
    apply (div_lt_iff₀ hb0).2
    have hh : M/(ε/3) < b := by linarith
    have hh' := (div_lt_iff₀ hε').mp hh
    linarith
  filter_upwards [hSq, Metric.tendsto_nhds.1 (hTrunc b hb0.le) _ hε'] with n hn hnLim
  have hXi : Integrable (X n) (μ n) := by
    apply ((integrable_const (1:ℝ)).add hn.1).mono' (hm n).aestronglyMeasurable
    filter_upwards [hX n] with w hw
    rw [Real.norm_of_nonneg hw]
    change X n w ≤ 1+(X n w)^2
    nlinarith [sq_nonneg (X n w-1)]
  have hTi : Integrable (fun w => min b (X n w)) (μ n) := by
    apply (integrable_const b).mono' (aemeasurable_const.min (hm n)).aestronglyMeasurable
    filter_upwards [hX n] with w hw
    rw [Real.norm_of_nonneg (le_min hb0.le hw)]
    exact min_le_left _ _
  have hE : |(∫ w, X n w ∂μ n)-(∫ w, min b (X n w) ∂μ n)| ≤ M/b := by
    rw [← integral_sub hXi hTi, abs_of_nonneg (integral_nonneg fun w => sub_nonneg.mpr (min_le_right _ _))]
    calc
      _ ≤ ∫ w, (X n w)^2 / b ∂μ n := by
        apply integral_mono_ae (hXi.sub hTi) (hn.1.div_const b)
        filter_upwards [hX n] with w hw
        change X n w - min b (X n w) ≤ (X n w)^2/b
        by_cases h : X n w ≤ b
        · rw [min_eq_right h, sub_self]
          exact div_nonneg (sq_nonneg _) hb0.le
        · rw [min_eq_left (not_le.mp h).le]
          apply (le_div_iff₀ hb0).2
          have hh := mul_le_mul_of_nonneg_right (not_le.mp h).le hw
          nlinarith
      _ ≤ _ := by rw [integral_div]; exact div_le_div_of_nonneg_right hn.2 hb0.le
  simp only [Real.dist_eq] at hbErr hnLim ⊢
  let A := ∫ w, X n w ∂μ n
  let B := ∫ w, min b (X n w) ∂μ n
  let C := ∫ w, min b (Z w) ∂P
  let D := ∫ w, Z w ∂P
  change |A-D| < ε
  calc
    |A-D| ≤ |A-B|+|B-D| := abs_sub_le A B D
    _ ≤ |A-B|+(|B-C|+|C-D|) := add_le_add_right (abs_sub_le B C D) _
    _ < ε := by
      have hAB : |A-B| < ε/3 := hE.trans_lt hSmall
      have hBC : |B-C| < ε/3 := hnLim
      have hCD : |C-D| < ε/3 := hbErr
      linarith

/-- The needed compact square bound for the literal factorial statistic,
including its integrability under the finite circular angle law. -/
def HasCircularCompactPairSquareBound (β : ℝ) : Prop :=
  ∀ f : (ℝ × ℝ) →C_c ℝ, (∀ z, 0 ≤ f z) →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ N : ℕ in atTop,
      Integrable (fun θ => (pairSum f (circularConfiguration N θ))^2) (circularAngleMeasure N β) ∧
      (∫ θ, (pairSum f (circularConfiguration N θ))^2 ∂circularAngleMeasure N β) ≤ M

/-- The compact-test limit for the ordinary ensemble uses its definition
of vague convergence and the uniform square bound. -/
theorem hasCircularFactorialTestLimit_of_squareBound {β : ℝ} (hβ : 0 < β)
    {Q : Measure Configuration} {ρ : ℝ × ℝ → ℝ}
    (hQ : IsSineBeta β Q) (hρ : IsContinuousFactorialTwoPoint Q ρ)
    (hSq : HasCircularCompactPairSquareBound β) :
    CircularPalm.HasCircularFactorialTestLimit β ρ := by
  intro f hf
  let Y := pairSum f
  have hY (c : Configuration) : 0 ≤ Y c := tsum_nonneg (fun p => hf _)
  let X (N : ℕ) (θ : Fin N → ℝ) := Y (circularConfiguration N θ)
  let μ (N : ℕ) := circularAngleMeasure N β
  let _ : ∀ n, IsProbabilityMeasure (μ n) := fun n => isProbabilityMeasure_circularAngleMeasure n hβ
  have hC : Continuous Y := continuous_pairSum f
  obtain ⟨M,hM,hbound⟩ := hSq f hf
  obtain ⟨hYi,hYρ⟩ := hρ.2 f hf
  change Tendsto (fun N => ∫ θ, X N θ ∂μ N) atTop
    (𝓝 (∫ z, f z*ρ z ∂((volume : Measure ℝ).prod volume)))
  rw [← hYρ]
  apply tendsto_integral_of_nonnegative_square_bound μ X Y
    (fun n => hC.measurable.comp_aemeasurable (aemeasurable_circularConfiguration n hβ))
    (fun n => ae_of_all _ (fun θ => hY (circularConfiguration n θ)))
    (ae_of_all _ hY) hYi M hM hbound
  intro b hb
  exact (hQ.2 (nonnegativeTruncation Y hY hC b hb)).2

/-- The square bound also supplies the limiting first moment if only
convergence of the bounded truncations is initially available. -/
theorem integrable_and_tendsto_integral_of_nonnegative_square_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {S : Type*} [MeasurableSpace S]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {P : Measure S} [IsFiniteMeasure P]
    (X : ∀ n, Ω n → ℝ) (Z : S → ℝ)
    (hm : ∀ n, AEMeasurable (X n) (μ n)) (hX : ∀ n, 0 ≤ᵐ[μ n] X n)
    (hZm : AEMeasurable Z P) (hZ : 0 ≤ᵐ[P] Z)
    (M : ℝ) (hM : 0 ≤ M)
    (hSq : ∀ᶠ n in atTop, Integrable (fun ω => (X n ω)^2) (μ n) ∧
      (∫ ω, (X n ω)^2 ∂μ n) ≤ M)
    (hTrunc : ∀ b : ℝ, 0 ≤ b →
      Tendsto (fun n => ∫ ω, min b (X n ω) ∂μ n) atTop (𝓝 (∫ w, min b (Z w) ∂P))) :
    Integrable Z P ∧ Tendsto (fun n => ∫ ω, X n ω ∂μ n) atTop (𝓝 (∫ w, Z w ∂P)) := by
  have hZi : Integrable Z P := integrable_of_bounded_truncation_means P Z hZm hZ (1+M) fun b => by
    apply le_of_tendsto (hTrunc b (Nat.cast_nonneg b))
    filter_upwards [hSq] with n hn
    have hA : Integrable (fun w => min (b:ℝ) (X n w)) (μ n) := by
      apply (integrable_const (b:ℝ)).mono' (aemeasurable_const.min (hm n)).aestronglyMeasurable
      filter_upwards [hX n] with w hw
      rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg b) hw)]
      exact min_le_left _ _
    calc
      _ ≤ ∫ ω, 1+(X n ω)^2 ∂μ n := by
        apply integral_mono_ae hA ((integrable_const (1:ℝ)).add hn.1)
        exact ae_of_all _ fun w => (min_le_right _ _).trans (show X n w ≤ 1+(X n w)^2 by
          nlinarith [sq_nonneg (X n w-1)])
      _ ≤ _ := by
        rw [integral_add (integrable_const _) hn.1]
        simpa using add_le_add_right hn.2 (1:ℝ)
  exact ⟨hZi, tendsto_integral_of_nonnegative_square_bound μ X Z hm hX hZ hZi M hM hSq hTrunc⟩

end SineBetaBKT
