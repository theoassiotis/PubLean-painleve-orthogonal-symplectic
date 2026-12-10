module

public import ExchangeableArrays.External.ReverseConditionalTail
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Reverse conditional-expectation convergence. The Hilbert-space and maximal
inequality arguments are the audited orbital-beta port. Density of bounded
simple functions extends convergence to every finite exponent at least one. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace ExchangeableArrays

/-- Reverse conditional expectations converge in L² to the conditional
expectation on the raw intersection of the decreasing sigma algebras. -/
theorem tendsto_eLpNorm_condExp_iInf_L2 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Tendsto (fun n => eLpNorm (μ[X | m n] - μ[X | ⨅ n, m n]) 2 μ)
      atTop (𝓝 0) := by
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => μ[X | m n])
    (fun n => hX.condExp (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    (μ[X | ⨅ n, m n]) (hX.condExp (by norm_num : (1 : ℝ≥0∞) ≤ 2))).mp
      (External.tendsto_condExp_iInf_L2 μ m hm hanti hX)

/-- The L² version of reverse almost-everywhere conditional convergence. -/
theorem ae_tendsto_condExp_iInf_L2 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[X | m n] ω) atTop
      (𝓝 (μ[X | ⨅ n, m n] ω)) :=
  External.ae_tendsto_condExp_iInf μ m hm hanti hX

private theorem simpleFunc_tendsto_eLpNorm_condExp_iInf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    (S : SimpleFunc Ω ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    Tendsto (fun n => eLpNorm (μ[S | m n] - μ[S | ⨅ n, m n]) p μ)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := S.exists_forall_norm_le
  have hmeas (n : ℕ) : AEStronglyMeasurable (μ[S | m n]) μ :=
    integrable_condExp.aestronglyMeasurable
  have hbound (n : ℕ) : (‖μ[S | m n] ·‖ₑ) ≤ᵐ[μ] (‖(fun _ : Ω => C) ·‖ₑ) := by
    filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (μ := μ) (m := m n)
      (ae_of_all _ hC)] with ω hω
    exact enorm_le_iff_norm_le.mpr (hω.trans (le_abs_self C))
  have hui : UnifIntegrable (fun n => μ[S | m n]) p μ :=
    (unifIntegrable_const hp hp_top (memLp_const C)).ae_mono hmeas hbound
  exact tendsto_Lp_finite_of_tendsto_ae hp hp_top hmeas
    ((S.memLp_of_isFiniteMeasure p μ).condExp hp) hui
    (External.ae_tendsto_condExp_iInf μ m hm hanti (S.memLp_of_isFiniteMeasure 2 μ))

private theorem eLpNorm_condExp_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {X S : Ω → ℝ}
    (hX : MemLp X p μ) (hS : MemLp S p μ) :
    eLpNorm (μ[X | m] - μ[S | m]) p μ ≤ eLpNorm (X - S) p μ := by
  rw [← eLpNorm_congr_ae (condExp_sub (hX.integrable hp) (hS.integrable hp) m)]
  exact eLpNorm_condExp_le_eLpNorm (X - S) hp

/-- Reverse conditional expectations converge in every finite Lᵖ space,
including L¹, on a finite-measure space. -/
theorem tendsto_eLpNorm_condExp_iInf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {X : Ω → ℝ} (hX : MemLp X p μ) :
    Tendsto (fun n => eLpNorm (μ[X | m n] - μ[X | ⨅ n, m n]) p μ)
      atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨S, hS, hSlp⟩ := hX.exists_simpleFunc_eLpNorm_sub_lt hp_top
    (ENNReal.div_pos hε.ne' (by norm_num : (3 : ℝ≥0∞) ≠ ∞)).ne'
  have hconv := simpleFunc_tendsto_eLpNorm_condExp_iInf μ m hm hanti S hp hp_top
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hconv (ε / 3)
    (ENNReal.div_pos hε.ne' (by norm_num : (3 : ℝ≥0∞) ≠ ∞))] with n hn
  have heq : μ[X | m n] - μ[X | ⨅ n, m n] =
      (μ[X | m n] - μ[S | m n]) + (μ[S | m n] - μ[S | ⨅ n, m n]) +
      (μ[S | ⨅ n, m n] - μ[X | ⨅ n, m n]) := by
    ext ω
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [heq]
  calc
    _ ≤ eLpNorm (μ[X | m n] - μ[S | m n]) p μ +
        eLpNorm (μ[S | m n] - μ[S | ⨅ n, m n]) p μ +
        eLpNorm (μ[S | ⨅ n, m n] - μ[X | ⨅ n, m n]) p μ :=
      (eLpNorm_add_le hp).trans (add_le_add (eLpNorm_add_le hp) le_rfl)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
      apply add_le_add
      · exact add_le_add ((eLpNorm_condExp_sub_le μ (m n) hp hX hSlp).trans hS.le) hn
      · rw [← eLpNorm_neg, neg_sub]
        exact (eLpNorm_condExp_sub_le μ (⨅ n, m n) hp hX hSlp).trans hS.le
    _ = ε := ENNReal.add_thirds ε


/-- Reverse conditional expectations of an integrable real random variable
converge almost everywhere to the conditional expectation on the intersection. -/
theorem ae_tendsto_condExp_iInf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {X : Ω → ℝ} (hX : Integrable X μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[X | m n] ω) atTop
      (𝓝 (μ[X | ⨅ n, m n] ω)) := by
  let g : Ω → ℝ := μ[X | ⨅ n, m n]
  have hgi : Integrable g μ := integrable_condExp
  have hgmeas : @Measurable Ω ℝ (⨅ n, m n) inferInstance g :=
    stronglyMeasurable_condExp.measurable
  have heq (n : ℕ) : μ[X-g | m n] =ᵐ[μ] μ[X | m n] - g := by
    have h := condExp_sub hX hgi (m n)
    rw [condExp_of_stronglyMeasurable (hm n)
      ((hgmeas.mono (iInf_le m n) le_rfl).stronglyMeasurable) hgi] at h
    exact h
  have hlim : Tendsto (fun n => eLpNorm (μ[X | m n] - g) 1 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_condExp_iInf μ m hm hanti le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hX)
  have hzero : Tendsto (fun n => ENNReal.ofReal (∫ ω, |μ[X-g | m n] ω| ∂μ))
      atTop (𝓝 0) := by
    convert hlim using 1
    funext n
    have hint : Integrable (μ[X-g | m n]) μ := integrable_condExp
    rw [← eLpNorm_congr_ae (heq n),
      eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_enorm hint
  have hAE := External.ae_tendsto_condExp_zero_of_tendsto_integral_abs
    μ m hm hanti (X-g) hzero
  have hall : ∀ᵐ ω ∂μ, ∀ n, μ[X-g | m n] ω = μ[X | m n] ω - g ω :=
    ae_all_iff.mpr heq
  filter_upwards [hAE, hall] with ω hω hωeq
  have h := hω.add_const (g ω)
  simpa only [hωeq, sub_add_cancel, zero_add] using h

/-- Reverse conditional convergence, with all Lᵖ membership facts, for the
real exponents in Proposition 2.7. -/
theorem reverse_condExp_convergence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {X : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) (hX : MemLp X (ENNReal.ofReal p) μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => μ[X | m n] ω) atTop
      (𝓝 (μ[X | ⨅ n, m n] ω))) ∧
    (∀ n, MemLp (μ[X | m n]) (ENNReal.ofReal p) μ) ∧
    MemLp (μ[X | ⨅ n, m n]) (ENNReal.ofReal p) μ ∧
    Tendsto (fun n => eLpNorm (μ[X | m n] - μ[X | ⨅ n, m n])
      (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  exact ⟨ae_tendsto_condExp_iInf μ m hm hanti (hX.integrable hp'),
    fun _ => hX.condExp hp', hX.condExp hp',
    tendsto_eLpNorm_condExp_iInf μ m hm hanti hp' ENNReal.ofReal_ne_top hX⟩

end ExchangeableArrays
