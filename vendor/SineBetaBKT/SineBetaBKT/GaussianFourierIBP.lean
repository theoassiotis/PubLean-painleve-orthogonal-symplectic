module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import SineBetaBKT.FourierBounds

/-! Gaussian tilt differentiation and the recursive integration by parts in Lemma 3.1 Step 4.
The Cameron–Martin shift identity and its left derivative are explicit source hypotheses. -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaBKT.GaussianIBP

noncomputable def tiltKernel {α : Type*} (G : α → ℂ) (Z : α → ℝ) (s : ℝ) (ω : α) : ℂ :=
  G ω * (Real.exp (s * Z ω - s ^ 2 / 2) : ℂ)

noncomputable def tiltKernelDeriv {α : Type*} (G : α → ℂ) (Z : α → ℝ) (s : ℝ) (ω : α) : ℂ :=
  G ω * ((Real.exp (s * Z ω - s ^ 2 / 2) * (Z ω - s) : ℝ) : ℂ)

noncomputable def tiltEnvelope {α : Type*} (G : α → ℂ) (Z : α → ℝ) (ω : α) : ℝ :=
  ‖G ω‖ * (|Z ω| + 1) * Real.exp |Z ω|

noncomputable def tiltedExpectation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (G : α → ℂ) (Z : α → ℝ) (s : ℝ) : ℂ :=
  ∫ ω, tiltKernel G Z s ω ∂μ

theorem norm_le_tiltEnvelope {α : Type*} (G : α → ℂ) (Z : α → ℝ) (ω : α) :
    ‖G ω‖ ≤ tiltEnvelope G Z ω := by
  have hplus : 1 ≤ |Z ω| + 1 := by linarith [abs_nonneg (Z ω)]
  have hexp : 1 ≤ Real.exp |Z ω| := Real.one_le_exp (abs_nonneg _)
  have hprod := mul_le_mul hplus hexp (by norm_num : (0 : ℝ) ≤ 1) (by linarith [abs_nonneg (Z ω)])
  have h := mul_le_mul_of_nonneg_left hprod (norm_nonneg (G ω))
  simpa only [one_mul, mul_one, tiltEnvelope, mul_assoc] using h

theorem hasDerivAt_tiltKernel {α : Type*} (G : α → ℂ) (Z : α → ℝ) (s : ℝ) (ω : α) :
    HasDerivAt (fun t => tiltKernel G Z t ω) (tiltKernelDeriv G Z s ω) s := by
  have h := (((hasDerivAt_id s).mul_const (Z ω)).sub
    (((hasDerivAt_id s).pow 2).div_const 2)).exp
  convert h.ofReal_comp.const_mul (G ω) using 1
  · rfl
  · simp only [tiltKernelDeriv, id_eq, mul_one, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
    congr 2
    push_cast
    ring

/-- The exact first-moment exponential envelope controls all tilt derivatives for `|s|<1`. -/
theorem norm_tiltKernelDeriv_le {α : Type*} (G : α → ℂ) (Z : α → ℝ)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (ω : α) :
    ‖tiltKernelDeriv G Z s ω‖ ≤ tiltEnvelope G Z ω := by
  have hsabs : |s| ≤ 1 := (abs_lt.mpr hs).le
  have hproduct : s * Z ω ≤ |Z ω| := by
    have h := le_abs_self (s * Z ω)
    rw [abs_mul] at h
    have h' := mul_le_mul_of_nonneg_right hsabs (abs_nonneg (Z ω))
    nlinarith
  have hexp : Real.exp (s * Z ω - s ^ 2 / 2) ≤ Real.exp |Z ω| := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg s]
  have habs : |Z ω - s| ≤ |Z ω| + 1 := (abs_sub _ _).trans (by linarith)
  rw [tiltKernelDeriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul hexp habs (abs_nonneg _) (Real.exp_pos _).le) (norm_nonneg (G ω))
  calc
    _ ≤ ‖G ω‖ * (Real.exp |Z ω| * (|Z ω| + 1)) := h
    _ = _ := by unfold tiltEnvelope; ring

/-- Dominated differentiation of the right side of (13), valid for complex-valued `G`.
No probability normalization is needed for this analytic statement. -/
theorem hasDerivAt_tiltedExpectation_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℂ} {Z : α → ℝ}
    (hG : AEStronglyMeasurable G μ) (hZ : Measurable Z)
    (hdom : Integrable (tiltEnvelope G Z) μ) :
    HasDerivAt (tiltedExpectation μ G Z) (∫ ω, G ω * (Z ω : ℂ) ∂μ) 0 := by
  have hGi : Integrable G μ := hdom.mono' hG (Eventually.of_forall (norm_le_tiltEnvelope G Z))
  have hmeas (s : ℝ) : AEStronglyMeasurable (tiltKernel G Z s) μ := by
    apply hG.mul
    apply Measurable.aestronglyMeasurable
    apply Complex.continuous_ofReal.measurable.comp
    apply Real.continuous_exp.measurable.comp
    exact (measurable_const.mul hZ).sub measurable_const
  have hF0 : tiltKernel G Z 0 = G := by
    funext ω
    simp [tiltKernel]
  have hD0 : tiltKernelDeriv G Z 0 = (fun ω => G ω * (Z ω : ℂ)) := by
    funext ω
    simp [tiltKernelDeriv]
  have hdmeas : AEStronglyMeasurable (tiltKernelDeriv G Z 0) μ := by
    rw [hD0]
    exact hG.mul (Complex.continuous_ofReal.measurable.comp hZ).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := tiltKernel G Z) (F' := tiltKernelDeriv G Z)
    (bound := tiltEnvelope G Z) (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall hmeas) (by rw [hF0]; exact hGi) hdmeas
    (Eventually.of_forall (fun ω s hs => norm_tiltKernelDeriv_le G Z hs ω)) hdom
    (Eventually.of_forall (fun ω s _ => hasDerivAt_tiltKernel G Z s ω))
  convert h.2 using 1
  · rfl
  · rw [hD0]

/-- The derivative appearing on the right of (13) is itself integrable. -/
theorem integrable_tilted_derivative_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℂ} {Z : α → ℝ}
    (hG : AEStronglyMeasurable G μ) (hZ : Measurable Z)
    (hdom : Integrable (tiltEnvelope G Z) μ) :
    Integrable (fun ω => G ω * (Z ω : ℂ)) μ := by
  apply hdom.mono' (hG.mul (Complex.continuous_ofReal.measurable.comp hZ).aestronglyMeasurable)
  apply Eventually.of_forall
  intro ω
  change ‖G ω * (Z ω : ℂ)‖ ≤ tiltEnvelope G Z ω
  simpa only [tiltKernelDeriv, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_div, sub_zero, Real.exp_zero, one_mul] using
      norm_tiltKernelDeriv_le G Z (s := 0) (by constructor <;> norm_num) ω

/-- Comparing the named left derivative of the source shift identity with its differentiated
Gaussian tilt gives the Gaussian integration-by-parts equality. -/
theorem compare_shift_derivative
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℂ} {Z : α → ℝ}
    {left : ℝ → ℂ} {D : ℂ}
    (hG : AEStronglyMeasurable G μ) (hZ : Measurable Z)
    (hdom : Integrable (tiltEnvelope G Z) μ)
    (hshift : left =ᶠ[𝓝 (0 : ℝ)] tiltedExpectation μ G Z)
    (hleft : HasDerivAt left D 0) : D = ∫ ω, G ω * (Z ω : ℂ) ∂μ := by
  exact hleft.unique ((hasDerivAt_tiltedExpectation_zero hG hZ hdom).congr_of_eventuallyEq hshift)

/-- The source recursive weight `Z H/L − ∂λ(H/L)` evaluated at zero. -/
noncomputable def nextWeight {α : Type*} (Z H L dRatio : α → ℝ) (ω : α) : ℝ :=
  Z ω * H ω / L ω - dRatio ω

/-- One recursive integration-by-parts step. In the source, `A=f(F₀)`, `A'=f'(F₀)`, and
`dRatio=∂λ(Hⱼ/L)|₀`. The shift identity and the left differentiation are kept explicit. -/
theorem recursive_ibp_step
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A A' : α → ℂ} {Z H L dRatio : α → ℝ} {left : ℝ → ℂ}
    (hG : AEStronglyMeasurable (fun ω => A ω * ((H ω / L ω : ℝ) : ℂ)) μ)
    (hZ : Measurable Z)
    (hdom : Integrable (tiltEnvelope (fun ω => A ω * ((H ω / L ω : ℝ) : ℂ)) Z) μ)
    (hRatio : Integrable (fun ω => A ω * (dRatio ω : ℂ)) μ)
    (hshift : left =ᶠ[𝓝 (0 : ℝ)]
      tiltedExpectation μ (fun ω => A ω * ((H ω / L ω : ℝ) : ℂ)) Z)
    (hleft : HasDerivAt left
      ((∫ ω, A' ω * (H ω : ℂ) ∂μ) + ∫ ω, A ω * (dRatio ω : ℂ) ∂μ) 0) :
    (∫ ω, A' ω * (H ω : ℂ) ∂μ) = ∫ ω, A ω * (nextWeight Z H L dRatio ω : ℂ) ∂μ := by
  have hcompare := compare_shift_derivative hG hZ hdom hshift hleft
  have hZi : Integrable (fun ω => A ω * ((Z ω * H ω / L ω : ℝ) : ℂ)) μ := by
    convert integrable_tilted_derivative_zero hG hZ hdom using 1
    funext ω
    push_cast
    ring
  have hsum : (∫ ω, A' ω * (H ω : ℂ) ∂μ) + (∫ ω, A ω * (dRatio ω : ℂ) ∂μ) =
      ∫ ω, A ω * ((Z ω * H ω / L ω : ℝ) : ℂ) ∂μ := by
    apply hcompare.trans
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    push_cast
    ring
  have hsplit : (∫ ω, A ω * (nextWeight Z H L dRatio ω : ℂ) ∂μ) =
      (∫ ω, A ω * ((Z ω * H ω / L ω : ℝ) : ℂ) ∂μ) -
        ∫ ω, A ω * (dRatio ω : ℂ) ∂μ := by
    simp_rw [nextWeight, Complex.ofReal_sub, mul_sub]
    exact integral_sub hZi hRatio
  rw [hsplit]
  linear_combination hsum

/-- Iterating the source integration-by-parts step transfers every derivative to the weights. -/
theorem iterated_ibp_identity
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : α → ℂ} {H : ℕ → α → ℝ} {κ : ℂ}
    (hzero : ∀ ω, H 0 ω = 1)
    (hstep : ∀ j : ℕ, (∫ ω, (κ * A ω) * (H j ω : ℂ) ∂μ) =
      ∫ ω, A ω * (H (j + 1) ω : ℂ) ∂μ) (m : ℕ) :
    κ ^ m * (∫ ω, A ω ∂μ) = ∫ ω, A ω * (H m ω : ℂ) ∂μ := by
  induction m with
  | zero =>
      simp only [pow_zero, one_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun ω => by dsimp only; rw [hzero]; simp)
  | succ m ih =>
      calc
        κ ^ (m + 1) * (∫ ω, A ω ∂μ) = κ * (κ ^ m * (∫ ω, A ω ∂μ)) := by rw [pow_succ]; ring
        _ = κ * (∫ ω, A ω * (H m ω : ℂ) ∂μ) := by rw [ih]
        _ = ∫ ω, A ω * (H (m + 1) ω : ℂ) ∂μ := by
          simpa only [mul_assoc, integral_const_mul] using hstep m

/-- Integrability of a weighted unit-modulus Fourier character follows from the weight's L¹ bound. -/
theorem integrable_unit_phase_weight
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : α → ℂ} {H : α → ℝ}
    (hA : AEStronglyMeasurable A μ) (hphase : ∀ ω, ‖A ω‖ = 1) (hH : Integrable H μ) :
    Integrable (fun ω => A ω * (H ω : ℂ)) μ := by
  apply hH.norm.mono'
    (hA.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hH.aestronglyMeasurable))
  apply Eventually.of_forall
  intro ω
  change ‖A ω * (H ω : ℂ)‖ ≤ ‖H ω‖
  simp only [norm_mul, hphase, one_mul, Complex.norm_real, le_refl]

/-- The Fourier decay estimate is derived from the iterated identities and weight moments. -/
theorem fourier_ibp_power_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : α → ℂ} {H : ℕ → α → ℝ} (n : ℤ) (m : ℕ)
    (hA : AEStronglyMeasurable A μ) (hphase : ∀ ω, ‖A ω‖ = 1)
    (hzero : ∀ ω, H 0 ω = 1) (hHm : Integrable (H m) μ)
    (hstep : ∀ j : ℕ, (∫ ω, (Complex.I * (n : ℂ) * A ω) * (H j ω : ℂ) ∂μ) =
      ∫ ω, A ω * (H (j + 1) ω : ℂ) ∂μ) :
    Integrable (fun ω => A ω * (H m ω : ℂ)) μ ∧
      |(n : ℝ)| ^ m * ‖∫ ω, A ω ∂μ‖ ≤ ∫ ω, |H m ω| ∂μ := by
  refine ⟨integrable_unit_phase_weight hA hphase hHm, ?_⟩
  have hid := congrArg norm (iterated_ibp_identity hzero hstep m)
  simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_intCast, one_mul] at hid
  calc
    _ = ‖∫ ω, A ω * (H m ω : ℂ) ∂μ‖ := hid
    _ ≤ ∫ ω, ‖A ω * (H m ω : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun ω => by
        dsimp only
        rw [norm_mul, hphase, one_mul, Complex.norm_real, Real.norm_eq_abs])

/-- Replacing `|n|` by the source polynomial mode weight also covers the zero mode. -/
theorem fourier_ibp_modeWeight_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {A : α → ℂ} {H : ℕ → α → ℝ} {C : ℝ} (n : ℤ) (s : ℕ) (hC : 0 ≤ C)
    (hA : AEStronglyMeasurable A μ) (hphase : ∀ ω, ‖A ω‖ = 1)
    (hzero : ∀ ω, H 0 ω = 1) (hHs : Integrable (H s) μ)
    (hMoment : (∫ ω, |H s ω| ∂μ) ≤ C)
    (hstep : ∀ j : ℕ, (∫ ω, (Complex.I * (n : ℂ) * A ω) * (H j ω : ℂ) ∂μ) =
      ∫ ω, A ω * (H (j + 1) ω : ℂ) ∂μ) :
    Fourier.modeWeight n ^ s * ‖∫ ω, A ω ∂μ‖ ≤ (2 : ℝ) ^ s * (C + 1) := by
  have h2 : 1 ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  by_cases hn : n = 0
  · subst n
    simp only [Fourier.modeWeight, Int.cast_zero, abs_zero, add_zero, one_pow, one_mul]
    have hnorm : ‖∫ ω, A ω ∂μ‖ ≤ 1 := by
      calc
        _ ≤ ∫ ω, ‖A ω‖ ∂μ := norm_integral_le_integral_norm _
        _ = 1 := by simp only [hphase]; simp
    have hmul := mul_le_mul h2 (by linarith : 1 ≤ C + 1) (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    linarith
  · have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hw : Fourier.modeWeight n ≤ 2 * |(n : ℝ)| := by unfold Fourier.modeWeight; linarith
    have hpow := pow_le_pow_left₀ (zero_le_one.trans (Fourier.one_le_modeWeight n)) hw s
    have hbound := (fourier_ibp_power_bound n s hA hphase hzero hHs hstep).2.trans hMoment
    calc
      _ ≤ (2 * |(n : ℝ)|) ^ s * ‖∫ ω, A ω ∂μ‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ s * (|(n : ℝ)| ^ s * ‖∫ ω, A ω ∂μ‖) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ s * C := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith : C ≤ C + 1) (by positivity)

/-- The source Fourier character is an eigenfunction of angular differentiation. -/
theorem hasDerivAt_fourier_character (n : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
      (Complex.I * (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) θ := by
  convert (((hasDerivAt_id θ).ofReal_comp).const_mul (Complex.I * (n : ℂ))).cexp using 1
  · rfl
  · simp only [id_eq, Complex.ofReal_one, mul_one]
    ring

/-- Uniform recursive-weight moments survive the source Markov conditioning and give all
polynomial Fourier bounds. Its inputs are integration-by-parts identities and L¹ moments,
not a Fourier decay assertion. The conditional probability spaces may depend on both `x` and
the entrance phase index. -/
theorem hasAllPowerBounds_of_markov_ibp
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : ℝ → β → Measure α} {ν : ℝ → Measure β}
    {A : ℝ → β → ℤ → α → ℂ} {H : ℝ → β → ℕ → α → ℝ}
    {q : ℝ → Fourier.Modes}
    (hμ : ∀ x : ℝ, 1 ≤ x → ∀ η, IsProbabilityMeasure (μ x η))
    (hν : ∀ x : ℝ, 1 ≤ x → IsProbabilityMeasure (ν x))
    (hA : ∀ x : ℝ, 1 ≤ x → ∀ η n, AEStronglyMeasurable (A x η n) (μ x η))
    (hphase : ∀ x : ℝ, 1 ≤ x → ∀ η n ω, ‖A x η n ω‖ = 1)
    (hzero : ∀ x : ℝ, 1 ≤ x → ∀ η ω, H x η 0 ω = 1)
    (hMoments : ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ η,
      Integrable (H x η s) (μ x η) ∧ (∫ ω, |H x η s ω| ∂μ x η) ≤ C)
    (hstep : ∀ x : ℝ, 1 ≤ x → ∀ η (n : ℤ) (j : ℕ),
      (∫ ω, (Complex.I * (n : ℂ) * A x η n ω) * (H x η j ω : ℂ) ∂μ x η) =
        ∫ ω, A x η n ω * (H x η (j + 1) ω : ℂ) ∂μ x η)
    (hMarkov : ∀ x : ℝ, 1 ≤ x → ∀ n : ℤ,
      q x n = ∫ η, (∫ ω, A x η n ω ∂μ x η) ∂ν x) :
    Fourier.HasAllPowerBounds q 0 := by
  intro s
  obtain ⟨C, hC, hM⟩ := hMoments s
  refine ⟨(2 : ℝ) ^ s * (C + 1), by positivity, ?_⟩
  intro x hx n
  have : IsProbabilityMeasure (ν x) := hν x hx
  have hw : 0 ≤ Fourier.modeWeight n ^ s :=
    pow_nonneg (zero_le_one.trans (Fourier.one_le_modeWeight n)) s
  have hconditional (η : β) : Fourier.modeWeight n ^ s * ‖∫ ω, A x η n ω ∂μ x η‖ ≤
      (2 : ℝ) ^ s * (C + 1) := by
    have : IsProbabilityMeasure (μ x η) := hμ x hx η
    exact fourier_ibp_modeWeight_bound n s hC (hA x hx η n) (hphase x hx η n)
      (hzero x hx η) (hM x hx η).1 (hM x hx η).2 (hstep x hx η n)
  have hi := norm_integral_le_of_norm_le_const (μ := ν x)
    (f := fun η => ((Fourier.modeWeight n ^ s : ℝ) : ℂ) * (∫ ω, A x η n ω ∂μ x η))
    (C := (2 : ℝ) ^ s * (C + 1)) (Eventually.of_forall (fun η => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      exact hconditional η))
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw] at hi
  rw [hMarkov x hx n]
  have hνreal : (ν x).real univ = 1 := by simp
  simpa only [hνreal, mul_one, neg_zero, Real.rpow_zero] using hi

end SineBetaBKT.GaussianIBP
