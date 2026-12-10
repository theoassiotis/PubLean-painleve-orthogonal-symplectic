import ExchangeableArrays.LargeRankFourierRows
import ExchangeableArrays.LargeRankFourierTransport
import ExchangeableArrays.HuaPickrellCoefficientLaw

/-! Equation (72) for the joint weighted Fourier moments, including time zero. -/

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ExchangeableArrays

noncomputable section

private def coefficientEnvelope (c : ℕ → ℝ) : ℝ := 1 + ‖c 1‖ + 2 * ‖c 2‖

private theorem coefficientEnvelope_nonneg (c : ℕ → ℝ) : 0 ≤ coefficientEnvelope c := by
  unfold coefficientEnvelope
  positivity

private theorem coefficientEnvelope_cornerSpectrum (N : ℕ) (H : InfiniteHermitian) :
    coefficientEnvelope (fun j => coefficient N j H) = shiftedRowEnvelope (cornerSpectrumRow N H) := by
  unfold coefficientEnvelope shiftedRowEnvelope
  simp only [coefficient_eq_elementaryOfCorner, elementaryOfCorner_eq_rowElementary_spectrum,
    Real.norm_eq_abs]
  have h1 : (-1 : ℝ)^1 / (N : ℝ)^1 * rowElementary (cornerSpectrumRow N H) 1 =
      -normalizedRowTrace (cornerSpectrumRow N H) := by
    rw [rowElementary_one_eq_sum, normalizedRowTrace]
    ring
  have h2 : (-1 : ℝ)^2 / (N : ℝ)^2 * rowElementary (cornerSpectrumRow N H) 2 =
      rowElementary (cornerSpectrumRow N H) 2 / (N : ℝ)^2 := by ring
  rw [h1, h2, abs_neg]

private theorem tendstoLp_coefficientEnvelope {μ : Measure InfiniteHermitian} [IsFiniteMeasure μ]
    {p : ℝ} (hp : 1 ≤ p)
    (hc : ∀ d, TendstoLp μ p (fun N => coefficient N d) (coefficientLimit μ d)) :
    TendstoLp μ p (fun N H => coefficientEnvelope (fun d => coefficient N d H))
      (fun H => coefficientEnvelope (fun d => coefficientLimit μ d H)) := by
  let F : Fin 3 → ℕ → InfiniteHermitian → ℝ :=
    ![fun _ _ => 1, fun N H => ‖coefficient N 1 H‖, fun N H => ‖coefficient N 2 H‖]
  let G : Fin 3 → InfiniteHermitian → ℝ :=
    ![fun _ => 1, fun H => ‖coefficientLimit μ 1 H‖, fun H => ‖coefficientLimit μ 2 H‖]
  let a : Fin 3 → ℝ := ![1, 1, 2]
  have hFG (i : Fin 3) : TendstoLp μ p (F i) (G i) := by
    fin_cases i
    · change TendstoLp μ p (fun _ _ => 1) (fun _ => 1)
      refine ⟨fun _ => memLp_const _, memLp_const _, ?_⟩
      simpa only [sub_self, eLpNorm_zero] using (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => (0 : ENNReal)) atTop (𝓝 0))
    · exact tendstoLp_norm (hc 1)
    · exact tendstoLp_norm (hc 2)
  have h := tendstoLp_finset_weightedSum μ hp univ hFG
    (a := fun i _ => a i) (b := a) (fun _ _ => tendsto_const_nhds)
  simpa [coefficientEnvelope, Fin.sum_univ_three, F, G, a, smul_eq_mul] using h

private theorem tendsto_integral_of_coefficientEnvelope {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : ℕ} (hW : 1 ≤ (W : ℝ))
    {B : ℕ → Ω → ℝ} {Blim : Ω → ℝ}
    (hBLp : TendstoLp μ (W : ℝ) B Blim)
    (hBn : ∀ r H, 0 ≤ B r H) (hBlimn : ∀ H, 0 ≤ Blim H)
    {F : ℕ → Ω → ℂ} {G : Ω → ℂ}
    (hFm : ∀ r, AEStronglyMeasurable (F r) μ) (hGm : AEStronglyMeasurable G μ)
    (hFiniteBound : ∀ r H, ‖F r H‖ ≤ (B r H)^W)
    (hLimitBound : ∀ᵐ H ∂μ, ‖G H‖ ≤ (Blim H)^W)
    (hAE : ∀ᵐ H ∂μ, Tendsto (fun r => F r H) atTop (𝓝 (G H))) :
    Integrable G μ ∧ Tendsto (fun r => ∫ H, F r H ∂μ) atTop (𝓝 (∫ H, G H ∂μ)) := by
  have hP : 1 ≤ ENNReal.ofReal (W : ℝ) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hW
  have hPowInt (r : ℕ) : Integrable (fun H => (B r H)^W) μ := by
    convert (hBLp.1 r).integrable_norm_rpow' using 1
    funext H
    rw [ENNReal.toReal_ofReal (Nat.cast_nonneg W), Real.norm_of_nonneg (hBn r H), Real.rpow_natCast]
  have hPowIntLim : Integrable (fun H => (Blim H)^W) μ := by
    convert hBLp.2.1.integrable_norm_rpow' using 1
    funext H
    rw [ENNReal.toReal_ofReal (Nat.cast_nonneg W), Real.norm_of_nonneg (hBlimn H), Real.rpow_natCast]
  have hFi (r : ℕ) : Integrable (F r) μ := (hPowInt r).mono' (hFm r)
    (ae_of_all _ (hFiniteBound r))
  have hGi : Integrable G μ := hPowIntLim.mono' hGm hLimitBound
  have hU := unifIntegrable_of_tendsto_Lp hP ENNReal.ofReal_ne_top hBLp.1 hBLp.2.1 hBLp.2.2
  have hPowerUI : UnifIntegrable (fun r H => (B r H)^W) 1 μ := by
    apply (unifIntegrable_norm_rpow μ (by linarith : 0 < (W : ℝ))
      (fun r => (hBLp.1 r).aestronglyMeasurable) hU).ae_eq
    intro r
    apply ae_of_all
    intro H
    change ‖B r H‖ ^ (W : ℝ) = (B r H)^W
    rw [Real.norm_of_nonneg (hBn r H), Real.rpow_natCast]
  have hFUI : UnifIntegrable F 1 μ := by
    apply unifIntegrable_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hTail⟩ := unifIntegrable_iff.mp hPowerUI ε hε
    refine ⟨δ, hδ, fun r S hS => ?_⟩
    exact (eLpNorm_mono_ae_real (hFm r).restrict (ae_of_all _ (hFiniteBound r))).trans (hTail r S hS)
  exact ⟨hGi, tendsto_integral_of_L1' G (Eventually.of_forall hFi)
    (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hFm
      (memLp_one_iff_integrable.mpr hGi) hFUI hAE)⟩

private theorem one_le_weightedDegree_of_totalMultiplicity_pos {l : ℕ} (n : Fin l → ℕ)
    (hn : 0 < Proposal.totalMultiplicity n) : 1 ≤ Proposal.weightedDegree n := by
  have h := proposal_weightedDegree_eq_maxDeriv_add_totalMultiplicity n
  omega

private theorem shiftedFiniteMoment_div_eq_rankNormalized {l : ℕ} (n : Fin l → ℕ)
    (N : ℕ) (s : ℝ) (hs : -(1/2 : ℝ) < s) (t : ℝ) :
    Proposal.shiftedFiniteMoment n N (s : ℂ) t / (N : ℂ)^Proposal.maxDeriv n =
      (-2 * Complex.I)⁻¹ ^ Proposal.weightedDegree n *
        ∫ x, rankNormalizedShiftedObservable n t x ∂Proposal.finiteLaw N s := by
  simp_rw [rankNormalizedShiftedObservable_eq_div]
  rw [integral_div, Proposal.shiftedFiniteMoment,
    proposal_finiteExpectation_eq_integral_finiteLaw N s hs, div_mul_eq_mul_div, div_div,
    ← pow_add, add_comm (Proposal.totalMultiplicity n), ← proposal_weightedDegree_eq_maxDeriv_add_totalMultiplicity,
    mul_div_assoc]

/-- The paper's weighted joint Fourier moment in the limit of (72). All
orders share the actual coherent finite law and the strict weighted budget. -/
theorem tendsto_proposal_shiftedFiniteMoment_div_power {l : ℕ} (n : Fin l → ℕ)
    (hn : 0 < Proposal.totalMultiplicity n) (s : ℝ) (hs : 0 ≤ s)
    (hW : (Proposal.weightedDegree n : ℝ) < 2 * s + 1) (t : ℝ) :
    Integrable (Proposal.limitObservable n t) (Proposal.pointLaw s hs).toMeasure ∧
    Tendsto (fun N : ℕ => Proposal.shiftedFiniteMoment n N (s : ℂ) t /
      (N : ℂ)^Proposal.maxDeriv n) atTop (𝓝 (Proposal.limitingMoment n s hs t)) := by
  let W := Proposal.weightedDegree n
  have hW1 : 1 ≤ (W : ℝ) := by exact_mod_cast one_le_weightedDegree_of_totalMultiplicity_pos n hn
  have hs0 : 0 < s := by change (W : ℝ) < _ at hW; linarith
  have hp : -(1/2 : ℝ) < s := by linarith
  let μ := (huaPickrellMatrixLaw s hp).toMeasure
  let ν := (Proposal.pointLaw s hs).toMeasure
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (huaPickrellMatrixLaw s hp).toMeasure)
  let V (N : ℕ) (H : InfiniteHermitian) (j : Fin (l+1+1)) := (j.val.factorial : ℝ) * coefficient N j.val H
  let Vlim (H : InfiniteHermitian) (j : Fin (l+1+1)) := (j.val.factorial : ℝ) * coefficientLimit μ j.val H
  let Q (C : JointMoments.Configuration) (j : Fin (l+1+1)) := newtonY (configurationQ C) j.val
  let invRank (r : ℕ) : ℝ := (((r+1 : ℕ) : ℝ)⁻¹)
  let F (r : ℕ) : InfiniteHermitian → ℂ := shiftedFourierOfNewtonVector n t (invRank r) ∘ V (r+1)
  let G : InfiniteHermitian → ℂ := shiftedFourierOfNewtonVector n t 0 ∘ Vlim
  let B (N : ℕ) (H : InfiniteHermitian) := coefficientEnvelope (fun d => coefficient N d H)
  let Blim (H : InfiniteHermitian) := coefficientEnvelope (fun d => coefficientLimit μ d H)
  have hC (d : ℕ) := huaPickrellMatrixLaw_coefficient_convergence s (W : ℝ) hp hW1 hW d
  have hCAll : ∀ᵐ H ∂μ, ∀ d, Tendsto (fun N => coefficient N d H) atTop
      (𝓝 (coefficientLimit μ d H)) := ae_all_iff.mpr (fun d => (hC d).1)
  have hV (N : ℕ) : AEMeasurable (V N) μ :=
    AEMeasurable.of_eval fun j => aemeasurable_const.mul (((hC j.val).2.1 N).aemeasurable)
  have hVlim : AEMeasurable Vlim μ :=
    AEMeasurable.of_eval fun j => aemeasurable_const.mul (hC j.val).2.2.1.aemeasurable
  have hQ : Measurable Q := by
    apply Measurable.of_eval
    intro j
    exact (continuous_newtonY j.val).measurable.comp
      (measurable_pi_iff.mpr fun a => measurable_configurationQ a)
  have hTest (ρ : ℝ) : Continuous (shiftedFourierOfNewtonVector n t ρ) :=
    continuous_shiftedFourierOfNewtonVector_at_rank n t ρ
  have hFm (r : ℕ) : AEStronglyMeasurable (F r) μ :=
    ((hTest (invRank r)).measurable.comp_aemeasurable (hV (r+1))).aestronglyMeasurable
  have hGm : AEStronglyMeasurable G μ := ((hTest 0).measurable.comp_aemeasurable hVlim).aestronglyMeasurable
  have hPoint (H : InfiniteHermitian)
      (h : ∀ d, Tendsto (fun N => coefficient N d H) atTop (𝓝 (coefficientLimit μ d H))) :
      Tendsto (fun r => F r H) atTop (𝓝 (G H)) := by
    have hv : Tendsto (fun r : ℕ => V (r+1) H) atTop (𝓝 (Vlim H)) :=
      tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.mul ((h j.val).comp (tendsto_add_atTop_nat 1))
    have hr : Tendsto invRank atTop (𝓝 0) :=
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hPair : Tendsto (fun r : ℕ => (invRank r, V (r+1) H)) atTop (𝓝 ((0 : ℝ), Vlim H)) :=
      hr.prodMk_nhds hv
    have hTestAt : Tendsto (fun z : ℝ × (Fin (l+1+1) → ℝ) => shiftedFourierOfNewtonVector n t z.1 z.2)
        (𝓝 ((0 : ℝ), Vlim H)) (𝓝 (shiftedFourierOfNewtonVector n t 0 (Vlim H))) :=
      (continuous_shiftedFourierOfNewtonVector n t).continuousAt
    simpa only [Function.comp_def, F, G] using hTestAt.comp hPair
  have hBPoint (H : InfiniteHermitian)
      (h : ∀ d, Tendsto (fun N => coefficient N d H) atTop (𝓝 (coefficientLimit μ d H))) :
      Tendsto (fun r : ℕ => B (r+1) H) atTop (𝓝 (Blim H)) := by
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    exact ((hOne.add (h 1).norm).add ((h 2).norm.const_mul 2)).comp (tendsto_add_atTop_nat 1)
  have hFiniteBound (r : ℕ) (H : InfiniteHermitian) : ‖F r H‖ ≤ (B (r+1) H)^W := by
    have ev : V (r+1) H = fun j => normalizedRowY (cornerSpectrumRow (r+1) H) j.val := by
      funext j
      change (j.val.factorial : ℝ) * coefficient (r+1) j.val H = _
      rw [← newtonY_cornerSpectrum_eq_factorial_mul_coefficient, newtonY_normalizedRowPowerSum]
    change ‖shiftedFourierOfNewtonVector n t (((r+1 : ℕ) : ℝ)⁻¹) (V (r+1) H)‖ ≤ _
    rw [ev, shiftedFourierOfNewtonVector_row (Nat.succ_pos r),
      show B (r+1) H = shiftedRowEnvelope (cornerSpectrumRow (r+1) H) from
        coefficientEnvelope_cornerSpectrum (r+1) H]
    exact norm_rankNormalizedShiftedObservable_le (Nat.succ_pos r) n t _
  have hLimitBound : ∀ᵐ H ∂μ, ‖G H‖ ≤ (Blim H)^W := by
    filter_upwards [hCAll] with H hH
    exact le_of_tendsto_of_tendsto (hPoint H hH).norm ((hBPoint H hH).pow W)
      (Eventually.of_forall fun r => hFiniteBound r H)
  have hBLp : TendstoLp μ (W : ℝ) B Blim := tendstoLp_coefficientEnvelope hW1 (fun d => (hC d).2)
  have hBLpSucc : TendstoLp μ (W : ℝ) (fun r => B (r+1)) Blim :=
    ⟨fun r => hBLp.1 (r+1), hBLp.2.1, hBLp.2.2.comp (tendsto_add_atTop_nat 1)⟩
  obtain ⟨hGi, hIntegral⟩ := tendsto_integral_of_coefficientEnvelope hW1 hBLpSucc
    (fun _ _ => coefficientEnvelope_nonneg _) (fun _ => coefficientEnvelope_nonneg _)
    hFm hGm hFiniteBound hLimitBound (hCAll.mono hPoint)
  have hMap : μ.map Vlim = ν.map Q := map_huaPickrell_coefficientLimits_eq_configurationNewton s hs0 (l+1)
  have hIntQ : Integrable (Proposal.limitObservable n t) ν := by
    have h := (integrable_map_measure (hTest 0).aestronglyMeasurable hVlim).mpr hGi
    rw [hMap, integrable_map_measure (hTest 0).aestronglyMeasurable hQ.aemeasurable] at h
    simpa only [Function.comp_def, Q, shiftedFourierOfNewtonVector_configuration] using h
  have hLimitEq : (∫ H, G H ∂μ) = ∫ C, Proposal.limitObservable n t C ∂ν := by
    have h := congrArg (fun m : Measure (Fin (l+1+1) → ℝ) =>
      ∫ v, shiftedFourierOfNewtonVector n t 0 v ∂m) hMap
    rw [integral_map hVlim (hTest 0).aestronglyMeasurable,
      integral_map hQ.aemeasurable (hTest 0).aestronglyMeasurable] at h
    simpa only [G, Function.comp_def, Q, shiftedFourierOfNewtonVector_configuration] using h
  have hFiniteEq (r : ℕ) : (∫ H, F r H ∂μ) =
      ∫ x, rankNormalizedShiftedObservable n t x ∂Proposal.finiteLaw (r+1) s := by
    have h := integral_factorialCoefficient_eq_finiteLaw s hp r (l+1)
      (shiftedFourierOfNewtonVector n t (invRank r)) (hTest (invRank r)).measurable
    simpa only [F, Function.comp_def, V, invRank, shiftedFourierOfNewtonVector_row (Nat.succ_pos r)] using h
  refine ⟨hIntQ, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  rw [hLimitEq] at hIntegral
  simpa only [shiftedFiniteMoment_div_eq_rankNormalized n _ s hp, Proposal.limitingMoment, hFiniteEq]
    using (hIntegral.const_mul ((-2 * Complex.I)⁻¹ ^ W))

/-- The joint limit has the same continuous Fourier extension to time zero
as the finite-rank integrals. -/
theorem continuous_proposal_limitingMoment {l : ℕ} (n : Fin l → ℕ)
    (hn : 0 < Proposal.totalMultiplicity n) (s : ℝ) (hs : 0 ≤ s)
    (hW : (Proposal.weightedDegree n : ℝ) < 2 * s + 1) :
    Continuous (Proposal.limitingMoment n s hs) := by
  have h := (tendsto_proposal_shiftedFiniteMoment_div_power n hn s hs hW 0).1
  have hi : Integrable (fun C : JointMoments.Configuration =>
      ∏ j, (Proposal.q (Proposal.order j) C : ℂ)^n j) (Proposal.pointLaw s hs).toMeasure := by
    change Integrable (fun C => Proposal.limitObservable n 0 C) (Proposal.pointLaw s hs).toMeasure at h
    simpa only [Proposal.limitObservable, Proposal.fourierPhase, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, one_mul] using h
  unfold Proposal.limitingMoment
  exact (continuous_integral_fourier_mul JointMoments.Configuration.measurable_principalValue hi).const_mul
      ((-2 * Complex.I)⁻¹ ^ Proposal.weightedDegree n)

theorem proposal_limitingMoment_representsFromRight {l : ℕ} (n : Fin l → ℕ)
    (hn : 0 < Proposal.totalMultiplicity n) (s : ℝ) (hs : 0 ≤ s)
    (hW : (Proposal.weightedDegree n : ℝ) < 2 * s + 1) (g : ℝ → ℂ)
    (hg : ∀ t, 0 < t → g t = Proposal.limitingMoment n s hs t) :
    Proposal.RepresentsFromRight (Proposal.limitingMoment n s hs) g :=
  ⟨hg, tendsto_from_right_of_eqOn (continuous_proposal_limitingMoment n hn s hs hW).continuousAt hg⟩

end

end ExchangeableArrays
