import ExchangeableArrays.ApplicationConventions
import ExchangeableArrays.HuaPickrellCoefficientLaw
import ExchangeableArrays.HaarAsymptoticNormalization

/-! Real characteristic derivative mixed moments on the coherent Hua–Pickrell law. -/

open CauchyMoments Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace ExchangeableArrays

noncomputable section

private def xiFromElementary (N n D : ℕ) (hn : n ≤ D) (v : Fin (D+1) → ℝ) : ℝ :=
  (∑ l ∈ (range (n+1)).attach, characteristicCoefficient N n l.val *
    v ⟨l.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ (mem_range.mp l.property)).trans hn)⟩) /
    (N : ℝ)^n

private theorem xiFromElementary_row (N n D : ℕ) (hn : n ≤ D) (x : Fin N → ℝ) :
    xiFromElementary N n D hn (fun l => rowElementary x l.val) =
      characteristicXi N n x / (N : ℝ)^n := by
  change (∑ l ∈ (range (n+1)).attach,
    characteristicCoefficient N n l.val * rowElementary x l.val) / (N : ℝ)^n =
    (∑ l ∈ range (n+1), characteristicCoefficient N n l * rowElementary x l) / (N : ℝ)^n
  exact congrArg (fun a : ℝ => a / (N : ℝ)^n)
    (Finset.sum_attach (range (n+1)) (fun l => characteristicCoefficient N n l * rowElementary x l))

private theorem measurable_xiFromElementary (N n D : ℕ) (hn : n ≤ D) :
    Measurable (xiFromElementary N n D hn) := by
  unfold xiFromElementary
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro l _
  exact measurable_const.mul (measurable_pi_apply _)

theorem huaPickrell_real_normalizedDerivative_mixed_limit {k : ℕ} (n : Fin k → ℕ)
    (h : Fin k → ℝ) (hh : ∀ j, 0 ≤ h j) (hs : 0 < ∑ j, h j) :
    let s := ∑ j, h j
    let hp : -(1/2 : ℝ) < s := by linarith
    let ν := (JointMoments.huaPickrellConfiguration s hp).toMeasure
    Integrable (fun C => ∏ j, |newtonY (configurationQ C) (n j)|^(2*h j)) ν ∧
    Tendsto (fun N : ℕ => ∫ x, ∏ j,
      (|characteristicXi N (n j) x| / (N : ℝ)^(n j))^(2*h j)
      ∂generalizedCauchyEigenvalueMeasure s N (by linarith)) atTop
      (𝓝 (∫ C, ∏ j, |newtonY (configurationQ C) (n j)|^(2*h j) ∂ν)) := by
  intro s hp ν
  have hs' : 0 < s := hs
  have hk : 0 < k := by
    by_contra! hz
    have hk : k = 0 := by omega
    subst k
    simp at hs
  let p := max 1 (2*s)
  have h1 : 1 ≤ p := le_max_left _ _
  have hps : p < 2*s+1 := max_lt (by linarith) (by linarith)
  let μ := (huaPickrellMatrixLaw s hp).toMeasure
  let : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (huaPickrellMatrixLaw s hp).toMeasure)
  have hc (d : ℕ) := huaPickrellMatrixLaw_coefficient_convergence s p hp h1 hps d
  have hcae : ∀ᵐ H ∂μ, ∀ d, Tendsto (fun N => coefficient N d H) atTop
      (𝓝 (coefficientLimit μ d H)) := ae_all_iff.mpr (fun d => (hc d).1)
  have hlp (j : Fin k) := tendstoLp_normalizedXiOfMatrix h1 (n j) (fun d => (hc d).2)
  have hae (j : Fin k) := hcae.mono (fun H hH => tendsto_normalizedXiOfMatrix H (n j) hH)
  have hR : (∑ j, 2*h j) ≤ p := by rw [← mul_sum]; exact le_max_right _ _
  obtain ⟨_, hInt, hLim⟩ := tendsto_integral_mixedNormProduct hk (fun j => 2*h j)
    (fun j => mul_nonneg (by norm_num) (hh j)) h1 hR _ _ hlp hae
  let D := univ.sup n
  have hn (j : Fin k) : n j ≤ D := Finset.le_sup (mem_univ j)
  let T (v : Fin (D+1) → ℝ) := ∏ j, |v ⟨n j, Nat.lt_succ_of_le (hn j)⟩|^(2*h j)
  have hT : Measurable T := by
    unfold T
    apply Finset.measurable_fun_prod
    intro j _
    fun_prop
  obtain ⟨hi, he⟩ := configurationNewton_transport s hs' D T hT
  refine ⟨hi.mpr ?_, ?_⟩
  · change Integrable (fun H => ∏ j, |(n j).factorial * coefficientLimit μ (n j) H|^(2*h j)) μ
    simpa only [Real.norm_eq_abs] using hInt
  change (∫ C, ∏ j, |newtonY (configurationQ C) (n j)|^(2*h j) ∂ν) = _ at he
  simp only [T, Real.norm_eq_abs] at he hLim
  rw [he]
  apply hLim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  let F (v : Fin (D+1) → ℝ) := ∏ j, |xiFromElementary N (n j) D (hn j) v|^(2*h j)
  have hF : Measurable F := by
    unfold F
    apply Finset.measurable_fun_prod
    intro j _
    simpa only [Real.norm_eq_abs] using
      (measurable_xiFromElementary N (n j) D (hn j)).norm.pow_const (2*h j)
  have hEV (x : Fin N → ℝ) :
      F (fun l => rowElementary x l.val) =
        ∏ j, (|characteristicXi N (n j) x| / (N : ℝ)^(n j))^(2*h j) := by
    unfold F
    have e (j : Fin k) : |(N : ℝ)^(n j)| = (N : ℝ)^(n j) :=
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg N) _)
    simp_rw [xiFromElementary_row, abs_div, e]
  have hMV (H : InfiniteHermitian) :
      F (fun l => elementaryOfCorner N l.val H) =
        ∏ j, |normalizedXiOfMatrix N (n j) H|^(2*h j) := by
    unfold F
    simp_rw [elementaryOfCorner_eq_rowElementary_spectrum, xiFromElementary_row,
      normalizedXiOfMatrix_eq_cornerSpectrum hN]
  have h := integral_elementaryOfCorner_finVector_labeled s hp N D F hF
  rw [huaPickrellLabeledLaw_eq_generalizedCauchyEigenvalueMeasure s hp hN] at h
  simp_rw [hEV, hMV] at h
  exact h


 
theorem theorem1_4_real {k : ℕ} (n : Fin k → ℕ) (h : Fin k → ℝ)
    (hh : ∀ j, 0 ≤ h j) (hs : 0 < ∑ j, h j) :
    let s := ∑ j, h j
    let w := 2 * ∑ j, h j * (n j : ℝ)
    let a := (JointMoments.barnesG (s+1))^2 / JointMoments.barnesG (2*s+1) * (2 : ℝ)^(-w)
    let ν := (Proposal.pointLaw s hs.le).toMeasure
    (∀ N, Integrable (fun U => ∏ j, |iteratedDeriv (n j) (Proposal.z U) 0|^(2*h j))
      (JointMoments.unitaryHaar N)) ∧
    Integrable (fun C => ∏ j, |Proposal.Y (n j) C|^(2*h j)) ν ∧
    Tendsto (fun N : ℕ => Proposal.haarZMoment N n h / (N : ℝ)^(s^2+w)) atTop
      (𝓝 (a * ∫ C, ∏ j, |Proposal.Y (n j) C|^(2*h j) ∂ν)) := by
  intro s w a ν
  obtain ⟨hi, hl⟩ := huaPickrell_real_normalizedDerivative_mixed_limit n h hh hs
  refine ⟨fun N => ?_, ?_, ?_⟩
  · cases N with
    | zero => exact (integrable_haar_derivative_products_zero n h).1
    | succ N => exact (haar_real_mixed_derivative_moment (Nat.succ_pos N) n h hh hs).1
  · simpa only [proposal_Y_eq_configurationNewton] using hi
  · have ht := tendsto_normalized_haar_real_mixed_derivative_moment n h hh hs _ hl
    change Tendsto (fun N : ℕ => Proposal.haarZMoment N n h / (N : ℝ)^(s^2+w)) atTop
      (𝓝 ((2 : ℝ)^(-w) * JointMoments.barnesConstant s *
        ∫ C, ∏ j, |newtonY (configurationQ C) (n j)|^(2*h j) ∂ν)) at ht
    have he : (2 : ℝ)^(-w) * JointMoments.barnesConstant s = a := mul_comm _ _
    rw [he] at ht
    simpa only [proposal_Y_eq_configurationNewton] using ht


private def twistFromElementary (N n D : ℕ) (hn : n ≤ D) (v : Fin (D+1) → ℝ) : ℂ :=
  ∑ j ∈ range (n+1), (-Complex.I)^j * (n.choose j : ℂ) *
    (xiFromElementary N (n-j) D ((Nat.sub_le n j).trans hn) v : ℂ)

private theorem twistFromElementary_row {N : ℕ} (hN : 0 < N)
    (n D : ℕ) (hn : n ≤ D) (x : Fin N → ℝ) :
    twistFromElementary N n D hn (fun l => rowElementary x l.val) =
      twistedCharacteristicXi N n x / (N : ℂ)^n := by
  rw [twistedCharacteristicXi_div_eq_sum_normalized_real hN, twistFromElementary]
  simp_rw [xiFromElementary_row]

private theorem measurable_twistFromElementary (N n D : ℕ) (hn : n ≤ D) :
    Measurable (twistFromElementary N n D hn) := by
  unfold twistFromElementary
  apply Finset.measurable_fun_sum
  intro j _
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    (measurable_xiFromElementary N (n-j) D ((Nat.sub_le n j).trans hn)))

private def twistFromY (n D : ℕ) (hn : n ≤ D) (v : Fin (D+1) → ℝ) : ℂ :=
  ∑ j ∈ range (n+1), (-Complex.I)^j * (n.choose j : ℂ) *
    (v ⟨n-j, Nat.lt_succ_of_le ((Nat.sub_le n j).trans hn)⟩ : ℂ)

private theorem measurable_twistFromY (n D : ℕ) (hn : n ≤ D) :
    Measurable (twistFromY n D hn) := by
  unfold twistFromY
  apply Finset.measurable_fun_sum
  intro j _
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _))

theorem huaPickrell_complex_normalizedDerivative_mixed_limit {k : ℕ} (n : Fin k → ℕ)
    (h : Fin k → ℝ) (hh : ∀ j, 0 ≤ h j) (hs : 0 < ∑ j, h j) :
    let s := ∑ j, h j
    let hp : -(1/2 : ℝ) < s := by linarith
    let ν := (JointMoments.huaPickrellConfiguration s hp).toMeasure
    Integrable (fun C => ∏ j, ‖Proposal.twistedY (n j) C‖^(2*h j)) ν ∧
    Tendsto (fun N : ℕ => ∫ x, ∏ j,
      (‖twistedCharacteristicXi N (n j) x‖ / (N : ℝ)^(n j))^(2*h j)
      ∂generalizedCauchyEigenvalueMeasure s N (by linarith)) atTop
      (𝓝 (∫ C, ∏ j, ‖Proposal.twistedY (n j) C‖^(2*h j) ∂ν)) := by
  intro s hp ν
  have hs' : 0 < s := hs
  have hk : 0 < k := by
    by_contra! hz
    have hk : k = 0 := by omega
    subst k
    simp at hs
  let p := max 1 (2*s)
  have h1 : 1 ≤ p := le_max_left _ _
  have hps : p < 2*s+1 := max_lt (by linarith) (by linarith)
  let μ := (huaPickrellMatrixLaw s hp).toMeasure
  let : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (huaPickrellMatrixLaw s hp).toMeasure)
  have hc (d : ℕ) := huaPickrellMatrixLaw_coefficient_convergence s p hp h1 hps d
  have hcae : ∀ᵐ H ∂μ, ∀ d, Tendsto (fun N => coefficient N d H) atTop
      (𝓝 (coefficientLimit μ d H)) := ae_all_iff.mpr (fun d => (hc d).1)
  have hlp (j : Fin k) := tendstoLp_normalizedTwistedXiOfMatrix h1 (n j) (fun d => (hc d).2)
  have hae (j : Fin k) := hcae.mono (fun H hH => tendsto_normalizedTwistedXiOfMatrix H (n j) hH)
  have hR : (∑ j, 2*h j) ≤ p := by rw [← mul_sum]; exact le_max_right _ _
  obtain ⟨_, hInt, hLim⟩ := tendsto_integral_mixedNormProduct hk (fun j => 2*h j)
    (fun j => mul_nonneg (by norm_num) (hh j)) h1 hR _ _ hlp hae
  let D := univ.sup n
  have hn (j : Fin k) : n j ≤ D := Finset.le_sup (mem_univ j)
  let T (v : Fin (D+1) → ℝ) := ∏ j, ‖twistFromY (n j) D (hn j) v‖^(2*h j)
  have hT : Measurable T := by
    unfold T
    apply Finset.measurable_fun_prod
    intro j _
    exact (measurable_twistFromY (n j) D (hn j)).norm.pow_const (2*h j)
  obtain ⟨hi, he⟩ := configurationNewton_transport s hs' D T hT
  have hTMat (H : InfiniteHermitian) :
      T (fun j => (j.val.factorial : ℝ) * coefficientLimit μ j.val H) =
        ∏ j, ‖∑ l ∈ range (n j+1), (-Complex.I)^l * ((n j).choose l : ℂ) *
          ((n j-l).factorial * coefficientLimit μ (n j-l) H : ℂ)‖^(2*h j) := by
    simp only [T, twistFromY, Complex.ofReal_mul, Complex.ofReal_natCast]
  refine ⟨hi.mpr ?_, ?_⟩
  · change Integrable (fun H => T (fun j => (j.val.factorial : ℝ) * coefficientLimit μ j.val H)) μ
    simp_rw [hTMat]
    exact hInt
  change (∫ C, ∏ j, ‖Proposal.twistedY (n j) C‖^(2*h j) ∂ν) =
    (∫ H, T (fun j => (j.val.factorial : ℝ) * coefficientLimit μ j.val H) ∂μ) at he
  rw [he]
  simp_rw [hTMat]
  apply hLim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  let F (v : Fin (D+1) → ℝ) := ∏ j, ‖twistFromElementary N (n j) D (hn j) v‖^(2*h j)
  have hF : Measurable F := by
    unfold F
    apply Finset.measurable_fun_prod
    intro j _
    exact (measurable_twistFromElementary N (n j) D (hn j)).norm.pow_const (2*h j)
  have hEV (x : Fin N → ℝ) :
      F (fun l => rowElementary x l.val) =
        ∏ j, (‖twistedCharacteristicXi N (n j) x‖ / (N : ℝ)^(n j))^(2*h j) := by
    unfold F
    simp_rw [twistFromElementary_row hN, norm_div, norm_pow, Complex.norm_natCast]
  have hMV (H : InfiniteHermitian) :
      F (fun l => elementaryOfCorner N l.val H) =
        ∏ j, ‖normalizedTwistedXiOfMatrix N (n j) H‖^(2*h j) := by
    unfold F
    simp_rw [elementaryOfCorner_eq_rowElementary_spectrum, twistFromElementary_row hN,
      normalizedTwistedXiOfMatrix_eq_cornerSpectrum hN]
  have heN := integral_elementaryOfCorner_finVector_labeled s hp N D F hF
  rw [huaPickrellLabeledLaw_eq_generalizedCauchyEigenvalueMeasure s hp hN] at heN
  simp_rw [hEV, hMV] at heN
  exact heN

theorem theorem1_4 : Proposal.Theorem1_4 := by
  intro k n h _ hh hs s w a ν
  obtain ⟨hrFin, hrInt, hrLim⟩ := theorem1_4_real n h hh hs
  obtain ⟨hcInt, hcLim⟩ := huaPickrell_complex_normalizedDerivative_mixed_limit n h hh hs
  refine ⟨hrFin, fun N => ?_, hrInt, hcInt, hrLim, ?_⟩
  · cases N with
    | zero => exact (integrable_haar_derivative_products_zero n h).2
    | succ N => exact (haar_complex_mixed_derivative_moment (Nat.succ_pos N) n h hh hs).1
  · have ht := tendsto_normalized_haar_complex_mixed_derivative_moment n h hh hs _ hcLim
    change Tendsto (fun N : ℕ => Proposal.haarVMoment N n h / (N : ℝ)^(s^2+w)) atTop
      (𝓝 ((2 : ℝ)^(-w) * JointMoments.barnesConstant s *
        ∫ C, ∏ j, ‖Proposal.twistedY (n j) C‖^(2*h j) ∂ν)) at ht
    have he : (2 : ℝ)^(-w) * JointMoments.barnesConstant s = a := mul_comm _ _
    rw [he] at ht
    exact ht

end

end ExchangeableArrays
