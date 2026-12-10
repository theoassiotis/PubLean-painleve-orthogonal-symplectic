import ExchangeableArrays.CharacteristicLpLimits
import ExchangeableArrays.HuaPickrellCorners
import ExchangeableArrays.HuaPickrellSpectralLimits
import ExchangeableArrays.JointLawLimits
import ExchangeableArrays.MatrixLimits

/-! Section 3.2 identifies the common law of the exchangeable coefficient
limits with the polynomials in the configuration power sums. -/

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace ExchangeableArrays

noncomputable section

private theorem coefficient_zero (N : ℕ) (H : InfiniteHermitian) :
    coefficient N 0 H = 1 := by
  rw [coefficient_eq_elementaryOfCorner]
  simp [elementaryOfCorner]

private theorem coefficientLimit_zero (μ : Measure InfiniteHermitian) (H : InfiniteHermitian) :
    coefficientLimit μ 0 H = 1 := by
  simp [coefficientLimit, symmetricLimit]

/-- Every matrix coefficient has the paper's almost-sure and common
(L^p) limit throughout the strict determinant-integrability range. -/
theorem huaPickrellMatrixLaw_coefficient_convergence
    (s p : ℝ) (hs : -(1/2 : ℝ) < s) (hp : 1 ≤ p) (hps : p < 2*s+1) (d : ℕ) :
    let μ := (huaPickrellMatrixLaw s hs).toMeasure
    (∀ᵐ H ∂μ, Tendsto (fun N => coefficient N d H) atTop (𝓝 (coefficientLimit μ d H))) ∧
      TendstoLp μ p (fun N => coefficient N d) (coefficientLimit μ d) := by
  intro μ
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (huaPickrellMatrixLaw s hs).toMeasure)
  cases d with
  | zero =>
    have ef (N : ℕ) : coefficient N 0 = fun _ => 1 := funext (coefficient_zero N)
    have eg : coefficientLimit μ 0 = fun _ => 1 := funext (coefficientLimit_zero μ)
    simp only [ef, eg]
    refine ⟨ae_of_all _ (fun _ => tendsto_const_nhds), fun _ => memLp_const _, memLp_const _, ?_⟩
    simpa only [sub_self, eLpNorm_zero] using (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => (0 : ENNReal)) atTop (𝓝 0))
  | succ d =>
    exact coefficient_convergence (huaPickrellMatrixLaw_invariant s hs) (d+1)
      (Nat.succ_pos d) p hp
      (memLp_huaPickrellMatrixLaw_corner_det s p hs (by linarith) hps (d+1))

/-- The finite normalized real derivative statistic computed from the corner
spectrum agrees with the matrix coefficient expansion. -/
theorem normalizedXiOfMatrix_eq_cornerSpectrum {N : ℕ} (hN : 0 < N)
    (n : ℕ) (H : InfiniteHermitian) :
    characteristicXi N n (cornerSpectrumRow N H) / (N : ℝ)^n =
      normalizedXiOfMatrix N n H := by
  rw [characteristicXi_div_eq_sum_normalizedRowY hN, normalizedXiOfMatrix]
  apply sum_congr rfl
  intro j _
  rw [← newtonY_normalizedRowPowerSum,
    newtonY_cornerSpectrum_eq_factorial_mul_coefficient]
  ring

theorem normalizedTwistedXiOfMatrix_eq_cornerSpectrum {N : ℕ} (hN : 0 < N)
    (n : ℕ) (H : InfiniteHermitian) :
    twistedCharacteristicXi N n (cornerSpectrumRow N H) / (N : ℂ)^n =
      normalizedTwistedXiOfMatrix N n H := by
  rw [twistedCharacteristicXi_div_eq_sum_normalized_real hN, normalizedTwistedXiOfMatrix]
  simp_rw [normalizedXiOfMatrix_eq_cornerSpectrum hN]

/-- The joint law of (j!c_j), including the constant coordinate (j=0). -/
theorem map_huaPickrell_coefficientLimits_eq_configurationNewton
    (s : ℝ) (hs : 0 < s) (d : ℕ) :
    let hp : -(1/2 : ℝ) < s := by linarith
    let μ := (huaPickrellMatrixLaw s hp).toMeasure
    let ν := (JointMoments.huaPickrellConfiguration s hp).toMeasure
    μ.map (fun H (j : Fin (d + 1)) => (j.val.factorial : ℝ) * coefficientLimit μ j.val H) =
      ν.map (fun C (j : Fin (d + 1)) => newtonY (configurationQ C) j.val) := by
  intro hp μ ν
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (huaPickrellMatrixLaw s hp).toMeasure)
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (JointMoments.huaPickrellConfiguration s hp).toMeasure)
  let f : ℕ → InfiniteHermitian → Fin (d+1) → ℝ := fun n H j =>
    (j.val.factorial : ℝ) * coefficient (n+1) j.val H
  let g : InfiniteHermitian → Fin (d+1) → ℝ := fun H j =>
    (j.val.factorial : ℝ) * coefficientLimit μ j.val H
  let h : JointMoments.Configuration → Fin (d+1) → ℝ := fun C j =>
    newtonY (configurationQ C) j.val
  change μ.map g = ν.map h
  have hc (j : Fin (d+1)) :=
    huaPickrellMatrixLaw_coefficient_convergence s 1 hp le_rfl (by linarith) j.val
  have hf (n : ℕ) : AEMeasurable (f n) μ :=
    AEMeasurable.of_eval (fun j => aemeasurable_const.mul ((hc j).2.1 (n+1)).aemeasurable)
  have hg : AEMeasurable g μ :=
    AEMeasurable.of_eval (fun j => aemeasurable_const.mul (hc j).2.2.1.aemeasurable)
  have hh : Measurable h := by
    apply measurable_pi_iff.mpr
    intro j
    exact (continuous_newtonY j.val).measurable.comp
      (measurable_pi_iff.mpr (fun n => measurable_configurationQ n))
  refine map_eq_of_joint_limits hf hg hh.aemeasurable ?_ ?_
  · have hcoords : ∀ᵐ H ∂μ, ∀ j : Fin (d+1),
        Tendsto (fun n => f n H j) atTop (𝓝 (g H j)) := by
      apply ae_all_iff.mpr
      intro j
      exact (hc j).1.mono (fun H hH =>
        tendsto_const_nhds.mul (hH.comp (tendsto_add_atTop_nat 1)))
    exact hcoords.mono (fun _ hx => tendsto_pi_nhds.mpr hx)
  · intro test
    let t := test.compContinuous ⟨_, continuous_newtonYVector d⟩
    have hlim := tendsto_huaPickrell_powerVector s hp d t
    have eLim : (∫ C, t (fun j : Fin d => configurationQ C (j.val+1)) ∂ν) =
        ∫ C, test (h C) ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ (fun C => congrArg test (funext fun j =>
        newtonYVector_eq_newtonY d (configurationQ C) j))
    rw [eLim] at hlim
    apply hlim.congr
    intro n
    let F : JointMoments.Row (n+1) → ℝ := fun x =>
      t (fun j : Fin d => normalizedRowPowerSum x (j.val+1))
    have hF : Measurable F := by
      unfold F normalizedRowPowerSum rowPowerSum
      exact t.continuous.measurable.comp (measurable_pi_iff.mpr (fun j => by fun_prop))
    change (∫ x, F x ∂JointMoments.huaPickrell (n+1) s) = _
    rw [← integral_huaPickrellMatrixLaw_cornerSpectrumRow s hp n F hF]
    apply integral_congr_ae
    exact ae_of_all _ (fun H => congrArg test (funext fun j =>
      newtonYVector_cornerSpectrum_eq_factorial_mul_coefficient d (n+1) H j))


/-- A measurable function of finitely many Newton coordinates has the same
integral and integrability under both representations of the joint law. -/
theorem configurationNewton_transport (s : ℝ) (hs : 0 < s) (d : ℕ)
    (F : (Fin (d+1) → ℝ) → ℝ) (hF : Measurable F) :
    let hp : -(1/2 : ℝ) < s := by linarith
    let μ := (huaPickrellMatrixLaw s hp).toMeasure
    let ν := (JointMoments.huaPickrellConfiguration s hp).toMeasure
    let g := fun H (j : Fin (d+1)) => (j.val.factorial : ℝ) * coefficientLimit μ j.val H
    let h := fun C (j : Fin (d+1)) => newtonY (configurationQ C) j.val
    (Integrable (F ∘ h) ν ↔ Integrable (F ∘ g) μ) ∧
    (∫ C, F (h C) ∂ν) = ∫ H, F (g H) ∂μ := by
  intro hp μ ν g h
  have hm : μ.map g = ν.map h :=
    map_huaPickrell_coefficientLimits_eq_configurationNewton s hs d
  have hg : AEMeasurable g μ := by
    apply AEMeasurable.of_eval
    intro j
    exact aemeasurable_const.mul ((huaPickrellMatrixLaw_coefficient_convergence s 1 hp
      le_rfl (by linarith) j.val).2.2.1).aemeasurable
  have hh : AEMeasurable h ν := by
    refine (measurable_pi_iff.mpr (fun j => ?_)).aemeasurable
    exact (continuous_newtonY j.val).measurable.comp
      (measurable_pi_iff.mpr (fun n => measurable_configurationQ n))
  constructor
  · rw [← integrable_map_measure hF.aestronglyMeasurable hg,
      ← integrable_map_measure hF.aestronglyMeasurable hh, hm]
  · rw [← integral_map hg hF.aestronglyMeasurable,
      ← integral_map hh hF.aestronglyMeasurable, hm]

end

end ExchangeableArrays
