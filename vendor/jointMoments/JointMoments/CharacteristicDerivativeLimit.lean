import JointMoments.CharacteristicLimitRegularity
import JointMoments.PaperTheorem1_2
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Derivative convergence in the proof of Proposition 1.6,
arXiv:2005.13961v2, pp. 26–27. Bounded continuous cutoffs and the uniform
fourth moment control the weighted exponential tests through order three. -/

open MeasureTheory Filter
open scoped Topology NNReal

namespace JointMoments
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private def clipReal (R x : ℝ) : ℝ := max (-R) (min x R)

private theorem continuous_clipReal (R : ℝ) : Continuous (clipReal R) :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem abs_clipReal_le (R : ℝ) (hR : 0 ≤ R) (x : ℝ) : |clipReal R x| ≤ R := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem clipReal_eq (R x : ℝ) (hx : |x| ≤ R) : clipReal R x = x := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  simp only [clipReal, min_eq_left hu, max_eq_right hl]

private theorem pow_le_one_add_fourth (k : ℕ) (hk : k ≤ 3) (x : ℝ) :
    |x| ^ k ≤ 1 + |x| ^ 4 := by
  by_cases hx : |x| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ (le_of_not_ge hx) (show k ≤ 4 by omega)).trans
      (le_add_of_nonneg_left (by norm_num))

private def clippedTest (f : ℝ → ℂ) (hf : Continuous f) (k : ℕ)
    (hbound : ∀ x, ‖f x‖ ≤ |x| ^ k) (R : ℝ) (hR : 0 ≤ R) :
    BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨f ∘ clipReal R, hf.comp (continuous_clipReal R)⟩
    (2 * R ^ k) (fun x y => by
      change dist (f (clipReal R x)) (f (clipReal R y)) ≤ 2 * R ^ k
      calc
        _ ≤ ‖f (clipReal R x)‖ + ‖f (clipReal R y)‖ := dist_le_norm_add_norm _ _
        _ ≤ R ^ k + R ^ k := add_le_add
          ((hbound _).trans (pow_le_pow_left₀ (abs_nonneg _) (abs_clipReal_le R hR x) _))
          ((hbound _).trans (pow_le_pow_left₀ (abs_nonneg _) (abs_clipReal_le R hR y) _))
        _ = _ := by ring)

private theorem clippedTest_error (f : ℝ → ℂ) (hf : Continuous f) (k : ℕ) (hk : k ≤ 3)
    (hb : ∀ x, ‖f x‖ ≤ |x| ^ k) (R : ℝ) (hR : 1 ≤ R) (x : ℝ) :
    ‖f x - clippedTest f hf k hb R (by linarith) x‖ ≤ (2 / R) * |x| ^ 4 := by
  have hRp : 0 < R := by linarith
  by_cases hx : |x| ≤ R
  · change ‖f x - f (clipReal R x)‖ ≤ _
    rw [clipReal_eq R x hx, sub_self, norm_zero]
    positivity
  · have hRx : R ≤ |x| := (lt_of_not_ge hx).le
    have hx1 : 1 ≤ |x| := hR.trans hRx
    have hp : R * |x| ^ k ≤ |x| ^ 4 := calc
      _ ≤ |x| * |x| ^ k := mul_le_mul_of_nonneg_right hRx (by positivity)
      _ = |x| ^ (k + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hx1 (by omega)
    change ‖f x - f (clipReal R x)‖ ≤ _
    calc
      _ ≤ ‖f x‖ + ‖f (clipReal R x)‖ := norm_sub_le _ _
      _ ≤ |x| ^ k + |x| ^ k := add_le_add (hb x)
        ((hb _).trans (pow_le_pow_left₀ (abs_nonneg _) ((abs_clipReal_le R hRp.le x).trans hRx) _))
      _ = 2 * |x| ^ k := by ring
      _ ≤ 2 * (|x| ^ 4 / R) := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hRp).mpr (by nlinarith [hp])) (by norm_num)
      _ = _ := by ring

private theorem integrable_of_fourth_bound (ρ : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ => |x| ^ 4) ρ.toMeasure)
    (f : ℝ → ℂ) (hf : Continuous f) (k : ℕ) (hk : k ≤ 3)
    (hb : ∀ x, ‖f x‖ ≤ |x| ^ k) : Integrable f ρ.toMeasure := by
  exact ((integrable_const (1 : ℝ)).add hi).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (hb x).trans (pow_le_one_add_fourth k hk x))

/-- Generic cutoff lemma for the polynomially weighted tests in the source proof.
The hypotheses state weak convergence and a common fourth-moment bound. -/
theorem tendsto_integral_continuous_of_fourth_bound
    (ρ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hweak : Tendsto ρ atTop (𝓝 ν))
    (hi : ∀ n, Integrable (fun x : ℝ => |x| ^ 4) (ρ n).toMeasure)
    (hiν : Integrable (fun x : ℝ => |x| ^ 4) ν.toMeasure)
    (K : ℝ) (_hK : 0 ≤ K)
    (hb : ∀ n, (∫ x, |x| ^ 4 ∂(ρ n).toMeasure) ≤ K)
    (hbν : (∫ x, |x| ^ 4 ∂ν.toMeasure) ≤ K)
    (f : ℝ → ℂ) (hf : Continuous f) (k : ℕ) (hk : k ≤ 3)
    (hbound : ∀ x, ‖f x‖ ≤ |x| ^ k) :
    Tendsto (fun n => ∫ x, f x ∂(ρ n).toMeasure) atTop (𝓝 (∫ x, f x ∂ν.toMeasure)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := max 1 (6 * K / ε + 1)
  have hR : 1 ≤ R := le_max_left _ _
  have hRp : 0 < R := by linarith
  have hSmall : (2 / R) * K < ε / 3 := by
    have hl : 6 * K / ε + 1 ≤ R := le_max_right _ _
    have hc : 6 * K < ε * R := by
      have hmul := (div_le_iff₀ hε).mp (show 6 * K / ε ≤ R - 1 by linarith)
      nlinarith
    apply (mul_lt_mul_iff_left₀ (show 0 < 3 * R by positivity)).mp
    field_simp
    nlinarith
  let F := clippedTest f hf k hbound R hRp.le
  have hnear (m : ProbabilityMeasure ℝ)
      (him : Integrable (fun x : ℝ => |x| ^ 4) m.toMeasure)
      (hbm : (∫ x, |x| ^ 4 ∂m.toMeasure) ≤ K) :
      dist (∫ x, f x ∂m.toMeasure) (∫ x, F x ∂m.toMeasure) < ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (integrable_of_fourth_bound m him f hf k hk hbound)
      (F.integrable m.toMeasure)]
    calc
      _ ≤ ∫ x, (2 / R) * |x| ^ 4 ∂m.toMeasure :=
        norm_integral_le_of_norm_le (him.const_mul _) (Filter.Eventually.of_forall
          (clippedTest_error f hf k hk hbound R hR))
      _ ≤ (2 / R) * K := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hbm (by positivity)
      _ < ε / 3 := hSmall
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hweak F
  filter_upwards [Metric.tendsto_nhds.mp ht (ε / 3) (by positivity)] with n hn
  have htri := dist_triangle4 (∫ x, f x ∂(ρ n).toMeasure) (∫ x, F x ∂(ρ n).toMeasure)
    (∫ x, F x ∂ν.toMeasure) (∫ x, f x ∂ν.toMeasure)
  rw [dist_comm (∫ x, F x ∂ν.toMeasure)] at htri
  linarith [hnear (ρ n) (hi n) (hb n), hnear ν hiν hbν]

private theorem memLp_id_of_fourth (ρ : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ => |x| ^ 4) ρ.toMeasure) (k : ℕ) (hk : k ≤ 4) :
    MemLp id k ρ.toMeasure := by
  have hm : MemLp id 4 ρ.toMeasure := by
    apply (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable
      (by norm_num) (by norm_num)).mp
    simpa [Real.norm_eq_abs] using hi
  exact hm.mono_exponent (by exact_mod_cast hk)

/-- Generic derivative convergence for scalar laws under a fourth-moment bound. -/
theorem tendsto_iteratedDeriv_charFun_of_fourth_bound
    (ρ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hweak : Tendsto ρ atTop (𝓝 ν))
    (hi : ∀ n, Integrable (fun x : ℝ => |x| ^ 4) (ρ n).toMeasure)
    (hiν : Integrable (fun x : ℝ => |x| ^ 4) ν.toMeasure)
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ n, (∫ x, |x| ^ 4 ∂(ρ n).toMeasure) ≤ K)
    (hbν : (∫ x, |x| ^ 4 ∂ν.toMeasure) ≤ K)
    (k : ℕ) (hk : k ≤ 3) (t : ℝ) :
    Tendsto (fun n => iteratedDeriv k (charFun (ρ n).toMeasure) t) atTop
      (𝓝 (iteratedDeriv k (charFun ν.toMeasure) t)) := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ k * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have hbF (x : ℝ) : ‖f x‖ ≤ |x| ^ k := by
    simp only [f, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have ht := (tendsto_integral_continuous_of_fourth_bound ρ ν hweak hi hiν K hK hb hbν
    f hf k hk hbF).const_mul (Complex.I ^ k)
  convert ht using 1
  · funext n
    rw [iteratedDeriv_charFun (memLp_id_of_fourth (ρ n) (hi n) k (by omega))]
    simp only [f, Complex.ofReal_mul]
  · rw [iteratedDeriv_charFun (memLp_id_of_fourth ν hiν k (by omega))]
    simp only [f, Complex.ofReal_mul]

private theorem iteratedDeriv_charFun_lipschitz (ρ : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ => |x| ^ 4) ρ.toMeasure)
    (K : ℝ) (hK : 0 ≤ K) (hb : (∫ x, |x| ^ 4 ∂ρ.toMeasure) ≤ K)
    (k : ℕ) (hk : k ≤ 3) :
    LipschitzWith ⟨1 + K, by positivity⟩ (iteratedDeriv k (charFun ρ.toMeasure)) := by
  have hc : ContDiff ℝ 4 (charFun ρ.toMeasure) :=
    contDiff_charFun (memLp_id_of_fourth ρ hi 4 le_rfl)
  apply lipschitzWith_of_nnnorm_deriv_le (hc.differentiable_iteratedDeriv k (by exact_mod_cast (show k < 4 by omega)))
  intro t
  change ‖deriv (iteratedDeriv k (charFun ρ.toMeasure)) t‖ ≤ 1 + K
  rw [← iteratedDeriv_succ, iteratedDeriv_charFun (memLp_id_of_fourth ρ hi (k + 1) (by omega)),
    norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  have hd (x : ℝ) : |x| ^ (k + 1) ≤ 1 + |x| ^ 4 := by
    by_cases hx : |x| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ (le_of_not_ge hx) (show k + 1 ≤ 4 by omega)).trans
        (le_add_of_nonneg_left (by norm_num))
  calc
    _ ≤ ∫ x : ℝ, 1 + |x| ^ (4 : ℕ) ∂ρ.toMeasure :=
      norm_integral_le_of_norm_le ((integrable_const (1 : ℝ)).add hi)
        (Filter.Eventually.of_forall fun x => by
          rw [← Complex.ofReal_mul]
          simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_exp_ofReal_mul_I, mul_one] using hd x)
    _ ≤ 1 + K := by
      rw [integral_add (integrable_const (1 : ℝ)) hi]
      simpa using add_le_add_left hb 1

/-- A common fourth moment upgrades the pointwise source cutoff argument
to uniform convergence on each compact interval (indeed each compact set). -/
theorem tendstoUniformlyOn_iteratedDeriv_charFun_of_fourth_bound
    (ρ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hweak : Tendsto ρ atTop (𝓝 ν))
    (hi : ∀ n, Integrable (fun x : ℝ => |x| ^ 4) (ρ n).toMeasure)
    (hiν : Integrable (fun x : ℝ => |x| ^ 4) ν.toMeasure)
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ n, (∫ x, |x| ^ 4 ∂(ρ n).toMeasure) ≤ K)
    (hbν : (∫ x, |x| ^ 4 ∂ν.toMeasure) ≤ K)
    (k : ℕ) (hk : k ≤ 3) (S : Set ℝ) (hS : IsCompact S) :
    TendstoUniformlyOn (fun n => iteratedDeriv k (charFun (ρ n).toMeasure))
      (iteratedDeriv k (charFun ν.toMeasure)) atTop S := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let F := fun n (x : S) => iteratedDeriv k (charFun (ρ n).toMeasure) x.val
  let f := fun x : S => iteratedDeriv k (charFun ν.toMeasure) x.val
  let C : ℝ≥0 := ⟨1 + K, by positivity⟩
  have hLip (n : ℕ) : LipschitzWith C (F n) := by
    simpa only [C, F, Function.comp_def, mul_one] using
      (iteratedDeriv_charFun_lipschitz (ρ n) (hi n) K hK (hb n) k hk).comp
        isometry_subtype_coe.lipschitzWith
  have hEq : Equicontinuous F := (LipschitzWith.uniformEquicontinuous F C hLip).equicontinuous
  have hPoint : Tendsto F atTop (𝓝 f) := tendsto_pi_nhds.mpr fun x =>
    tendsto_iteratedDeriv_charFun_of_fourth_bound ρ ν hweak hi hiν K hK hb hbν k hk x.val
  have hUnif := (hEq.tendsto_uniformFun_iff_pi atTop f).mpr hPoint
  rw [UniformFun.tendsto_iff_tendstoUniformly] at hUnif
  exact (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe).mpr hUnif

private theorem measurable_normalizedTraceHalf (N : ℕ) :
    Measurable (fun x : Row N => (1 / 2 : ℝ) * normalizedTrace x) := by
  unfold normalizedTrace traceSum
  fun_prop

/-- The scalar probability law at the source characteristic-function scaling. -/
def normalizedTraceHalfLaw (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨huaPickrell (n + 1) s, huaPickrellFiniteLaw _ s (Nat.succ_pos n) hs⟩ :
    ProbabilityMeasure (Row (n + 1))) (fun x => (1 / 2 : ℝ) * normalizedTrace x)

private theorem normalizedTraceCharacteristic_eq_halfLaw (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (n : ℕ) : normalizedTraceCharacteristic (n + 1) s = charFun (normalizedTraceHalfLaw s hs n).toMeasure := by
  funext t
  rw [normalizedTraceCharacteristic, charFun_apply_real]
  change (∫ x : Row (n + 1), Complex.exp (Complex.I * ((t * normalizedTrace x / 2 : ℝ) : ℂ))
      ∂huaPickrell (n + 1) s) =
    ∫ x, Complex.exp ((t : ℂ) * x * Complex.I)
      ∂(huaPickrell (n + 1) s).map (fun x => (1 / 2 : ℝ) * normalizedTrace x)
  rw [integral_map (measurable_normalizedTraceHalf _).aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with x
  congr 1
  push_cast
  ring

private theorem weak_normalizedTraceHalfLaw (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) :
    Tendsto (normalizedTraceHalfLaw s hs) atTop (𝓝 (μ.map principalValueHalf)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : BoundedContinuousFunction ℝ ℝ := f.compContinuous ⟨fun x => (1 / 2 : ℝ) * x, by fun_prop⟩
  have ht := theorem2_2.2 s μ hs hμ g
  convert ht using 1
  · funext n
    exact integral_map (measurable_normalizedTraceHalf _).aemeasurable f.continuous.measurable.aestronglyMeasurable
  · exact congrArg (fun a => 𝓝 a) (integral_map
      (Configuration.measurable_principalValue.const_mul (1 / 2 : ℝ)).aemeasurable
      f.continuous.measurable.aestronglyMeasurable)

private theorem halfLaw_fourth_integrable_and_convergent (s : ℕ) (hs : 2 ≤ s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw (s : ℝ) μ) :
    let hsreal : -(1 / 2 : ℝ) < (s : ℝ) := by
      have : (2 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    (∀ n, Integrable (fun x : ℝ => |x| ^ 4) (normalizedTraceHalfLaw s hsreal n).toMeasure) ∧
      Integrable (fun x : ℝ => |x| ^ 4) (μ.map principalValueHalf).toMeasure ∧
      Tendsto (fun n => ∫ x, |x| ^ 4 ∂(normalizedTraceHalfLaw s hsreal n).toMeasure) atTop
        (𝓝 (∫ x, |x| ^ 4 ∂(μ.map principalValueHalf).toMeasure)) := by
  dsimp only
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsreal : -(1 / 2 : ℝ) < (s : ℝ) := by linarith
  have hhi := normalizedTrace_moment_limit (s : ℝ) 2 μ hsreal (by norm_num) (by linarith) hμ
  have hPV : Integrable (fun C : Configuration => |C.principalValue| ^ (4 : ℕ)) μ.toMeasure := by
    simpa only [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast] using hhi.1
  have hFin (n : ℕ) : Integrable (fun x : Row (n + 1) => |normalizedTrace x| ^ (4 : ℕ))
      (huaPickrell (n + 1) s) := by
    have hi := (normalizedTrace_rpow_le_pearsonIV (s : ℝ) 4 hsreal (by norm_num) (by linarith) n).1
    simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using hi
  have hIntFin (n : ℕ) : Integrable (fun x : ℝ => |x| ^ (4 : ℕ))
      (normalizedTraceHalfLaw s hsreal n).toMeasure := by
    change Integrable (fun x : ℝ => |x| ^ (4 : ℕ))
      ((huaPickrell (n + 1) s).map (fun x => (1 / 2 : ℝ) * normalizedTrace x))
    rw [integrable_map_measure (by fun_prop) (measurable_normalizedTraceHalf _).aemeasurable]
    simpa only [Function.comp_def, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow] using
      (hFin n).const_mul ((1 / 2 : ℝ) ^ 4)
  have hIntPV : Integrable (fun x : ℝ => |x| ^ (4 : ℕ)) (μ.map principalValueHalf).toMeasure := by
    change Integrable (fun x : ℝ => |x| ^ (4 : ℕ)) (μ.toMeasure.map principalValueHalf)
    rw [integrable_map_measure (by fun_prop)
      (Configuration.measurable_principalValue.const_mul (1 / 2 : ℝ)).aemeasurable]
    simpa only [Function.comp_def, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow] using
      hPV.const_mul ((1 / 2 : ℝ) ^ 4)
  refine ⟨hIntFin, hIntPV, ?_⟩
  have ht := hhi.2.const_mul ((1 / 2 : ℝ) ^ 4)
  convert ht using 1
  · funext n
    change (∫ x, |x| ^ (4 : ℕ) ∂(huaPickrell (n + 1) s).map
      (fun x => (1 / 2 : ℝ) * normalizedTrace x)) = _
    rw [integral_map (measurable_normalizedTraceHalf _).aemeasurable (by fun_prop)]
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
      integral_const_mul, show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  · congr 1
    change (∫ x, |x| ^ (4 : ℕ) ∂μ.toMeasure.map principalValueHalf) = _
    rw [integral_map (Configuration.measurable_principalValue.const_mul (1 / 2 : ℝ)).aemeasurable (by fun_prop)]
    simp only [principalRpowMoment, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_pow, integral_const_mul, show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]

/-- Pointwise convergence through order three of the actual characteristic
functions at t/2, as used in Proposition 1.6. -/
theorem tendsto_iteratedDeriv_normalizedTraceCharacteristic
    (s : ℕ) (hs : 2 ≤ s) (μ : ProbabilityMeasure Configuration)
    (hμ : IsHuaPickrellPointLaw (s : ℝ) μ) (k : ℕ) (hk : k ≤ 3) (t : ℝ) :
    Tendsto (fun n => iteratedDeriv k (normalizedTraceCharacteristic (n + 1) s) t) atTop
      (𝓝 (iteratedDeriv k (principalCharacteristic μ) t)) := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsreal : -(1 / 2 : ℝ) < (s : ℝ) := by linarith
  obtain ⟨hi, hiν, ht4⟩ := halfLaw_fourth_integrable_and_convergent s hs μ hμ
  obtain ⟨K, hK⟩ := ht4.bddAbove_range
  have hb (n : ℕ) : (∫ x, |x| ^ (4 : ℕ) ∂(normalizedTraceHalfLaw s hsreal n).toMeasure) ≤ K :=
    hK ⟨n, rfl⟩
  have hbν : (∫ x, |x| ^ (4 : ℕ) ∂(μ.map principalValueHalf).toMeasure) ≤ K :=
    le_of_tendsto ht4 (Filter.Eventually.of_forall hb)
  have hK0 : 0 ≤ K := (integral_nonneg fun x => by positivity).trans (hb 0)
  have ht := tendsto_iteratedDeriv_charFun_of_fourth_bound
    (normalizedTraceHalfLaw s hsreal) (μ.map principalValueHalf)
    (weak_normalizedTraceHalfLaw s hsreal μ hμ) hi hiν K hK0 hb hbν k hk t
  have hLimit : principalCharacteristic μ = charFun (μ.map principalValueHalf).toMeasure :=
    funext (principalCharacteristic_eq_charFun μ Configuration.measurable_principalValue)
  rw [hLimit]
  exact ht.congr fun n => by rw [normalizedTraceCharacteristic_eq_halfLaw s hsreal n]

/-- The compact-uniform derivative convergence through order three in
the proof of Proposition 1.6, for the actual characteristic functions at t/2. -/
theorem tendstoUniformlyOn_iteratedDeriv_normalizedTraceCharacteristic
    (s : ℕ) (hs : 2 ≤ s) (μ : ProbabilityMeasure Configuration)
    (hμ : IsHuaPickrellPointLaw (s : ℝ) μ) (k : ℕ) (hk : k ≤ 3)
    (S : Set ℝ) (hS : IsCompact S) :
    TendstoUniformlyOn (fun n => iteratedDeriv k (normalizedTraceCharacteristic (n + 1) s))
      (iteratedDeriv k (principalCharacteristic μ)) atTop S := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsreal : -(1 / 2 : ℝ) < (s : ℝ) := by linarith
  obtain ⟨hi, hiν, ht4⟩ := halfLaw_fourth_integrable_and_convergent s hs μ hμ
  obtain ⟨K, hK⟩ := ht4.bddAbove_range
  have hb (n : ℕ) : (∫ x, |x| ^ (4 : ℕ) ∂(normalizedTraceHalfLaw s hsreal n).toMeasure) ≤ K :=
    hK ⟨n, rfl⟩
  have hbν : (∫ x, |x| ^ (4 : ℕ) ∂(μ.map principalValueHalf).toMeasure) ≤ K :=
    le_of_tendsto ht4 (Filter.Eventually.of_forall hb)
  have hK0 : 0 ≤ K := (integral_nonneg fun x => by positivity).trans (hb 0)
  have ht := tendstoUniformlyOn_iteratedDeriv_charFun_of_fourth_bound
    (normalizedTraceHalfLaw s hsreal) (μ.map principalValueHalf)
    (weak_normalizedTraceHalfLaw s hsreal μ hμ) hi hiν K hK0 hb hbν k hk S hS
  have hLimit : principalCharacteristic μ = charFun (μ.map principalValueHalf).toMeasure :=
    funext (principalCharacteristic_eq_charFun μ Configuration.measurable_principalValue)
  have hFin : (fun n => iteratedDeriv k (normalizedTraceCharacteristic (n + 1) s)) =
      fun n => iteratedDeriv k (charFun (normalizedTraceHalfLaw s hsreal n).toMeasure) := by
    funext n
    rw [normalizedTraceCharacteristic_eq_halfLaw s hsreal n]
  rw [hLimit, hFin]
  exact ht

end
end JointMoments
