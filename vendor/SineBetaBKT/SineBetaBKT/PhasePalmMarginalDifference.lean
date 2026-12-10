module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! The integrable expected difference of two phase primitives can be
transferred through equality of their marginals. The two primitives need
not be integrable separately. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace SineBetaBKT.PhasePalmCount

private def clip (b x : ℝ) : ℝ := max (-b) (min x b)

private theorem lipschitz_clip (b : ℝ) : LipschitzWith 1 (clip b) :=
  (LipschitzWith.id.min_const b).const_max (-b)

private theorem norm_clip_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : ‖clip b x‖ ≤ b := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

private theorem norm_clip_sub_le (b x y : ℝ) : ‖clip b x-clip b y‖ ≤ ‖x-y‖ := by
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using (lipschitz_clip b).dist_le_mul x y

private theorem clip_diff_eq {b x y : ℝ} (hb : 0 ≤ b) (hxy : x ≤ y) :
    clip b y-clip b x = max (min y b-max x (-b)) 0 := by
  unfold clip
  by_cases hx₀ : x ≤ -b
  · rw [max_eq_right hx₀, max_eq_left ((min_le_left x b).trans hx₀)]
    by_cases hy : -b ≤ min y b
    · rw [max_eq_right hy, max_eq_left (sub_nonneg.mpr hy)]
    · rw [max_eq_left (not_le.mp hy).le, sub_self, max_eq_right (sub_nonpos.mpr (not_le.mp hy).le)]
  · have hx₀' : -b ≤ x := (not_le.mp hx₀).le
    have hmin₀ : -b ≤ min x b := le_min hx₀' (by linarith)
    have hmin₁ : -b ≤ min y b := hmin₀.trans (min_le_min_right b hxy)
    rw [max_eq_right hmin₁, max_eq_right hmin₀, max_eq_left hx₀']
    by_cases hx₁ : x ≤ b
    · rw [min_eq_left hx₁, max_eq_left (sub_nonneg.mpr (le_min hxy hx₁))]
    · have hx₁' : b ≤ x := (not_le.mp hx₁).le
      rw [min_eq_right hx₁', min_eq_right (hx₁'.trans hxy), sub_self, max_eq_right (sub_nonpos.mpr hx₁')]

private theorem eventually_clip_eq (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, clip (n:ℝ) x = x := by
  filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
  have hn' : |x| ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  obtain ⟨hl,hr⟩ := abs_le.mp hn'
  simp only [clip, min_eq_left hr, max_eq_right hl]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem integral_clip_eq {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hLaw : μ.map X = μ.map Y) (b : ℝ) :
    (∫ w, clip b (X w) ∂μ) = ∫ w, clip b (Y w) ∂μ := by
  rw [← integral_map hX.aemeasurable (lipschitz_clip b).continuous.aestronglyMeasurable,
    hLaw, integral_map hY.aemeasurable (lipschitz_clip b).continuous.aestronglyMeasurable]

private theorem integrable_clip {X : Ω → ℝ} (hX : Measurable X) (n : ℕ) :
    Integrable (fun w => clip (n:ℝ) (X w)) μ :=
  (integrable_const (n:ℝ)).mono' ((lipschitz_clip _).continuous.measurable.comp hX).aestronglyMeasurable
    (ae_of_all _ fun _ => norm_clip_le (Nat.cast_nonneg _) _)

private theorem tendsto_integral_clip_sub {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hI : Integrable (fun w => X w-Y w) μ) :
    Tendsto (fun n : ℕ => ∫ w, clip (n:ℝ) (X w)-clip (n:ℝ) (Y w) ∂μ) atTop
      (𝓝 (∫ w, X w-Y w ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖X w-Y w‖)
  · exact Eventually.of_forall fun n => ((integrable_clip hX n).sub
      (integrable_clip hY n)).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun w => norm_clip_sub_le _ _ _
  · exact hI.norm
  · apply ae_of_all
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_clip_eq (X w), eventually_clip_eq (Y w)] with n hxn hyn
    rw [hxn,hyn]

/-- If the target difference is nonnegative, an integrable difference of
matching marginals gives its integrability and its exact mean. Clipping
both marginals first avoids any subtraction of infinite expectations. -/
theorem integrable_sub_of_same_marginal_laws
    {X Y U V : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hU : Measurable U) (hV : Measurable V)
    (hXU : μ.map X = μ.map U) (hYV : μ.map Y = μ.map V)
    (hUV : Integrable (fun w => U w-V w) μ) (hYX : ∀ᵐ w ∂μ, Y w ≤ X w) :
    Integrable (fun w => X w-Y w) μ ∧
      (∫ w, X w-Y w ∂μ) = ∫ w, U w-V w ∂μ := by
  let f (n : ℕ) (w : Ω) := clip (n:ℝ) (X w)-clip (n:ℝ) (Y w)
  let F (n : ℕ) (w : Ω) := ENNReal.ofReal (f n w)
  have hF (n : ℕ) : Measurable (F n) :=
    (((lipschitz_clip _).continuous.measurable.comp hX).sub
      ((lipschitz_clip _).continuous.measurable.comp hY)).ennreal_ofReal
  have hfi (n : ℕ) : Integrable (f n) μ := (integrable_clip hX n).sub (integrable_clip hY n)
  have hfn (n : ℕ) : 0 ≤ᵐ[μ] f n :=
    hYX.mono fun w hw => by
      change 0 ≤ clip (n:ℝ) (X w)-clip (n:ℝ) (Y w)
      rw [clip_diff_eq (Nat.cast_nonneg _) hw]
      exact le_max_right _ _
  have hEq (n : ℕ) : (∫ w, f n w ∂μ) = ∫ w, clip (n:ℝ) (U w)-clip (n:ℝ) (V w) ∂μ := by
    unfold f
    rw [integral_sub (integrable_clip hX n) (integrable_clip hY n),
      integral_sub (integrable_clip hU n) (integrable_clip hV n),
      integral_clip_eq hX hU hXU, integral_clip_eq hY hV hYV]
  have hB (n : ℕ) : (∫⁻ w, F n w ∂μ) ≤ ENNReal.ofReal (∫ w, ‖U w-V w‖ ∂μ) := by
    change (∫⁻ w, ENNReal.ofReal (f n w) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (hfn n), hEq n]
    apply ENNReal.ofReal_le_ofReal
    refine integral_mono_ae ((integrable_clip hU n).sub (integrable_clip hV n)) hUV.norm
      (ae_of_all _ fun w => ?_)
    exact (le_abs_self _).trans (norm_clip_sub_le _ _ _)
  have hMono (n : ℕ) : F n ≤ᵐ[μ] F (n+1) := by
    filter_upwards [hYX] with w hw
    apply ENNReal.ofReal_le_ofReal
    dsimp only [f,F]
    rw [clip_diff_eq (Nat.cast_nonneg _) hw, clip_diff_eq (Nat.cast_nonneg _) hw]
    gcongr <;> exact_mod_cast Nat.le_succ n
  have hSup : (fun w => ⨆ n, F n w) =ᵐ[μ] (fun w => ENNReal.ofReal ‖X w-Y w‖) := by
    filter_upwards [hYX] with w hw
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hw)]
    apply le_antisymm
    · apply iSup_le
      intro n
      apply ENNReal.ofReal_le_ofReal
      change clip (n:ℝ) (X w)-clip (n:ℝ) (Y w) ≤ X w-Y w
      rw [← Real.norm_of_nonneg (sub_nonneg.mpr hw)]
      exact (le_abs_self _).trans (norm_clip_sub_le _ _ _)
    · obtain ⟨n,hn⟩ := eventually_atTop.mp ((eventually_clip_eq (X w)).and (eventually_clip_eq (Y w)))
      obtain ⟨hxn,hyn⟩ := hn n le_rfl
      exact le_iSup_of_le n (by simp only [F,f,hxn,hyn]; exact le_rfl)
  have hI : Integrable (fun w => X w-Y w) μ := by
    refine ⟨(hX.sub hY).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, ← lintegral_congr_ae hSup, lintegral_iSup_ae hF hMono]
    exact (iSup_le hB).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI, tendsto_nhds_unique (tendsto_integral_clip_sub hX hY hI) ?_⟩
  exact (tendsto_integral_clip_sub hU hV hUV).congr
    (fun n => (hEq n).symm)

end SineBetaBKT.PhasePalmCount
