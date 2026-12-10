module

public import SineBetaBKT.CircularPalmIntervalLimit

/-! Expectations of rational half-open counts suffice for compact
point tests. The argument uses a fixed window and uniform step
approximations within that window. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators CompactlySupported ENNReal Topology
open SineBetaBKT.PhasePalmCount SineBetaBKT.CircularPalm

namespace SineBetaBKT

private theorem exists_rational_step_approx
    (f : ℝ →C_c ℝ) (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℤ, ∃ u v : ℤ → ℚ, ∃ w : ℤ → ℝ,
      (∀ i ∈ s, Ioc ((u i:ℚ):ℝ) ((v i:ℚ):ℝ) ⊆ Ioc (-(R:ℝ)) (R:ℝ)) ∧
      ∀ t ∈ Ioc (-(R:ℝ)) (R:ℝ),
        |f t-∑ i ∈ s, (Ioc ((u i:ℚ):ℝ) ((v i:ℚ):ℝ)).indicator (fun _ => w i) t| ≤ ε := by
  have huc := (isCompact_Icc : IsCompact (Icc (-(R:ℝ)) (R:ℝ))).uniformContinuousOn_of_continuous
    f.continuous.continuousOn
  obtain ⟨δ,hδ,hδf⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (max 1 δ⁻¹)
  have hd0 : 0 < (d:ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hd)
  have hδd : (d:ℝ)⁻¹ < δ := (inv_lt_comm₀ hd0 hδ).mpr ((le_max_right _ _).trans_lt hd)
  let s := Finset.Ioc (-(R:ℤ)*(d:ℤ)) ((R:ℤ)*(d:ℤ))
  let u (i : ℤ) : ℚ := ((i-1:ℤ):ℚ)/(d:ℚ)
  let v (i : ℤ) : ℚ := (i:ℚ)/(d:ℚ)
  let w (i : ℤ) : ℝ := f (v i:ℝ)
  have hu (i : ℤ) : (u i:ℝ) = ((i:ℝ)-1)/(d:ℝ) := by simp [u]
  have hv (i : ℤ) : (v i:ℝ) = (i:ℝ)/(d:ℝ) := by simp [v]
  have hcell (i : ℤ) (hi : i ∈ s) :
      (-(R:ℝ)) ≤ (u i:ℝ) ∧ (v i:ℝ) ≤ (R:ℝ) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.1 hi
    have hlo' : -(R:ℤ)*(d:ℤ) ≤ i-1 := by omega
    have hl : -(R:ℝ)*(d:ℝ) ≤ (i:ℝ)-1 := by exact_mod_cast hlo'
    have hh : (i:ℝ) ≤ (R:ℝ)*(d:ℝ) := by exact_mod_cast hhi
    rw [hu,hv,le_div_iff₀ hd0,div_le_iff₀ hd0]
    exact ⟨hl,hh⟩
  have hCeil (i : ℤ) (t : ℝ) :
      t ∈ Ioc (u i:ℝ) (v i:ℝ) ↔ ⌈t*(d:ℝ)⌉ = i := by
    rw [mem_Ioc,hu,hv,div_lt_iff₀ hd0,le_div_iff₀ hd0]
    have he (a : ℤ) : (a:ℝ)-1 = ((a-1:ℤ):ℝ) := by norm_num
    rw [he,← Int.lt_ceil,← Int.ceil_le]
    omega
  refine ⟨s,u,v,w,?_,?_⟩
  · intro i hi _ ht
    exact ⟨(hcell i hi).1.trans_lt ht.1, ht.2.trans (hcell i hi).2⟩
  · intro t ht
    let i : ℤ := ⌈t*(d:ℝ)⌉
    have hi : i ∈ s := by
      apply Finset.mem_Ioc.mpr
      refine ⟨(Int.lt_ceil.2 ?_), (Int.ceil_le.2 ?_)⟩
      · push_cast
        exact mul_lt_mul_of_pos_right ht.1 hd0
      · push_cast
        exact mul_le_mul_of_nonneg_right ht.2 hd0.le
    have hti : t ∈ Ioc (u i:ℝ) (v i:ℝ) := (hCeil _ _).2 rfl
    have hsum : (∑ j ∈ s, (Ioc (u j:ℝ) (v j:ℝ)).indicator (fun _ => w j) t) = w i := by
      rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hti]
      intro j _ hj
      exact indicator_of_notMem (fun htj => hj ((hCeil _ _).1 htj).symm) _
    rw [hsum]
    have hvR : (v i:ℝ) ∈ Icc (-(R:ℝ)) (R:ℝ) :=
      ⟨ht.1.le.trans hti.2, (hcell i hi).2⟩
    have hD : dist t (v i:ℝ) < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hti.2)]
      have hu' : (u i:ℝ) < t := hti.1
      have hw : (v i:ℝ)-(u i:ℝ) = (d:ℝ)⁻¹ := by
        rw [hu,hv,← sub_div]
        ring
      linarith
    apply le_of_lt
    have hh := hδf t (Ioc_subset_Icc_self ht) _ hvR hD
    change dist (f t) (f (v i:ℝ)) < ε at hh
    rw [Real.dist_eq] at hh
    exact hh

/-- The finite integer count viewed as a real random variable. -/
def realCount (x y : ℝ) (c : Configuration) : ℝ :=
  (intervalCount x y c).toReal

theorem measurable_realCount (x y : ℝ) : Measurable (realCount x y) :=
  (measurable_intervalCount x y).ennreal_toReal

theorem realCount_nonneg (x y : ℝ) (c : Configuration) : 0 ≤ realCount x y c :=
  ENNReal.toReal_nonneg

/-- A nonnegative compact cutoff equal to one on an interval bounds its count. -/
theorem realCount_le_pointSum_of_one_on (c : Configuration) (x y : ℝ)
    (g : ℝ →C_c ℝ) (hg : ∀ t, 0 ≤ g t) (hOne : ∀ t ∈ Ioc x y, g t = 1) :
    realCount x y c ≤ pointSum g c := by
  have hsg : Summable (fun p : c.val => g (p:ℝ)) := by
    apply summable_of_hasFiniteSupport
    have h := (c.property _ g.hasCompactSupport).preimage
      (f := ((↑) : c.val → ℝ)) Subtype.val_injective.injOn
    exact h.subset fun p hp => ⟨p.property,subset_tsupport _ hp⟩
  have he : (∑' p : c.val, ENNReal.ofReal (g (p:ℝ))) = ENNReal.ofReal (pointSum g c) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun p : c.val => hg (p:ℝ)) hsg).symm
  have hpoint : 0 ≤ pointSum g c := tsum_nonneg fun p : c.val => hg (p:ℝ)
  rw [realCount,← interval_count_tsum]
  calc
    _ ≤ (∑' p : c.val, ENNReal.ofReal (g (p:ℝ))).toReal := by
      apply ENNReal.toReal_mono (by rw [he]; exact ENNReal.ofReal_ne_top)
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases hp : (p:ℝ) ∈ Ioc x y
      · rw [indicator_of_mem hp,hOne _ hp,ENNReal.ofReal_one]
      · rw [indicator_of_notMem hp]
        exact bot_le
    _ = _ := by rw [he,ENNReal.toReal_ofReal hpoint]

private def windowPoints (c : Configuration) (x y : ℝ) : Finset c.val :=
  (((c.property _ isCompact_Icc).subset (inter_subset_inter_right _ Ioc_subset_Icc_self)).preimage
    (f := ((↑) : c.val → ℝ)) Subtype.val_injective.injOn |>.subset
    (fun {p} hp => ⟨p.property,hp⟩ : ∀ {p : c.val}, (p:ℝ) ∈ Ioc x y →
      (p:ℝ) ∈ c.val ∩ Ioc x y)).toFinset

private theorem mem_windowPoints {c : Configuration} {p : c.val} {x y : ℝ} :
    p ∈ windowPoints c x y ↔ (p:ℝ) ∈ Ioc x y := by
  simp only [windowPoints, Set.Finite.mem_toFinset]
  rfl

private theorem realCount_eq_sum (c : Configuration) (x y l r : ℝ)
    (hsub : Ioc l r ⊆ Ioc x y) :
    realCount l r c =
      ∑ p ∈ windowPoints c x y, (Ioc l r).indicator (fun _ => (1:ℝ)) (p:ℝ) := by
  unfold realCount
  rw [← interval_count_tsum c l r, tsum_eq_sum (s := windowPoints c x y)]
  · rw [ENNReal.toReal_sum (fun p _ => ?_)]
    · apply Finset.sum_congr rfl
      intro p _
      by_cases hp : (p:ℝ) ∈ Ioc l r <;>
        simp [hp, Set.indicator_of_mem, Set.indicator_of_notMem]
    · by_cases hp : (p:ℝ) ∈ Ioc l r <;> simp [hp, Set.indicator_of_mem, Set.indicator_of_notMem]
  · intro p hp
    exact indicator_of_notMem (fun hr => hp (mem_windowPoints.2 (hsub hr))) _

private theorem realCount_self_eq_card (c : Configuration) (x y : ℝ) :
    realCount x y c = ((windowPoints c x y).card:ℝ) := by
  rw [realCount_eq_sum c x y x y Subset.rfl]
  calc
    _ = ∑ _ ∈ windowPoints c x y, (1:ℝ) := Finset.sum_congr rfl fun p hp =>
      indicator_of_mem (mem_windowPoints.1 hp) _
    _ = _ := by simp

private theorem pointSum_eq_sum_window (c : Configuration) (f : ℝ →C_c ℝ) (x y : ℝ)
    (hf : ∀ t, f t ≠ 0 → t ∈ Ioc x y) :
    pointSum f c = ∑ p ∈ windowPoints c x y, f (p:ℝ) := by
  unfold pointSum
  exact tsum_eq_sum (fun p hp => by
    by_contra hn
    exact hp (mem_windowPoints.2 (hf (p:ℝ) hn)))

private theorem pointSum_norm_le_window (c : Configuration) (f : ℝ →C_c ℝ) (x y : ℝ)
    (hf : ∀ t, f t ≠ 0 → t ∈ Ioc x y) :
    ‖pointSum f c‖ ≤ ‖f.toBoundedContinuousFunction‖*realCount x y c := by
  rw [pointSum_eq_sum_window c f x y hf, realCount_self_eq_card]
  calc
    _ ≤ ∑ p ∈ windowPoints c x y, ‖f (p:ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ windowPoints c x y, ‖f.toBoundedContinuousFunction‖ := Finset.sum_le_sum fun p _ =>
      f.toBoundedContinuousFunction.norm_coe_le_norm (p:ℝ)
    _ = _ := by simp [mul_comm]

private theorem pointSum_step_error (c : Configuration) (f : ℝ →C_c ℝ) {x y : ℝ}
    (hf : ∀ t, f t ≠ 0 → t ∈ Ioc x y)
    (s : Finset ℤ) (u v : ℤ → ℝ) (w : ℤ → ℝ) (ε : ℝ)
    (hsub : ∀ i ∈ s, Ioc (u i) (v i) ⊆ Ioc x y)
    (happrox : ∀ t ∈ Ioc x y,
      |f t - ∑ i ∈ s, (Ioc (u i) (v i)).indicator (fun _ => w i) t| ≤ ε) :
    ‖pointSum f c - ∑ i ∈ s, w i*realCount (u i) (v i) c‖ ≤ ε*realCount x y c := by
  let P := windowPoints c x y
  have he : (∑ i ∈ s, w i*realCount (u i) (v i) c) =
      ∑ p ∈ P, ∑ i ∈ s, (Ioc (u i) (v i)).indicator (fun _ => w i) (p:ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [realCount_eq_sum c x y _ _ (hsub i hi), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : (p:ℝ) ∈ Ioc (u i) (v i) <;> simp [hp]
  rw [pointSum_eq_sum_window c f x y hf, he, ← Finset.sum_sub_distrib, realCount_self_eq_card]
  calc
    _ ≤ ∑ p ∈ P, ‖f (p:ℝ) - ∑ i ∈ s, (Ioc (u i) (v i)).indicator (fun _ => w i) (p:ℝ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ P, ε := Finset.sum_le_sum fun p hp => by
      rw [Real.norm_eq_abs]
      exact happrox p (mem_windowPoints.1 hp)
    _ = _ := by simp [P,mul_comm]

/-- A compact test is integrable whenever the count on a containing
interval has finite expectation. -/
theorem integrable_pointSum_of_intervalCount {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : Ω → Configuration} (hC : AEMeasurable C μ)
    (f : ℝ →C_c ℝ) {x y : ℝ} (hf : ∀ t, f t ≠ 0 → t ∈ Ioc x y)
    (hI : Integrable (fun ω => realCount x y (C ω)) μ) :
    Integrable (fun ω => pointSum f (C ω)) μ :=
  (hI.const_mul ‖f.toBoundedContinuousFunction‖).mono'
    ((continuous_pointSum f).measurable.comp_aemeasurable hC).aestronglyMeasurable
    (ae_of_all _ fun ω => pointSum_norm_le_window (C ω) f x y hf)

private theorem integral_pointSum_step_error
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : Ω → Configuration)
    (f : ℝ →C_c ℝ) {x y : ℝ} (hf : ∀ t, f t ≠ 0 → t ∈ Ioc x y)
    (s : Finset ℤ) (u v : ℤ → ℝ) (w : ℤ → ℝ) (ε : ℝ)
    (hsub : ∀ i ∈ s, Ioc (u i) (v i) ⊆ Ioc x y)
    (happrox : ∀ t ∈ Ioc x y,
      |f t-∑ i ∈ s, (Ioc (u i) (v i)).indicator (fun _ => w i) t| ≤ ε)
    (hWin : Integrable (fun ω => realCount x y (C ω)) μ)
    (hF : Integrable (fun ω => pointSum f (C ω)) μ)
    (hG : ∀ i ∈ s, Integrable (fun ω => realCount (u i) (v i) (C ω)) μ) :
    ‖(∫ ω, pointSum f (C ω) ∂μ) -
      (∑ i ∈ s, w i*(∫ ω, realCount (u i) (v i) (C ω) ∂μ))‖ ≤
      ε*(∫ ω, realCount x y (C ω) ∂μ) := by
  let g (i : ℤ) (ω : Ω) := w i*realCount (u i) (v i) (C ω)
  have hgi (i : ℤ) (hi : i ∈ s) : Integrable (g i) μ := (hG i hi).const_mul _
  have he : (∫ ω, ∑ i ∈ s, g i ω ∂μ) = ∑ i ∈ s, w i*(∫ ω, realCount (u i) (v i) (C ω) ∂μ) := by
    rw [integral_finsetSum s hgi]
    simp only [g,integral_const_mul]
  rw [← he, ← integral_sub hF (integrable_finsetSum s hgi), ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hWin.const_mul ε) (ae_of_all _ fun ω =>
    pointSum_step_error (C ω) f hf s u v w ε hsub happrox)

/-- Convergence of the individual rational interval means implies
convergence of every compact point test. The limiting configurations
and the finite configurations may live on different sample spaces. -/
theorem integrable_and_tendsto_pointSum_of_rational_interval_means
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {S : Type*} [MeasurableSpace S]
    (μ : ∀ n, Measure (Ω n)) {P : Measure S}
    (X : ∀ n, Ω n → Configuration) (C : S → Configuration)
    (hX : ∀ n, AEMeasurable (X n) (μ n)) (hC : AEMeasurable C P)
    (hCount : ∀ x y : ℚ, (∀ n, Integrable (fun ω => realCount (x:ℝ) (y:ℝ) (X n ω)) (μ n)) ∧
      Integrable (fun w => realCount (x:ℝ) (y:ℝ) (C w)) P ∧
      Tendsto (fun n => ∫ ω, realCount (x:ℝ) (y:ℝ) (X n ω) ∂μ n) atTop
        (𝓝 (∫ w, realCount (x:ℝ) (y:ℝ) (C w) ∂P)))
    (f : ℝ →C_c ℝ) :
    Integrable (fun w => pointSum f (C w)) P ∧
    Tendsto (fun n => ∫ ω, pointSum f (X n ω) ∂μ n) atTop (𝓝 (∫ w, pointSum f (C w) ∂P)) := by
  obtain ⟨B,hB⟩ := f.hasCompactSupport.bddAbove_image continuous_abs.continuousOn
  obtain ⟨R,hR⟩ := exists_nat_gt (max B 0)
  have hSupport (t : ℝ) (ht : f t ≠ 0) : t ∈ Ioc (-(R:ℝ)) (R:ℝ) := by
    have hb := hB (mem_image_of_mem _ (subset_tsupport _ ht))
    have h := abs_lt.mp (hb.trans_lt ((le_max_left _ _).trans_lt hR))
    exact ⟨h.1,h.2.le⟩
  obtain ⟨hWinX,hWinC,hWin⟩ := hCount (-(R:ℚ)) (R:ℚ)
  push_cast at hWinX hWinC hWin
  have hFi (n : ℕ) := integrable_pointSum_of_intervalCount (hX n) f hSupport (hWinX n)
  have hF := integrable_pointSum_of_intervalCount hC f hSupport hWinC
  refine ⟨hF, Metric.tendsto_nhds.2 ?_⟩
  intro ε hε
  let M : ℝ := 1+|∫ w, realCount (-(R:ℝ)) (R:ℝ) (C w) ∂P|
  have hM : 0 < M := by dsimp [M]; positivity
  have hWinBound : ∀ᶠ n in atTop, (∫ ω, realCount (-(R:ℝ)) (R:ℝ) (X n ω) ∂μ n) ≤ M := by
    filter_upwards [(Metric.tendsto_nhds.1 hWin) 1 zero_lt_one] with n hn
    rw [Real.dist_eq] at hn
    dsimp only [M]
    linarith [(abs_lt.mp hn).2,le_abs_self (∫ w, realCount (-(R:ℝ)) (R:ℝ) (C w) ∂P)]
  have hWinLimit : (∫ w, realCount (-(R:ℝ)) (R:ℝ) (C w) ∂P) ≤ M := by
    dsimp only [M]
    linarith [le_abs_self (∫ w, realCount (-(R:ℝ)) (R:ℝ) (C w) ∂P)]
  let η : ℝ := ε/(3*(M+1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hηM : η*M < ε/3 := by
    have he : η*(M+1) = ε/3 := by dsimp [η]; field_simp
    linarith
  obtain ⟨s,u,v,w,hsub,happrox⟩ := exists_rational_step_approx f R hη
  let A (n : ℕ) := ∫ ω, pointSum f (X n ω) ∂μ n
  let B (n : ℕ) := ∑ i ∈ s, w i*(∫ ω, realCount (u i:ℝ) (v i:ℝ) (X n ω) ∂μ n)
  let D := ∑ i ∈ s, w i*(∫ p, realCount (u i:ℝ) (v i:ℝ) (C p) ∂P)
  let E := ∫ p, pointSum f (C p) ∂P
  have hStep : Tendsto B atTop (𝓝 D) := by
    apply tendsto_finsetSum s
    intro i _
    exact ((hCount (u i) (v i)).2.2).const_mul (w i)
  have hε3 : 0 < ε/3 := by positivity
  filter_upwards [hWinBound, (Metric.tendsto_nhds.1 hStep) _ hε3] with n hn hn'
  change dist (A n) E < ε
  have hAB : dist (A n) (B n) ≤ η*M := by
    rw [dist_eq_norm]
    exact (integral_pointSum_step_error (X n) f hSupport s (fun i => u i) (fun i => v i) w η
      hsub happrox (hWinX n) (hFi n) (fun i _ => (hCount (u i) (v i)).1 n)).trans
      (mul_le_mul_of_nonneg_left hn hη.le)
  have hED : dist E D ≤ η*M := by
    rw [dist_eq_norm]
    exact (integral_pointSum_step_error C f hSupport s (fun i => u i) (fun i => v i) w η
      hsub happrox hWinC hF (fun i _ => (hCount (u i) (v i)).2.1)).trans
      (mul_le_mul_of_nonneg_left hWinLimit hη.le)
  calc
    _ ≤ dist (A n) (B n) + dist (B n) E := dist_triangle _ _ _
    _ ≤ dist (A n) (B n) + (dist (B n) D + dist D E) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by
      rw [dist_comm D E]
      linarith

end SineBetaBKT
