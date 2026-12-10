module

public import SineBetaBKT.PhaseFinite
public import SineBetaBKT.PhaseCovariance
public import MatrixBougerol.L2PicardContraction
public import MatrixBougerol.ContinuousPredictableL2
public import MatrixBougerol.ContinuousLocalItoLocality

/-! Actual finite-horizon phase uniqueness from the existing finite-driver
successor energy inequality. The bounded phase coefficients and residual
equations produce all moment bounds internally. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.L2FiniteDriverPicardStep MatrixBougerol.L2PicardMomentProfile
open MatrixBougerol.L2PicardContraction MatrixBougerol.ContinuousPredictableL2

namespace SineBetaPhaseFinite

lemma diffusion_norm_le_two (z : State) (i u : Fin 2) : ‖diffusion z i u‖ ≤ 2 := by
  by_cases hi : i = 0
  · by_cases hu : u = 0
    · simp only [diffusion, hi, hu, ↓reduceIte]
      exact (norm_sub_le _ _).trans (by
        simpa only [Real.norm_eq_abs, norm_one] using
          (show |Real.cos (z 0)| + 1 ≤ 2 by linarith [Real.abs_cos_le_one (z 0)]))
    · simpa [diffusion, hi, hu, Real.norm_eq_abs] using
        (Real.abs_sin_le_one (z 0)).trans (show (1 : ℝ) ≤ 2 by norm_num)
  · simp [diffusion, hi]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma drift_norm_le_bound (a x ell : ℝ) (z : State) (i : Fin 2) :
    ‖drift a x ell z i‖ ≤ (driftBound a x ell : ℝ) := by
  have hsin : ‖Real.sin (z 0)‖ ≤ 1 := Real.abs_sin_le_one _
  have hcos : ‖Real.cos (z 0) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      simpa only [Real.norm_eq_abs, norm_one] using
        (show |Real.cos (z 0)| + 1 ≤ 2 by linarith [Real.abs_cos_le_one (z 0)]))
  have hF := norm_forcing_le a x (z 1)
  have hFb : 0 ≤ forcingBound a x := by unfold forcingBound; positivity
  by_cases hi : i = 0
  · simp only [drift, hi, ↓reduceIte]
    calc
      _ ≤ (‖forcing a x (z 1)‖ + ‖a * Real.sin (z 0)‖) +
          ‖ell * (Real.cos (z 0) - 1)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (driftBound a x ell : ℝ) := by
        simp only [norm_mul, Real.norm_eq_abs] at *
        change _ ≤ forcingBound a x + |a| + 2 * |ell| + 1
        nlinarith [mul_le_mul_of_nonneg_left hsin (abs_nonneg a),
          mul_le_mul_of_nonneg_left hcos (abs_nonneg ell)]
  · simp only [drift, hi, ↓reduceIte, norm_one]
    change 1 ≤ forcingBound a x + |a| + 2 * |ell| + 1
    linarith [abs_nonneg a, abs_nonneg ell]

/-- A bounded adapted integrand has a bounded actual horizon energy. -/
lemma bounded_horizon_energy (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C t : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ s, ‖K s ω‖ ≤ (C : ℝ)) :
    MemLp (horizonIntegrand K t) 2 (volume.prod P) ∧
      (∫ z, horizonIntegrand K t z ^ 2 ∂volume.prod P) ≤ (C : ℝ)^2 * t := by
  have hcap : ∀ s, s ≤ t → (∫ ω, K s ω ^ 2 ∂P) ≤ ((C^2 : ℝ≥0) : ℝ) := by
    intro s _
    have hsq : ∀ᵐ ω ∂P, K s ω ^ 2 ≤ (C : ℝ)^2 :=
      hKb.mono fun ω h => by
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (h s) 2
    have hle := integral_mono_ae
      ((boundedAdapted_memLp_two ℱ K hKa C hKb s).integrable_sq)
      (integrable_const ((C : ℝ)^2)) hsq
    simpa only [NNReal.coe_pow, integral_const, probReal_univ, one_smul] using hle
  simpa only [NNReal.coe_pow] using horizon_memLp_and_energy ℱ K hKa hKc
    (boundedAdapted_memLp_two ℱ K hKa C hKb) t (C^2) hcap

/-- Bounded phase coefficients and the actual residual equation produce the
coordinate L² bound; this is a consequence, not a solution-class assumption. -/
theorem finite_phase_residual_moments (a x ell theta : ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → State) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX0 : X 0 =ᵐ[P] fun _ => initial theta) (T : ℝ≥0)
    (hXeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → ∀ i,
      X t ω i - X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (X r.toNNReal ω) i) =
        ∑ u, phaseIto B hB ℱ hBa hind X hXa hXc i u t ω) :
    ∀ i t, t ≤ T → MemLp (fun ω => X t ω i) 2 P ∧
      (∫ ω, X t ω i ^ 2 ∂P) ≤
        4 * (theta^2 + (driftBound a x ell : ℝ)^2 * (T : ℝ)^2 + 8*T) := by
  intro i t ht
  let D := fun s ω => drift a x ell (X s ω) i
  have hDa : StronglyAdapted ℱ D := fun s =>
    (lipschitz_drift a x ell i).continuous.comp_stronglyMeasurable (hXa s)
  have hDc : ∀ᵐ ω ∂P, Continuous (fun s => D s ω) :=
    hXc.mono fun _ h => (lipschitz_drift a x ell i).continuous.comp h
  have hdE := bounded_horizon_energy ℱ D hDa hDc (driftBound a x ell) t
    (Eventually.of_forall fun ω s => drift_norm_le_bound _ _ _ _ _)
  have hd := adaptedTimePrimitive_memLp_of_horizon_memLp ℱ D hDa hDc t hdE.1
  have hDI := (adaptedTimePrimitive_spec P D hDc).1
  let J := fun u => phaseIto B hB ℱ hBa hind X hXa hXc i u t
  have hj (u : Fin 2) : MemLp (J u) 2 P ∧ (∫ ω, J u ω ^ 2 ∂P) ≤ 4*t := by
    let K := fun s ω => diffusion (X s ω) i u
    have hKa : StronglyAdapted ℱ K := fun s =>
      (lipschitz_diffusion i u).continuous.comp_stronglyMeasurable (hXa s)
    have hKc : ∀ᵐ ω ∂P, Continuous (fun s => K s ω) :=
      hXc.mono fun _ h => (lipschitz_diffusion i u).continuous.comp h
    have hp := bounded_horizon_energy ℱ K hKa hKc 2 t
      (Eventually.of_forall fun ω s => diffusion_norm_le_two _ _ _)
    refine ⟨continuousLocalIto_memLp_of_memLp (hB u) ℱ (hBa u) (hind u) K hKa hKc t hp.1, ?_⟩
    have he := continuousLocalIto_energy_of_memLp (hB u) ℱ (hBa u) (hind u) K hKa hKc t hp.1
    exact he.trans_le (by convert hp.2 using 1; norm_num)
  have heq : (fun ω => X t ω i) =ᵐ[P] fun ω => initial theta i +
      adaptedTimePrimitive D t ω + J 0 ω + J 1 ω := by
    filter_upwards [hXeq, hX0, hDI] with ω he h0 hdI
    have h := he t ht i
    have hinit := congrFun h0 i
    rw [Fin.sum_univ_two] at h
    dsimp only [J, D] at *
    rw [hdI t]
    linarith
  have h2 : MemLp (fun ω => X t ω i) 2 P :=
    ((((memLp_const (initial theta i)).add hd.1).add (hj 0).1).add (hj 1).1).ae_eq heq.symm
  refine ⟨h2, ?_⟩
  have hpt : ∀ᵐ ω ∂P, X t ω i ^ 2 ≤ 4 *
      ((initial theta i)^2 + (adaptedTimePrimitive D t ω)^2 + (J 0 ω)^2 + (J 1 ω)^2) := by
    filter_upwards [heq] with ω he
    rw [he]
    nlinarith [sq_nonneg (initial theta i - adaptedTimePrimitive D t ω),
      sq_nonneg (J 0 ω - J 1 ω),
      sq_nonneg (initial theta i + adaptedTimePrimitive D t ω - J 0 ω - J 1 ω)]
  have hle := integral_mono_ae h2.integrable_sq
    (((((integrable_const ((initial theta i)^2)).add hd.1.integrable_sq).add
      (hj 0).1.integrable_sq).add (hj 1).1.integrable_sq).const_mul 4) hpt
  have hinit : (initial theta i)^2 ≤ theta^2 := by
    by_cases hi : i = 0
    · simp [initial, hi]
    · simp [initial, hi, sq_nonneg]
  have hde : (∫ ω, adaptedTimePrimitive D t ω ^ 2 ∂P) ≤
      (driftBound a x ell : ℝ)^2 * (t : ℝ)^2 := by
    apply hd.2.trans
    nlinarith [mul_le_mul_of_nonneg_left hdE.2 t.coe_nonneg]
  rw [integral_const_mul] at hle
  have hs1 := integral_add
    (((integrable_const ((initial theta i)^2)).add hd.1.integrable_sq).add (hj 0).1.integrable_sq)
    (hj 1).1.integrable_sq
  have hs2 := integral_add ((integrable_const ((initial theta i)^2)).add hd.1.integrable_sq)
    (hj 0).1.integrable_sq
  have hs3 := integral_add (integrable_const ((initial theta i)^2)) hd.1.integrable_sq
  simp only [Pi.add_apply] at hs1 hs2 hs3 hle
  rw [hs1, hs2, hs3] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  have htt : (t : ℝ) ≤ T := ht
  have hmono : (driftBound a x ell : ℝ)^2 * (t : ℝ)^2 ≤
      (driftBound a x ell : ℝ)^2 * (T : ℝ)^2 := by gcongr
  linarith [hinit, hde, (hj 0).2, (hj 1).2]

/-- Conditional finite-horizon uniqueness with the uniform second-moment
bound exposed. Only canonical residual equations up to `T` are used. -/
theorem finite_phase_unique_of_difference_moments (a x ell theta : ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (X Y : ℝ≥0 → Ω → State)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX2 : ∀ i t, MemLp (fun ω => X t ω i) 2 P)
    (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P)
    (T : ℝ≥0) (A : ℝ) (hA : 0 ≤ A)
    (hbase : ∀ i s, s ≤ T → (∫ ω, (X s ω i - Y s ω i) ^ 2 ∂P) ≤ A)
    (hX0 : X 0 =ᵐ[P] fun _ => initial theta)
    (hY0 : Y 0 =ᵐ[P] fun _ => initial theta)
    (hXeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → ∀ i,
      X t ω i - X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (X r.toNNReal ω) i) =
        ∑ u, phaseIto B hB ℱ hBa hind X hXa hXc i u t ω)
    (hYeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → ∀ i,
      Y t ω i - Y 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (Y r.toNNReal ω) i) =
        ∑ u, phaseIto B hB ℱ hBa hind Y hYa hYc i u t ω) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ T → X t ω = Y t ω := by
  have hIt (Z : ℝ≥0 → Ω → State) (hZa : StronglyAdapted ℱ Z)
      (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) (i u : Fin 2) (t : ℝ≥0) :
      ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (fun s ω => diffusion (Z s ω) i u) t ∧
        phaseIto B hB ℱ hBa hind Z hZa hZc i u t =ᵐ[P]
          itoTerminalIsometry (hB u).toIsPreBrownianReal ℱ (hBa u) (hind u) H := by
    let K := fun s ω => diffusion (Z s ω) i u
    have hKa : StronglyAdapted ℱ K := fun s =>
      (lipschitz_diffusion i u).continuous.comp_stronglyMeasurable (hZa s)
    have hKc : ∀ᵐ ω ∂P, Continuous (fun s => K s ω) :=
      hZc.mono fun _ h => (lipschitz_diffusion i u).continuous.comp h
    have hp := horizonIntegrand_memLp_two ℱ K hKa hKc 2 t
      (Eventually.of_forall fun ω s => diffusion_norm_le_two _ _ _)
    exact ⟨continuousPredictableL2Input ℱ K hKa hKc t hp,
      continuousPredictableL2Input_coeFn ℱ K hKa hKc t hp,
      continuousLocalIto_terminal_of_memLp (hB u) ℱ (hBa u) (hind u) K hKa hKc t hp⟩
  have hEq (Z : ℝ≥0 → Ω → State) (hZa : StronglyAdapted ℱ Z)
      (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
      (hZ0 : Z 0 =ᵐ[P] fun _ => initial theta)
      (heq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → ∀ i,
        Z t ω i - Z 0 ω i -
          (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (Z r.toNNReal ω) i) =
          ∑ u, phaseIto B hB ℱ hBa hind Z hZa hZc i u t ω)
      (i : Fin 2) (t : ℝ≥0) (ht : t ≤ T) :
      (fun ω => Z t ω i) =ᵐ[P] fun ω => initial theta i +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (Z r.toNNReal ω) i) +
        ∑ u, phaseIto B hB ℱ hBa hind Z hZa hZc i u t ω := by
    filter_upwards [heq, hZ0] with ω he h0
    have hh := he t ht i
    have hinit := congrFun h0 i
    linarith
  let rate := finiteDriverPicardRate 2 2 0 0 (driftLip a x ell) 1 T
  have hrate : 0 < rate := finiteDriverPicardRate_pos 2 2 0 0 (driftLip a x ell) 1 T
  have hgeo : ∀ k i t, t ≤ T → (∫ ω, (X t ω i - Y t ω i) ^ 2 ∂P) ≤
      A * Real.exp (rate * t) * (1 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro i t ht
      simp only [pow_zero, mul_one]
      have he : 1 ≤ Real.exp (rate * t) := Real.one_le_exp_iff.mpr (by positivity)
      nlinarith only [hbase i t ht, hA, he]
    | succ k ih =>
      intro i t ht
      choose H hH hIH using (fun u => hIt X hXa hXc i u t)
      choose G hG hJG using (fun u => hIt Y hYa hYc i u t)
      have hc := finite_driver_successor_profile_bound 2 2 B
        (fun u => (hB u).toIsPreBrownianReal) ℱ hBa hind
        (fun z => drift a x ell z i) (fun z u => diffusion z i u)
        (driftLip a x ell) 1 (lipschitz_drift a x ell i) (lipschitz_diffusion i)
        X Y hXa hYa hXc hYc hX2 hY2
        (fun s => A * Real.exp (rate * s) * (1 / 4 : ℝ) ^ k)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe))).mul continuous_const) t
        (fun j s hs => ih j s (hs.trans ht)) (fun _ => initial theta i)
        (fun ω => X t ω i) (fun ω => Y t ω i) (hX2 i t) (hY2 i t)
        (fun u => phaseIto B hB ℱ hBa hind X hXa hXc i u t)
        (fun u => phaseIto B hB ℱ hBa hind Y hYa hYc i u t)
        H G hH hG hIH hJG (hEq X hXa hXc hX0 hXeq i t ht)
        (hEq Y hYa hYc hY0 hYeq i t ht)
      exact hc.trans (finite_driver_exponential_profile_step 2 2 0 0
        (driftLip a x ell) 1 T A hA k t ht)
  have hfixed (i : Fin 2) (t : ℝ≥0) (ht : t ≤ T) :
      (fun ω => X t ω i) =ᵐ[P] fun ω => Y t ω i := by
    have hz : (∫ ω, (X t ω i - Y t ω i) ^ 2 ∂P) = 0 := by
      apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
      have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (A * Real.exp (rate * t))
      rw [mul_zero] at hl
      exact ge_of_tendsto' hl (fun k => hgeo k i t ht)
    have he := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X t ω i - Y t ω i))
      ((hX2 i t).sub (hY2 i t)).integrable_sq).mp hz
    filter_upwards [he] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hci (i : Fin 2) := continuous_process_indistinguishable
    (fun t ω => X (min t T) ω i) (fun t ω => Y (min t T) ω i)
    (hXc.mono fun _ h => ((continuous_apply i).comp h).comp (continuous_id.min continuous_const))
    (hYc.mono fun _ h => ((continuous_apply i).comp h).comp (continuous_id.min continuous_const))
    (fun t => hfixed i (min t T) (min_le_right _ _))
  filter_upwards [ae_all_iff.mpr hci] with ω hω t ht
  funext i
  simpa only [min_eq_left ht] using hω i t

/-- Actual finite-horizon pathwise uniqueness for the phase equation. There
are no moment assumptions on either candidate: bounded coefficients and the
residuals produce them before the existing L² contraction inequality is used. -/
theorem finite_phase_pathwise_unique (a x ell theta : ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (X Y : ℝ≥0 → Ω → State)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (T : ℝ≥0)
    (hX0 : X 0 =ᵐ[P] fun _ => initial theta)
    (hY0 : Y 0 =ᵐ[P] fun _ => initial theta)
    (hXeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → ∀ i,
      X t ω i - X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (X r.toNNReal ω) i) =
        ∑ u, phaseIto B hB ℱ hBa hind X hXa hXc i u t ω)
    (hYeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → ∀ i,
      Y t ω i - Y 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (Y r.toNNReal ω) i) =
        ∑ u, phaseIto B hB ℱ hBa hind Y hYa hYc i u t ω) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ T → X t ω = Y t ω := by
  let stop := fun (Z : ℝ≥0 → Ω → State) t ω => Z (min t T) ω
  have hsa (Z : ℝ≥0 → Ω → State) (hZa : StronglyAdapted ℱ Z) :
      StronglyAdapted ℱ (stop Z) := fun t =>
    (hZa (min t T)).mono (ℱ.mono (min_le_left _ _))
  have hsc (Z : ℝ≥0 → Ω → State)
      (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) :
      ∀ᵐ ω ∂P, Continuous (fun t => stop Z t ω) :=
    hZc.mono fun _ h => h.comp (continuous_id.min continuous_const)
  have hstopEq (Z : ℝ≥0 → Ω → State) (hZa : StronglyAdapted ℱ Z)
      (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
      (heq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → ∀ i,
        Z t ω i - Z 0 ω i -
          (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (Z r.toNNReal ω) i) =
          ∑ u, phaseIto B hB ℱ hBa hind Z hZa hZc i u t ω) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → ∀ i,
        stop Z t ω i - stop Z 0 ω i -
          (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (stop Z r.toNNReal ω) i) =
          ∑ u, phaseIto B hB ℱ hBa hind (stop Z) (hsa Z hZa) (hsc Z hZc) i u t ω := by
    have hn (i u : Fin 2) :=
      MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
        (hB u) ℱ (hBa u) (hind u)
        (fun s ω => diffusion (Z s ω) i u) (fun s ω => diffusion (stop Z s ω) i u)
        (fun s => (lipschitz_diffusion i u).continuous.comp_stronglyMeasurable (hZa s))
        (fun s => (lipschitz_diffusion i u).continuous.comp_stronglyMeasurable (hsa Z hZa s))
        (hZc.mono fun _ h => (lipschitz_diffusion i u).continuous.comp h)
        ((hsc Z hZc).mono fun _ h => (lipschitz_diffusion i u).continuous.comp h)
    filter_upwards [heq, ae_all_iff.mpr fun i => ae_all_iff.mpr (hn i)] with ω he hi
    intro t ht i
    have hd : (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (stop Z r.toNNReal ω) i) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (Z r.toNNReal ω) i := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrT : r.toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      simp only [stop, min_eq_left hrT]
    have hsum : (∑ u, phaseIto B hB ℱ hBa hind Z hZa hZc i u t ω) =
        ∑ u, phaseIto B hB ℱ hBa hind (stop Z) (hsa Z hZa) (hsc Z hZc) i u t ω := by
      apply Finset.sum_congr rfl
      intro u _
      exact hi i u t (fun s hs => by simp only [stop, min_eq_left (hs.trans ht)]) t le_rfl
    change Z (min t T) ω i - Z (min (0 : ℝ≥0) T) ω i - _ = _
    rw [min_eq_left ht, min_eq_left (show (0 : ℝ≥0) ≤ T by positivity), hd]
    exact (he t ht i).trans hsum
  have hmX := finite_phase_residual_moments a x ell theta B hB ℱ hBa hind X hXa hXc hX0 T hXeq
  have hmY := finite_phase_residual_moments a x ell theta B hB ℱ hBa hind Y hYa hYc hY0 T hYeq
  let C : ℝ := 4 * (theta^2 + (driftBound a x ell : ℝ)^2 * (T : ℝ)^2 + 8*T)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h2X (i t) : MemLp (fun ω => stop X t ω i) 2 P :=
    (hmX i (min t T) (min_le_right _ _)).1
  have h2Y (i t) : MemLp (fun ω => stop Y t ω i) 2 P :=
    (hmY i (min t T) (min_le_right _ _)).1
  have hbase (i : Fin 2) (t : ℝ≥0) (_ : t ≤ T) :
      (∫ ω, (stop X t ω i - stop Y t ω i)^2 ∂P) ≤ 4*C := by
    have hp (ω) : (stop X t ω i - stop Y t ω i)^2 ≤
        2 * (stop X t ω i)^2 + 2 * (stop Y t ω i)^2 := by
      nlinarith only [sq_nonneg (stop X t ω i + stop Y t ω i)]
    have hle := integral_mono ((h2X i t).sub (h2Y i t)).integrable_sq
      (((h2X i t).integrable_sq.const_mul 2).add ((h2Y i t).integrable_sq.const_mul 2)) hp
    have hsplit := integral_add ((h2X i t).integrable_sq.const_mul 2)
      ((h2Y i t).integrable_sq.const_mul 2)
    simp only [Pi.add_apply, Pi.sub_apply] at hsplit hle
    rw [hsplit, integral_const_mul, integral_const_mul] at hle
    have hx := (hmX i (min t T) (min_le_right _ _)).2
    have hy := (hmY i (min t T) (min_le_right _ _)).2
    change (∫ ω, stop X t ω i ^ 2 ∂P) ≤ C at hx
    change (∫ ω, stop Y t ω i ^ 2 ∂P) ≤ C at hy
    linarith
  have hsX0 : stop X 0 =ᵐ[P] fun _ => initial theta := by simpa [stop] using hX0
  have hsY0 : stop Y 0 =ᵐ[P] fun _ => initial theta := by simpa [stop] using hY0
  have hu := finite_phase_unique_of_difference_moments a x ell theta B hB ℱ hBa hind
    (stop X) (stop Y) (hsa X hXa) (hsa Y hYa) (hsc X hXc) (hsc Y hYc)
    h2X h2Y T (4*C) (by positivity) hbase hsX0 hsY0
    (hstopEq X hXa hXc hXeq) (hstopEq Y hYa hYc hYeq)
  filter_upwards [hu] with ω hω t ht
  simpa only [stop, min_eq_left ht] using hω t ht

/-- Exact finite-source phase covariance: the translated solution is the
solution with drift parameter `ell+lambda`, on one event for every `t ≤ 1`.
The same-space Cameron–Martin map and its adaptedness preservation remain
explicit; there is no extra Fourier, transport, or moment premise. -/
theorem finite_phase_direction_shift_eq (a x ell lambda theta : ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (tau : Ω → Ω) (htau : QuasiMeasurePreserving tau P P)
    (hshift0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 →
      B 0 t (tau ω) = B 0 t ω + lambda * (t : ℝ))
    (hshift1 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 → B 1 t (tau ω) = B 1 t ω)
    (X : ℝ≥0 → Ω → State) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX0 : X 0 =ᵐ[P] fun _ => initial theta)
    (hXeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 → ∀ i,
      X t ω i - X 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (X r.toNNReal ω) i) =
        ∑ u, phaseIto B hB ℱ hBa hind X hXa hXc i u t ω)
    (hXta : StronglyAdapted ℱ (fun t ω => X t (tau ω)))
    (Y : ℝ≥0 → Ω → State) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY0 : Y 0 =ᵐ[P] fun _ => initial theta)
    (hYeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 → ∀ i,
      Y t ω i - Y 0 ω i -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x (ell + lambda) (Y r.toNNReal ω) i) =
        ∑ u, phaseIto B hB ℱ hBa hind Y hYa hYc i u t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 → X t (tau ω) = Y t ω := by
  obtain ⟨hXt0, hXteq⟩ := finite_phase_direction_covariance a x ell lambda theta
    B hB ℱ hBa hind tau htau hshift0 hshift1 X hXa hXc hX0 hXeq hXta
  exact finite_phase_pathwise_unique a x (ell + lambda) theta B hB ℱ hBa hind
    (fun t ω => X t (tau ω)) Y hXta hYa (htau.ae hXc) hYc 1 hXt0 hY0 hXteq hYeq

end SineBetaPhaseFinite
