import JointMoments.ExteriorConditionalLaw

/-! The annular correlation law for an arbitrary kernel and the weighted
first-correlation bound used after conditioning in Lemma 2.14. -/

open Filter MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace JointMoments

noncomputable section

/-- The annular factorial specification of Definition 1.1 with the kernel
made explicit, as needed for the conditioned law in (22). -/
def IsAnnularDeterminantalLaw (K : ℝ × ℝ → ℝ) (ν : Measure Configuration) : Prop :=
  ∀ (k : ℕ) (ε R : ℝ) (hε : 0 < ε) (f : Row k → ℝ),
    0 < k → Measurable f → (∀ z, 0 ≤ f z) → (∃ M : ℝ, ∀ z, f z ≤ M) →
    (∀ z, (¬ ∀ i, ε < |z i| ∧ |z i| < R) → f z = 0) →
      Integrable (fun C => C.factorialStatistic k ε hε f) ν ∧
      Integrable (fun z => f z * (Matrix.of fun i j => K (z i, z j)).det) ∧
      (∫ C, C.factorialStatistic k ε hε f ∂ν) =
        ∫ z, f z * (Matrix.of fun i j => K (z i, z j)).det

theorem isAnnularDeterminantalLaw_huaPickrellKernel_iff (s : ℝ) (μ : ProbabilityMeasure Configuration) :
    IsAnnularDeterminantalLaw (fun z => huaPickrellKernel s z.1 z.2) μ.toMeasure ↔
      IsHuaPickrellPointLaw s μ := Iff.rfl

/-- The first factorial correlation written as a scalar integral. -/
theorem IsAnnularDeterminantalLaw.integral_pointTestSum {K : ℝ × ℝ → ℝ}
    {ν : Measure Configuration} (hν : IsAnnularDeterminantalLaw K ν)
    (ε R : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) (hfB : ∃ M : ℝ, ∀ x, f x ≤ M)
    (hfs : ∀ x, ¬ (ε < |x| ∧ |x| < R) → f x = 0) :
    Integrable (fun C : Configuration => C.pointTestSum ε hε f) ν ∧
    Integrable (fun x : ℝ => f x * K (x, x)) ∧
    (∫ C, C.pointTestSum ε hε f ∂ν) = ∫ x, f x * K (x, x) := by
  let e : Row 1 ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hp : MeasurePreserving e (volume : Measure (Row 1)) (volume : Measure ℝ) :=
    volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
  obtain ⟨h₁, h₂, h₃⟩ := hν 1 ε R hε (fun z => f (z 0)) (by decide)
    (hf.comp (measurable_pi_apply 0)) (fun z => hf₀ (z 0))
    (by obtain ⟨M, hM⟩ := hfB; exact ⟨M, fun z => hM (z 0)⟩)
    (fun z hz => hfs _ (by simpa only [Fin.forall_fin_one] using hz))
  have he (z : Row 1) : (Matrix.of fun i j => K (z i, z j)).det = K (e z, e z) :=
    Matrix.det_fin_one _
  simp_rw [he, ← pointTestSum_eq_factorial] at h₁ h₂ h₃
  change Integrable ((fun x : ℝ => f x * K (x, x)) ∘ e) volume at h₂
  refine ⟨h₁, (hp.integrable_comp_emb e.measurableEmbedding).mp h₂, ?_⟩
  exact h₃.trans (hp.integral_comp' (fun x => f x * K (x, x)))

/-- The actual Hua–Pickrell diagonal has finite weighted integral on every
bounded window, also for the small-s range of Lemma 2.14. -/
theorem lintegral_huaPickrell_square_diagonal_bounded_lt_top (s R : ℝ)
    (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R) :
    (∫⁻ x in {x : ℝ | |x| < R}, ENNReal.ofReal (x ^ 2 * huaPickrellKernel s x x)) < ∞ := by
  obtain ⟨ε, hε, hsmall⟩ := ISDE.exists_pos_lintegral_sq_huaPickrellBesselKernel_diagonal_lt_top s (by linarith)
  let S := {x : ℝ | |x| < R}
  let T := {x : ℝ | ε < |x|}
  let D := fun x : ℝ => ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)
  have hST : S ⊆ Icc (-ε) ε ∪ (T ∩ S) := by
    intro x hx
    by_cases h : ε < |x|
    · exact Or.inr ⟨h, hx⟩
    · exact Or.inl (abs_le.mp (le_of_not_gt h))
  have hm : MeasurableSet (T ∩ S) :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isOpen_lt continuous_abs continuous_const).measurableSet
  have hD : Measurable D := by
    apply Measurable.ennreal_ofReal
    apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
    exact (ISDE.continuousOn_huaPickrellBesselKernel s).comp
      (continuous_id.prodMk continuous_id).continuousOn (fun _ hx => ⟨hx, hx⟩)
  have htail : (∫⁻ x in T, D x) < ∞ := by
    simpa [D, T] using lintegral_absRpow_huaPickrellBesselKernel_cutoff_lt_top
      s 0 ε hs le_rfl (by linarith) hε
  have hrem : (∫⁻ x in T ∩ S, ENNReal.ofReal (x ^ 2 * ISDE.huaPickrellBesselKernel s x x)) < ∞ := by
    calc
      _ ≤ ∫⁻ x in T ∩ S, ENNReal.ofReal (R ^ 2) * D x := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hm] with x hx
        rw [ENNReal.ofReal_mul (sq_nonneg x)]
        have hsq : x ^ 2 ≤ R ^ 2 := by
          have habs : |x| < R := hx.2
          nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr habs.le), sq_abs x]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hsq) le_rfl
      _ ≤ ∫⁻ x in T, ENNReal.ofReal (R ^ 2) * D x := lintegral_mono_set inter_subset_left
      _ = ENNReal.ofReal (R ^ 2) * ∫⁻ x in T, D x := lintegral_const_mul _ hD
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
  simpa only [huaPickrellKernel_eq_isde] using
    (lt_of_le_of_lt (lintegral_mono_set hST) (lt_of_le_of_lt (lintegral_union_le _ _ _)
      (ENNReal.add_lt_top.mpr ⟨hsmall, hrem⟩)))

private theorem ae_huaPickrell_diagonal_nonneg (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∀ᵐ x : ℝ ∂volume, 0 ≤ huaPickrellKernel s x x := by
  have he : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [he] with x hx
  have h := ISDE.huaPickrellCorrelation_nonneg_of_kernelLimit
    (ISDE.huaPickrellKernelLimit s (by linarith)) (y := fun _ : Fin 1 => x) (fun _ => hx)
  change 0 ≤ Matrix.det (fun _ _ : Fin 1 => ISDE.huaPickrellBesselKernel s x x) at h
  rwa [huaPickrellKernel_eq_isde, ← Matrix.det_fin_one (fun _ _ : Fin 1 => ISDE.huaPickrellBesselKernel s x x)]

private def annularSquareTest (ε R : ℝ) : ℝ → ℝ :=
  {x : ℝ | ε < |x| ∧ |x| < R}.indicator (fun x => x ^ 2)

private theorem measurableSet_annulus (ε R : ℝ) : MeasurableSet {x : ℝ | ε < |x| ∧ |x| < R} :=
  (isOpen_lt continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet

private theorem lintegral_annularSquare_eq_pointTestSum {K : ℝ × ℝ → ℝ} {ν : Measure Configuration}
    (hν : IsAnnularDeterminantalLaw K ν) (hK : ∀ᵐ x : ℝ ∂volume, 0 ≤ K (x, x))
    (ε R : ℝ) (hε : 0 < ε) (hR : 0 < R) :
    (∫⁻ x in {x : ℝ | ε < |x| ∧ |x| < R}, ENNReal.ofReal (x ^ 2 * K (x, x))) =
      ∫⁻ C, ENNReal.ofReal (C.pointTestSum ε hε (annularSquareTest ε R)) ∂ν := by
  have hm := measurableSet_annulus ε R
  let f := annularSquareTest ε R
  have hfm : Measurable f := (measurable_id.pow_const 2).indicator hm
  have hfn (x : ℝ) : 0 ≤ f x := Set.indicator_nonneg (fun x _ => sq_nonneg x) x
  have hfs (x : ℝ) (hx : ¬ (ε < |x| ∧ |x| < R)) : f x = 0 := by
    simp [f, annularSquareTest, hx]
  have hfb (x : ℝ) : f x ≤ R ^ 2 := by
    by_cases hx : ε < |x| ∧ |x| < R
    · change {x : ℝ | ε < |x| ∧ |x| < R}.indicator (fun x => x ^ 2) x ≤ R ^ 2
      simp only [Set.indicator, mem_ofPred_eq, hx.1, hx.2, and_self, ite_true]
      nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx.2.le), sq_abs x]
    · rw [hfs x hx]
      positivity
  obtain ⟨hstat, hdiag, heq⟩ := hν.integral_pointTestSum ε R hε f hfm hfn ⟨R ^ 2, hfb⟩ hfs
  have hn : ∀ᵐ x : ℝ ∂volume, 0 ≤ f x * K (x, x) := hK.mono fun x hx => mul_nonneg (hfn x) hx
  have hn' : ∀ C : Configuration, 0 ≤ C.pointTestSum ε hε f :=
    fun _ => Finset.sum_nonneg fun x _ => hfn x
  have hpoint : {x : ℝ | ε < |x| ∧ |x| < R}.indicator (fun x => ENNReal.ofReal (x ^ 2 * K (x, x))) =
      fun x => ENNReal.ofReal (f x * K (x, x)) := by
    ext x
    by_cases hx : ε < |x| ∧ |x| < R <;> simp [f, annularSquareTest, Set.indicator, hx]
  rw [← lintegral_indicator hm, hpoint, ← ofReal_integral_eq_lintegral_ofReal hdiag hn,
    ← heq, ofReal_integral_eq_lintegral_ofReal hstat (Eventually.of_forall hn')]

/-- The precise domination of the weighted conditional intensity used in
the passage to the second-moment limit in (23). -/
theorem exteriorConditionalLaw_weighted_diagonal_le {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R) (μ : ProbabilityMeasure Configuration)
    (hμ : IsHuaPickrellPointLaw s μ) (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (K : ℝ × ℝ → ℝ) (hK : Measurable K) (hK₀ : ∀ᵐ x : ℝ ∂volume, 0 ≤ K (x, x))
    (hcond : IsAnnularDeterminantalLaw K (exteriorConditionalLaw μ R hpos).toMeasure) :
    (∫⁻ x in {x : ℝ | |x| < R}, ENNReal.ofReal (x ^ 2 * K (x, x))) ≤
      (μ.toMeasure (Configuration.exteriorVoid R))⁻¹ *
        ∫⁻ x in {x : ℝ | |x| < R}, ENNReal.ofReal (x ^ 2 * huaPickrellKernel s x x) := by
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2
  let g (n : ℕ) : ℝ → ℝ≥0∞ :=
    {x | d n < |x| ∧ |x| < R}.indicator (fun x => ENNReal.ofReal (x ^ 2 * K (x, x)))
  have hbase : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2 * K (x, x))) :=
    ((measurable_id.pow_const 2).mul (hK.comp (measurable_id.prodMk measurable_id))).ennreal_ofReal
  have hposD (n : ℕ) : 0 < d n := by unfold d; positivity
  have hDlimit : Tendsto d atTop (𝓝 0) := by
    simpa only [d, one_div, inv_pow, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have hDmono : Antitone d := by
    intro n m hnm
    have hle : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := add_le_add_left (by exact_mod_cast hnm) 1
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)
  have hgmono : Monotone g := fun _ _ hnm =>
    indicator_le_indicator_of_subset (fun _ hx => ⟨(hDmono hnm).trans_lt hx.1, hx.2⟩)
      (fun _ => zero_le)
  have heq (x : ℝ) : (⨆ n, g n x) = {x : ℝ | |x| < R}.indicator
      (fun x => ENNReal.ofReal (x ^ 2 * K (x, x))) x := by
    by_cases hxR : |x| < R
    · rw [indicator_of_mem (show x ∈ {y : ℝ | |y| < R} from hxR)]
      apply le_antisymm
      · exact iSup_le fun n => indicator_le_self' (fun _ _ => zero_le) x
      · by_cases hx : x = 0
        · simp [hx]
        · obtain ⟨n, hn⟩ := (hDlimit.eventually (gt_mem_nhds (abs_pos.mpr hx))).exists
          have hgn : g n x = ENNReal.ofReal (x ^ 2 * K (x, x)) := by simp [g, hn, hxR]
          exact hgn.ge.trans (le_iSup (fun n => g n x) n)
    · simp [g, Set.indicator, hxR]
  rw [← lintegral_indicator (isOpen_lt continuous_abs continuous_const).measurableSet]
  simp_rw [← heq]
  rw [lintegral_iSup (fun n => hbase.indicator (measurableSet_annulus (d n) R)) hgmono]
  apply iSup_le
  intro n
  change (∫⁻ x, g n x) ≤ _
  unfold g
  rw [lintegral_indicator (measurableSet_annulus (d n) R),
    lintegral_annularSquare_eq_pointTestSum hcond hK₀ _ _ (hposD n) hR]
  refine (lintegral_exteriorConditionalLaw_le μ R hpos _).trans ?_
  apply mul_le_mul' le_rfl
  have hAnn := (isAnnularDeterminantalLaw_huaPickrellKernel_iff s μ).mpr hμ
  rw [← lintegral_annularSquare_eq_pointTestSum hAnn (ae_huaPickrell_diagonal_nonneg s hs) _ _ (hposD n) hR]
  exact lintegral_mono_set fun _ hx => hx.2

/-- The weighted diagonal of the conditioned kernel is integrable once
the two-sided cut has supplied its support. -/
theorem integrable_exteriorConditionalLaw_weighted_diagonal {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R) (μ : ProbabilityMeasure Configuration)
    (hμ : IsHuaPickrellPointLaw s μ) (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (K : ℝ × ℝ → ℝ) (hK : Measurable K) (hK₀ : ∀ᵐ x : ℝ ∂volume, 0 ≤ K (x, x))
    (hsupp : ∀ x : ℝ, ¬ |x| < R → K (x, x) = 0)
    (hcond : IsAnnularDeterminantalLaw K (exteriorConditionalLaw μ R hpos).toMeasure) :
    Integrable (fun x : ℝ => x ^ 2 * K (x, x)) := by
  let F : ℝ → ℝ := fun x => x ^ 2 * K (x, x)
  have hm : Measurable F := (measurable_id.pow_const 2).mul
    (hK.comp (measurable_id.prodMk measurable_id))
  have hF₀ : ∀ᵐ x : ℝ ∂volume, 0 ≤ F x := hK₀.mono fun x hx => mul_nonneg (sq_nonneg x) hx
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hF₀).mp
  have he : {x : ℝ | |x| < R}.indicator (fun x => ENNReal.ofReal (F x)) =
      (fun x => ENNReal.ofReal (F x)) := by
    ext x
    by_cases hx : |x| < R <;> simp [F, hx, hsupp]
  rw [← he, lintegral_indicator (isOpen_lt continuous_abs continuous_const).measurableSet]
  have hb := exteriorConditionalLaw_weighted_diagonal_le hs hR μ hμ hpos K hK hK₀ hcond
  exact ne_of_lt (hb.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos)
    (lintegral_huaPickrell_square_diagonal_bounded_lt_top s R hs hR)))

end
end JointMoments
