import JointMoments.ISDELinearStatistic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The concave-power estimate (19) and the integrability of the boundary
variance parameter used in the nonpositive-parameter branch of Theorem 1.2. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal
open OrbitalBeta.Draft OrbitalBeta.Foundations

namespace JointMoments
noncomputable section

/-- The large-point intensity integral is finite at every positive cutoff. -/
theorem lintegral_absRpow_huaPickrellBesselKernel_cutoff_lt_top
    (s p ε : ℝ) (hs : -(1 / 2 : ℝ) < s) (hp : 0 ≤ p)
    (hps : p < 2 * s + 1) (hε : 0 < ε) :
    (∫⁻ x in {x : ℝ | ε < |x|},
      ENNReal.ofReal (|x| ^ p * ISDE.huaPickrellBesselKernel s x x)) < ∞ := by
  let K : Set ℝ := Icc (-1) (-ε) ∪ Icc ε 1
  have hK : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hpunct : K ⊆ ISDE.huaPickrellPointSpace := by
    intro x hx
    rcases hx with hx | hx
    · change x ≠ 0
      linarith [hx.2]
    · change x ≠ 0
      linarith [hx.1]
  have hc : ContinuousOn (fun x : ℝ => |x| ^ p * ISDE.huaPickrellBesselKernel s x x) K :=
    ((Real.continuous_rpow_const hp).comp continuous_abs).continuousOn.mul
      ((ISDE.continuousOn_huaPickrellBesselKernel s).comp
        (continuous_id.prodMk continuous_id).continuousOn (fun _ hx => ⟨hpunct hx, hpunct hx⟩))
  have hi : IntegrableOn (fun x : ℝ => |x| ^ p * ISDE.huaPickrellBesselKernel s x x) K volume :=
    hc.integrableOn_compact hK
  have hfinite : (∫⁻ x in K,
      ENNReal.ofReal (|x| ^ p * ISDE.huaPickrellBesselKernel s x x)) < ∞ :=
    lt_of_le_of_lt
      (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (le_abs_self _))
      (by simpa only [hasFiniteIntegral_iff_enorm, Real.enorm_eq_ofReal_abs] using hi.2)
  have hsub : {x : ℝ | ε < |x|} ⊆ K ∪ {x : ℝ | 1 < |x|} := by
    intro x hx
    change ε < |x| at hx
    by_cases hx₁ : 1 < |x|
    · exact Or.inr hx₁
    · left
      have hb : |x| ≤ 1 := le_of_not_gt hx₁
      rcases le_or_gt x 0 with hx₀ | hx₀
      · left
        rw [abs_of_nonpos hx₀] at hx hb
        exact ⟨by linarith, by linarith⟩
      · right
        rw [abs_of_pos hx₀] at hx hb
        exact ⟨hx.le, hb⟩
  exact lt_of_le_of_lt (lintegral_mono_set hsub)
    (lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr
      ⟨hfinite, lintegral_absRpow_huaPickrellBesselKernel_tail_lt_top s p hs hps⟩))

/-- The first-correlation identity for the large-point power sum, used
after equation (19). -/
theorem lintegral_large_signedPoint_rpow_eq_diagonal {s : ℝ} {μ : Measure Omega}
    (hμ : ISDE.IsHuaPickrellDeterminantal s μ) (p ε : ℝ) (hε : 0 < ε) :
    (∫⁻ ω, (∑' i : ℕ ⊕ ℕ,
      {x : ℝ | ε < |x|}.indicator (fun x => ENNReal.ofReal (|x| ^ p))
        (ISDE.huaPickrellSignedPoint ω i)) ∂μ) =
      ∫⁻ x in {x : ℝ | ε < |x|},
        ENNReal.ofReal (|x| ^ p * ISDE.huaPickrellBesselKernel s x x) := by
  have hm : MeasurableSet {x : ℝ | ε < |x|} := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hg : Measurable (fun x : ℝ => ENNReal.ofReal (|x| ^ p)) := by fun_prop
  rw [lintegral_signedPoint_eq_diagonal hμ _ (hg.indicator hm)]
  · have hind (x : ℝ) :
        {x : ℝ | ε < |x|}.indicator (fun x => ENNReal.ofReal (|x| ^ p)) x *
          ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x) =
        {x : ℝ | ε < |x|}.indicator
          (fun x => ENNReal.ofReal (|x| ^ p) * ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) x :=
        (Set.indicator_mul_left {x : ℝ | ε < |x|}
          (fun x => ENNReal.ofReal (|x| ^ p))
          (fun x => ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) (i := x)).symm
    simp_rw [hind]
    rw [lintegral_indicator hm, Measure.restrict_restrict hm]
    have he : {x : ℝ | ε < |x|} ∩ ISDE.huaPickrellPointSpace = {x : ℝ | ε < |x|} := by
      apply inter_eq_left.mpr
      intro x hx
      change x ≠ 0
      intro hz
      simp [hz] at hx
      linarith
    rw [he]
    congr 1
    funext x
    exact (ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg x) _)).symm
  · simp only [Set.indicator_of_notMem (show (0 : ℝ) ∉ {x : ℝ | ε < |x|} by simpa using hε.le)]

/-- The nonnegative sum of squared points in the central window. -/
def signedSmallSquare (ε : ℝ) (ω : Omega) : ℝ≥0∞ :=
  ∑' i : ℕ ⊕ ℕ, (Icc (-ε) ε).indicator (fun x : ℝ => ENNReal.ofReal (x ^ 2))
    (ISDE.huaPickrellSignedPoint ω i)

/-- The nonnegative power sum outside a positive window. -/
def signedLargePower (p ε : ℝ) (ω : Omega) : ℝ≥0∞ :=
  ∑' i : ℕ ⊕ ℕ, {x : ℝ | ε < |x|}.indicator (fun x => ENNReal.ofReal (|x| ^ p))
    (ISDE.huaPickrellSignedPoint ω i)

theorem measurable_signedSmallSquare (ε : ℝ) : Measurable (signedSmallSquare ε) := by
  apply Measurable.tsum
  intro i
  exact (((measurable_id.pow_const 2).ennreal_ofReal).indicator measurableSet_Icc).comp
    (ISDE.measurable_huaPickrellSignedPoint i)

theorem measurable_signedLargePower (p ε : ℝ) : Measurable (signedLargePower p ε) := by
  have hg : Measurable (fun x : ℝ => ENNReal.ofReal (|x| ^ p)) := by fun_prop
  apply Measurable.tsum
  intro i
  exact (hg.indicator (isOpen_lt continuous_const continuous_abs).measurableSet).comp
    (ISDE.measurable_huaPickrellSignedPoint i)

theorem lintegral_signedSmallSquare_lt_top {s : ℝ} {μ : Measure Omega}
    (hμ : ISDE.IsHuaPickrellDeterminantal s μ) (ε : ℝ)
    (hsmall : (∫⁻ x in Icc (-ε) ε,
      ENNReal.ofReal (x ^ 2 * ISDE.huaPickrellBesselKernel s x x)) < ∞) :
    (∫⁻ ω, signedSmallSquare ε ω ∂μ) < ∞ := by
  unfold signedSmallSquare
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) := by fun_prop
  rw [lintegral_signedPoint_eq_diagonal hμ
    ((Icc (-ε) ε).indicator (fun x : ℝ => ENNReal.ofReal (x ^ 2)))
    (hm.indicator measurableSet_Icc) (by simp [Set.indicator])]
  have he (x : ℝ) :
      (Icc (-ε) ε).indicator (fun x : ℝ => ENNReal.ofReal (x ^ 2)) x *
        ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x) =
      (Icc (-ε) ε).indicator
        (fun x : ℝ => ENNReal.ofReal (x ^ 2 * ISDE.huaPickrellBesselKernel s x x)) x := by
    rw [← Set.indicator_mul_left (Icc (-ε) ε)
      (fun x : ℝ => ENNReal.ofReal (x ^ 2))
      (fun x : ℝ => ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x))]
    congr 1
    funext y
    exact (ENNReal.ofReal_mul (sq_nonneg y)).symm
  simp_rw [he]
  exact lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl)
    (by rwa [lintegral_indicator measurableSet_Icc])

theorem lintegral_signedLargePower_lt_top {s : ℝ} {μ : Measure Omega}
    (hμ : ISDE.IsHuaPickrellDeterminantal s μ) (p ε : ℝ)
    (hs : -(1 / 2 : ℝ) < s) (hp : 0 ≤ p) (hps : p < 2 * s + 1) (hε : 0 < ε) :
    (∫⁻ ω, signedLargePower p ε ω ∂μ) < ∞ := by
  unfold signedLargePower
  rw [lintegral_large_signedPoint_rpow_eq_diagonal hμ p ε hε]
  exact lintegral_absRpow_huaPickrellBesselKernel_cutoff_lt_top s p ε hs hp hps hε

/-- Equation (19), for nonnegative extended real summands. The endpoint
`r = 1` is included. -/
theorem ennreal_rpow_tsum_le {ι : Type*} (a : ι → ℝ≥0∞) {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) : (∑' i, a i) ^ r ≤ ∑' i, (a i) ^ r := by
  classical
  have hfin (S : Finset ι) : (∑ i ∈ S, a i) ^ r ≤ ∑ i ∈ S, (a i) ^ r := by
    induction S using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hr]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hr.le hr₁).trans (add_le_add_right ih _)
  rw [ENNReal.tsum_eq_iSup_sum]
  change (ENNReal.orderIsoRpow r hr) (⨆ S : Finset ι, ∑ i ∈ S, a i) ≤ _
  rw [OrderIso.map_iSup]
  apply iSup_le
  intro S
  exact (hfin S).trans (ENNReal.sum_le_tsum S)

/-- With no Gaussian remainder, the variance parameter is the sum of its
small and large point contributions. -/
theorem ofReal_delta_eq_signedSmallSquare_add_large (ω : Omega) (hγ : ω.gamma2 = 0)
    (ε : ℝ) : ENNReal.ofReal ω.delta = signedSmallSquare ε ω + signedLargePower 2 ε ω := by
  have hsum : ENNReal.ofReal ω.delta =
      ∑' i : ℕ ⊕ ℕ, ENNReal.ofReal ((ISDE.huaPickrellSignedPoint ω i) ^ 2) := by
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    simp only [ISDE.huaPickrellSignedPoint, Sum.elim_inl, Sum.elim_inr, neg_sq]
    rw [Omega.delta, hγ, zero_add,
      ENNReal.ofReal_add (tsum_nonneg (fun _ => sq_nonneg _)) (tsum_nonneg (fun _ => sq_nonneg _)),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ω.plus_sq_summable,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ω.minus_sq_summable]
  rw [hsum]
  unfold signedSmallSquare signedLargePower
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro i
  let x := ISDE.huaPickrellSignedPoint ω i
  change ENNReal.ofReal (x ^ 2) =
    (Icc (-ε) ε).indicator (fun x : ℝ => ENNReal.ofReal (x ^ 2)) x +
    {x : ℝ | ε < |x|}.indicator (fun x => ENNReal.ofReal (|x| ^ (2 : ℝ))) x
  by_cases hx : |x| ≤ ε
  · rw [Set.indicator_of_mem (s := Icc (-ε) ε) (a := x) (abs_le.mp hx),
      Set.indicator_of_notMem (s := {x : ℝ | ε < |x|}) (a := x) (not_lt.mpr hx), add_zero]
  · rw [Set.indicator_of_notMem (s := Icc (-ε) ε) (a := x) (fun h => hx (abs_le.mpr h)),
      Set.indicator_of_mem (s := {x : ℝ | ε < |x|}) (a := x) (lt_of_not_ge hx), zero_add, Real.rpow_two, sq_abs]

private theorem signedLargePower_two_rpow_le (ω : Omega) (ε : ℝ) {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) :
    (signedLargePower 2 ε ω) ^ r ≤ signedLargePower (2 * r) ε ω := by
  apply (ennreal_rpow_tsum_le _ hr hr₁).trans
  apply ENNReal.tsum_le_tsum
  intro i
  let x := ISDE.huaPickrellSignedPoint ω i
  change ({x : ℝ | ε < |x|}.indicator (fun x => ENNReal.ofReal (|x| ^ (2 : ℝ))) x) ^ r ≤
    {x : ℝ | ε < |x|}.indicator (fun x => ENNReal.ofReal (|x| ^ (2 * r))) x
  by_cases hx : ε < |x|
  · rw [Set.indicator_of_mem (s := {x : ℝ | ε < |x|}) (a := x) hx,
      Set.indicator_of_mem (s := {x : ℝ | ε < |x|}) (a := x) hx,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg x) 2) hr.le,
      ← Real.rpow_mul (abs_nonneg x)]
  · rw [Set.indicator_of_notMem (s := {x : ℝ | ε < |x|}) (a := x) hx,
      Set.indicator_of_notMem (s := {x : ℝ | ε < |x|}) (a := x) hx,
      ENNReal.zero_rpow_of_pos hr]

private theorem ennreal_rpow_le_one_add (a : ℝ≥0∞) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    a ^ r ≤ 1 + a := by
  by_cases ha : a ≤ 1
  · exact (ENNReal.rpow_le_one ha hr.le).trans le_self_add
  · have ha' : 1 ≤ a := le_of_not_ge ha
    have h := ENNReal.rpow_le_rpow_of_exponent_le ha' hr₁
    rw [ENNReal.rpow_one] at h
    exact h.trans le_add_self

/-- The variance moment bound used after (18), obtained from the first
correlation identity and the small/large point split in (19). -/
theorem integrable_delta_rpow_of_determinantal {s r : ℝ} {μ : Measure Omega}
    [IsProbabilityMeasure μ] (hs : -(1 / 2 : ℝ) < s) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hrs : 2 * r < 2 * s + 1) (hμ : ISDE.IsHuaPickrellDeterminantal s μ)
    (hγ : ∀ᵐ ω ∂μ, ω.gamma2 = 0) : Integrable (fun ω => ω.delta ^ r) μ := by
  obtain ⟨ε, hε, hsmall⟩ :=
    ISDE.exists_pos_lintegral_sq_huaPickrellBesselKernel_diagonal_lt_top s (by linarith)
  have hA := lintegral_signedSmallSquare_lt_top hμ ε hsmall
  have hC := lintegral_signedLargePower_lt_top hμ (2 * r) ε hs (by positivity) hrs hε
  have hbound : ∀ᵐ ω ∂μ, ENNReal.ofReal (ω.delta ^ r) ≤
      1 + signedSmallSquare ε ω + signedLargePower (2 * r) ε ω := by
    filter_upwards [hγ] with ω hω
    have hδ : 0 ≤ ω.delta := by
      unfold Omega.delta
      exact add_nonneg (add_nonneg ω.gamma2_nonneg (tsum_nonneg fun _ => sq_nonneg _))
        (tsum_nonneg fun _ => sq_nonneg _)
    rw [← ENNReal.ofReal_rpow_of_nonneg hδ hr.le,
      ofReal_delta_eq_signedSmallSquare_add_large ω hω ε]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hr.le hr₁).trans
      (add_le_add (ennreal_rpow_le_one_add _ hr hr₁) (signedLargePower_two_rpow_le ω ε hr hr₁))
  have hm : AEStronglyMeasurable (fun ω : Omega => ω.delta ^ r) μ := by
    exact ((Real.continuous_rpow_const hr.le).comp continuous_delta).measurable.aestronglyMeasurable
  refine ⟨hm, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω =>
    Real.rpow_nonneg (by
      unfold Omega.delta
      exact add_nonneg (add_nonneg ω.gamma2_nonneg (tsum_nonneg fun _ => sq_nonneg _))
        (tsum_nonneg fun _ => sq_nonneg _)) r)).mpr ?_⟩
  apply lt_of_le_of_lt (lintegral_mono_ae hbound)
  have hma : Measurable (fun ω : Omega => 1 + signedSmallSquare ε ω) :=
    measurable_const.add (measurable_signedSmallSquare ε)
  rw [lintegral_add_left hma,
    lintegral_add_left (measurable_const : Measurable (fun _ : Omega => (1 : ℝ≥0∞))), lintegral_const]
  simp only [measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hA⟩, hC⟩

end
end JointMoments
