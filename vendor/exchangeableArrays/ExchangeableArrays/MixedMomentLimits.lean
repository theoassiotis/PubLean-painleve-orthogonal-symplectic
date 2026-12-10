module

public import ExchangeableArrays.UStatisticLimits
public import Mathlib.Analysis.MeanInequalities

/-! Young domination and uniform integrability for mixed absolute moments. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace ExchangeableArrays

noncomputable section

/-- The powers associated with an Lᵖ uniformly integrable family are uniformly
integrable in L¹. -/
theorem unifIntegrable_norm_rpow {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℝ} (hq : 0 < q) {f : ι → Ω → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hui : UnifIntegrable f (ENNReal.ofReal q) μ) :
    UnifIntegrable (fun i ω => ‖f i ω‖ ^ q) 1 μ := by
  apply unifIntegrable_iff.mpr
  intro ε hε
  have he : 0 < ε ^ q⁻¹ := ENNReal.rpow_pos_of_nonneg hε (inv_nonneg.mpr hq.le)
  obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff.mp hui _ he
  refine ⟨δ, hδ, fun i s hs => ?_⟩
  rw [eLpNorm_norm_rpow _ ((hf i).restrict) hq, one_mul]
  calc
    _ ≤ (ε ^ q⁻¹) ^ q := ENNReal.rpow_le_rpow (hbound i s hs) hq.le
    _ = ε := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]

private theorem unifIntegrable_finsetSum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → ℕ → Ω → ℝ)
    (hf : ∀ i ∈ s, UnifIntegrable (f i) 1 μ) :
    UnifIntegrable (fun N ω => ∑ i ∈ s, f i N ω) 1 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (unifIntegrable_const (μ := μ) (ι := ℕ) le_rfl ENNReal.one_ne_top
      (MemLp.zero' : MemLp (fun _ : Ω => (0 : ℝ)) 1 μ))
  | @insert i s hi ih =>
    have h := (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))) le_rfl
    exact h.ae_eq (fun N => ae_of_all _ (fun ω => by
      simp only [Pi.add_apply, Finset.sum_insert hi]))

/-- Young's inequality gives a finite sum dominating the mixed product. -/
theorem mixedAbsProduct_le_sum_nonneg {l : ℕ} (hl : 0 < l) (r : Fin l → ℝ)
    (hr : ∀ j, 0 ≤ r j) {q : ℝ} (hq : (∑ j, r j) ≤ q) (x : Fin l → ℝ) :
    (∏ j, |x j| ^ r j) ≤ ∑ j, (1 + |x j| ^ q) := by
  let R := ∑ j, r j
  have hR0 : 0 ≤ R := Finset.sum_nonneg (fun j _ => hr j)
  by_cases hRz : R = 0
  · have hz (j : Fin l) : r j = 0 := le_antisymm
      ((Finset.single_le_sum (fun i _ => hr i) (Finset.mem_univ j)).trans_eq hRz) (hr j)
    simp only [hz, Real.rpow_zero, Finset.prod_const_one]
    exact (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg (x ⟨0, hl⟩)) _)).trans
      (Finset.single_le_sum (fun i _ => add_nonneg zero_le_one
        (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ (⟨0, hl⟩ : Fin l)))
  have hR : 0 < R := hR0.lt_of_ne' hRz
  have hsum : ∑ j, r j / R = 1 := by rw [← Finset.sum_div]; exact div_self hR.ne'
  have hw (j : Fin l) : 0 ≤ r j / R := div_nonneg (hr j) hR.le
  have hw1 (j : Fin l) : r j / R ≤ 1 := by
    apply (div_le_one hR).mpr
    exact Finset.single_le_sum (fun i _ => hr i) (Finset.mem_univ j)
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun j => r j / R) (fun j => |x j| ^ R) (fun j _ => hw j) hsum
    (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
  have heq (j : Fin l) : (|x j| ^ R) ^ (r j / R) = |x j| ^ r j := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  simp only [heq] at ham
  apply ham.trans
  apply Finset.sum_le_sum
  intro j _
  have hpow : |x j| ^ R ≤ 1 + |x j| ^ q := by
    by_cases hx : |x j| ≤ 1
    · exact (Real.rpow_le_one (abs_nonneg _) hx hR.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx)) hq).trans
        (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (hw1 j)).trans hpow

private theorem aestronglyMeasurable_mixedAbsProduct {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : ℕ} (r : Fin l → ℝ) (hr : ∀ j, 0 ≤ r j)
    (f : Fin l → Ω → ℝ) (hf : ∀ j, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (mixedAbsProduct r f) μ := by
  apply Finset.aestronglyMeasurable_fun_prod
  intro j _
  exact (Real.continuous_rpow_const (hr j)).comp_aestronglyMeasurable (hf j).norm

private theorem mixedAbsProduct_nonneg {Ω : Type*} {l : ℕ} (r : Fin l → ℝ)
    (f : Fin l → Ω → ℝ) (ω : Ω) : 0 ≤ mixedAbsProduct r f ω :=
  Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)

/-- Young domination gives integrability under the common moment hypothesis. -/
theorem integrable_mixedAbsProduct_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : ℕ} (hl : 0 < l)
    (r : Fin l → ℝ) (hr : ∀ j, 0 ≤ r j) {q : ℝ}
    (hq : 1 ≤ q) (hRq : (∑ j, r j) ≤ q)
    (f : Fin l → Ω → ℝ) (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) μ) :
    Integrable (mixedAbsProduct r f) μ := by
  have hpowers (j : Fin l) : Integrable (fun ω => |f j ω| ^ q) μ := by
    simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hq), Real.norm_eq_abs] using
      (hf j).integrable_norm_rpow'
  have hsum : Integrable (fun ω => ∑ j, (1 + |f j ω| ^ q)) μ :=
    integrable_finsetSum _ (fun j _ => (integrable_const 1).add (hpowers j))
  apply hsum.mono' (aestronglyMeasurable_mixedAbsProduct r hr f
    (fun j => (hf j).aestronglyMeasurable))
  exact ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mixedAbsProduct_nonneg r f ω)]
    exact mixedAbsProduct_le_sum_nonneg hl r hr hRq (fun j => f j ω))

/-- Mixed absolute products converge in integral under common Lᵖ convergence.
The finite sum supplied by Young's inequality transfers uniform integrability. -/
theorem tendsto_integral_mixedAbsProduct_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : ℕ} (hl : 0 < l)
    (r : Fin l → ℝ) (hr : ∀ j, 0 ≤ r j) {q : ℝ}
    (hq : 1 ≤ q) (hRq : (∑ j, r j) ≤ q)
    (f : Fin l → ℕ → Ω → ℝ) (g : Fin l → Ω → ℝ)
    (hf : ∀ j, TendstoLp μ q (f j) (g j))
    (hae : ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun N => f j N ω) atTop (𝓝 (g j ω))) :
    Tendsto (fun N => ∫ ω, mixedAbsProduct r (fun j => f j N) ω ∂μ) atTop
      (𝓝 (∫ ω, mixedAbsProduct r g ω ∂μ)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hpowUI (j : Fin l) : UnifIntegrable (fun N ω => |f j N ω| ^ q) 1 μ := by
    have hUI := unifIntegrable_of_tendsto_Lp hq' ENNReal.ofReal_ne_top
      (hf j).1 (hf j).2.1 (hf j).2.2
    simpa only [Real.norm_eq_abs] using unifIntegrable_norm_rpow μ hq0
      (fun N => ((hf j).1 N).aestronglyMeasurable) hUI
  have hsumUI : UnifIntegrable (fun N ω => ∑ j, (1 + |f j N ω| ^ q)) 1 μ := by
    apply unifIntegrable_finsetSum μ Finset.univ
    intro j _
    have h := (unifIntegrable_const (μ := μ) (ι := ℕ) le_rfl ENNReal.one_ne_top
      (memLp_const (1 : ℝ))).add (hpowUI j) le_rfl
    exact h.ae_eq (fun N => ae_of_all _ (fun ω => rfl))
  have hmeas (N : ℕ) : AEStronglyMeasurable (mixedAbsProduct r (fun j => f j N)) μ :=
    aestronglyMeasurable_mixedAbsProduct r hr _
      (fun j => ((hf j).1 N).aestronglyMeasurable)
  have hUI : UnifIntegrable (fun N => mixedAbsProduct r (fun j => f j N)) 1 μ := by
    apply hsumUI.ae_mono hmeas
    intro N
    exact ae_of_all _ (fun ω => by
      apply enorm_le_iff_norm_le.mpr
      rw [Real.norm_eq_abs, abs_of_nonneg (mixedAbsProduct_nonneg r _ ω),
        Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun j _ =>
          add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)))]
      exact mixedAbsProduct_le_sum_nonneg hl r hr hRq (fun j => f j N ω))
  have hg := integrable_mixedAbsProduct_nonneg hl r hr hq hRq g (fun j => (hf j).2.1)
  have hAE : ∀ᵐ ω ∂μ, Tendsto (fun N => mixedAbsProduct r (fun j => f j N) ω)
      atTop (𝓝 (mixedAbsProduct r g ω)) := by
    filter_upwards [ae_all_iff.mpr hae] with ω hω
    exact tendsto_finsetProd _ (fun j _ => (hω j).abs.rpow_const (Or.inr (hr j)))
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hmeas
    (memLp_one_iff_integrable.mpr hg) hUI hAE
  exact tendsto_integral_of_L1' (mixedAbsProduct r g) (Eventually.of_forall (fun N =>
    integrable_mixedAbsProduct_nonneg hl r hr hq hRq _ (fun j => (hf j).1 N))) hL1

/-- The positive-exponent version of Young domination. -/
theorem mixedAbsProduct_le_sum {l : ℕ} (hl : 0 < l) (r : Fin l → ℝ)
    (hr : ∀ j, 0 < r j) {q : ℝ} (hq : (∑ j, r j) ≤ q) (x : Fin l → ℝ) :
    (∏ j, |x j| ^ r j) ≤ ∑ j, (1 + |x j| ^ q) :=
  mixedAbsProduct_le_sum_nonneg hl r (fun j => (hr j).le) hq x

/-- The positive-exponent integrability API. -/
theorem integrable_mixedAbsProduct {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : ℕ} (hl : 0 < l)
    (r : Fin l → ℝ) (hr : ∀ j, 0 < r j) {q : ℝ}
    (hq : 1 ≤ q) (hRq : (∑ j, r j) ≤ q)
    (f : Fin l → Ω → ℝ) (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) μ) :
    Integrable (mixedAbsProduct r f) μ :=
  integrable_mixedAbsProduct_nonneg hl r (fun j => (hr j).le) hq hRq f hf

/-- The positive-exponent mixed convergence API. -/
theorem tendsto_integral_mixedAbsProduct {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : ℕ} (hl : 0 < l)
    (r : Fin l → ℝ) (hr : ∀ j, 0 < r j) {q : ℝ}
    (hq : 1 ≤ q) (hRq : (∑ j, r j) ≤ q)
    (f : Fin l → ℕ → Ω → ℝ) (g : Fin l → Ω → ℝ)
    (hf : ∀ j, TendstoLp μ q (f j) (g j))
    (hae : ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun N => f j N ω) atTop (𝓝 (g j ω))) :
    Tendsto (fun N => ∫ ω, mixedAbsProduct r (fun j => f j N) ω ∂μ) atTop
      (𝓝 (∫ ω, mixedAbsProduct r g ω ∂μ)) :=
  tendsto_integral_mixedAbsProduct_nonneg hl r (fun j => (hr j).le) hq hRq f g hf hae

/-- Proposition 2.8 with the common moment exponent max(1, ∑ r). -/
theorem proposition2_8 : Proposition2_8 := by
  intro k l μ _ hμ J r hr hJ
  by_cases hl : l = 0
  · subst l
    simp only [mixedAbsProduct, Fin.prod_univ_zero]
    exact ⟨fun _ => integrable_const 1, integrable_const 1, tendsto_const_nhds⟩
  · have hl' : 0 < l := Nat.pos_of_ne_zero hl
    let q := max 1 (∑ j, r j)
    have hq : 1 ≤ q := le_max_left _ _
    have hRq : (∑ j, r j) ≤ q := le_max_right _ _
    have hq' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
    have hLp (j : Fin l) := tendstoLp_uStatistic hμ (J j) hq (hJ j)
    refine ⟨fun N => integrable_mixedAbsProduct hl' r hr hq hRq _
      (fun j => memLp_uStatistic hμ (J j) (hJ j) N),
      integrable_mixedAbsProduct hl' r hr hq hRq _ (fun j => (hJ j).condExp hq'), ?_⟩
    exact tendsto_integral_mixedAbsProduct hl' r hr hq hRq _ _ hLp
      (fun j => ae_tendsto_uStatistic hμ (J j) ((hJ j).integrable hq'))

end
end ExchangeableArrays
