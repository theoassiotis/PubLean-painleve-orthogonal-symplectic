import JointMoments.MarkedFredholmSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! Removing the artificial upper cutoff from the signed marked product.
Exterior void marks have unbounded support, but have finite diagonal mass.
The exterior point statistic and the determinant coefficients use the same
approximating bounded annuli. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace JointMoments
noncomputable section

set_option maxHeartbeats 1000000 in
/-- The actual signed Hua–Pickrell Fredholm series for bounded marks that
vanish near the puncture and have weighted diagonal integral below one. -/
theorem IsHuaPickrellPointLaw.integral_exterior_realMarkedProduct {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ)
    (hM : ∀ x, |q x| ≤ M) (hsupp : ∀ x, ¬ ε < |x| → q x = 0)
    (hI : Integrable (fun x : ℝ => |q x| * huaPickrellKernel s x x))
    (hsmall : (∫ x : ℝ, |q x| * huaPickrellKernel s x x) < 1) :
    (∫ C : Configuration, C.realMarkedProduct ε hε q ∂μ.toMeasure) =
      ∑' k, annularFredholmTerm (fun z => huaPickrellKernel s z.1 z.2) q k := by
  let K : ℝ × ℝ → ℝ := fun z => huaPickrellKernel s z.1 z.2
  let D : ℝ → ℝ := fun x => |q x| * huaPickrellKernel s x x
  let I : ℝ := ∫ x, D x
  have hD₀ (x : ℝ) : 0 ≤ D x := by
    by_cases hx : x = 0
    · subst x
      simp [D, huaPickrellKernel_zero_left]
    · exact mul_nonneg (abs_nonneg _) (huaPickrellKernel_diagonal_nonneg s hs hx)
  have hDdiag (x : ℝ) : 0 ≤ huaPickrellKernel s x x := by
    by_cases hx : x = 0
    · subst x; simp [huaPickrellKernel_zero_left]
    · exact huaPickrellKernel_diagonal_nonneg s hs hx
  have hI₀ : 0 ≤ I := integral_nonneg hD₀
  have hA_lt (x : ℝ) : ∀ᶠ n : ℕ in atTop, |x| < (n : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    filter_upwards [eventually_ge_atTop N] with n hn
    linarith [Nat.cast_le (α := ℝ).mpr hn]
  let A (n : ℕ) := {x : ℝ | |x| < (n : ℝ) + 1}
  let qn (n : ℕ) := (A n).indicator q
  have hA (n : ℕ) : MeasurableSet (A n) := (isOpen_lt continuous_abs continuous_const).measurableSet
  have hqm (n : ℕ) : Measurable (qn n) := hq.indicator (hA n)
  have hqa (n : ℕ) (x : ℝ) : |qn n x| ≤ |q x| := by
    by_cases hx : x ∈ A n <;> simp [qn, hx, abs_nonneg]
  have hqs (n : ℕ) (x : ℝ) (hx : ¬ (ε < |x| ∧ |x| < (n : ℝ) + 1)) : qn n x = 0 := by
    by_cases h : x ∈ A n
    · exact (indicator_of_mem h _).trans (hsupp x (fun h' => hx ⟨h', h⟩))
    · exact indicator_of_notMem h _
  have hqn0 (n : ℕ) : qn n 0 = 0 := hqs n 0 (by simp [not_lt.mpr hε.le])
  have hq0 : q 0 = 0 := hsupp 0 (by simp [not_lt.mpr hε.le])
  have hDn (n : ℕ) (x : ℝ) : |qn n x| * huaPickrellKernel s x x ≤ D x :=
    mul_le_mul_of_nonneg_right (hqa n x) (hDdiag x)
  have hIn (n : ℕ) : Integrable (fun x => |qn n x| * huaPickrellKernel s x x) := by
    refine hI.mono' (((continuous_abs.measurable.comp (hqm n)).mul
      ((measurable_huaPickrellKernel s).comp (measurable_id.prodMk measurable_id))).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hDdiag x))]
      exact hDn n x
  have hin (n : ℕ) : (∫ x, |qn n x| * huaPickrellKernel s x x) ≤ I :=
    integral_mono (hIn n) hI (hDn n)
  have hEventually (C : Configuration) :
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ C.tail ε hε, qn n x = q x := by
    apply (C.tail ε hε).eventually_all.mpr
    intro x _
    exact (hA_lt x).mono fun n hn => indicator_of_mem (show x ∈ A n from hn) _
  have hEq (n : ℕ) : (∫ C : Configuration, C.realMarkedProduct ε hε (qn n) ∂μ.toMeasure) =
      ∑' k, annularFredholmTerm K (qn n) k :=
    hμ.integral_realMarkedProduct_of_diagonal_lt_one hs ε (n + 1) hε _ (hqm n) M
      (fun x => (hqa n x).trans (hM x)) (hqs n) (hIn n) ((hin n).trans_lt hsmall)
  let B (n : ℕ) (C : Configuration) := C.markedProduct ε hε (fun x => |qn n x|)
  let b (C : Configuration) := C.markedProduct ε hε (fun x => |q x|)
  have hBm (n : ℕ) : Measurable (B n) := by
    simp_rw [B, Configuration.markedProduct_eq_tsum_factorial _ ε hε _ (fun x => abs_nonneg (qn n x))]
    exact Measurable.tsum fun k => measurable_const.mul
      (Configuration.measurable_factorialStatistic k ε (n + 1) hε _
        (measurable_productTest (continuous_abs.measurable.comp (hqm n)) k)
        (support_productTest (fun x hx => by simp [hqs n x hx]) k)).ennreal_ofReal
  have hBC (C : Configuration) : Tendsto (fun n => B n C) atTop (𝓝 (b C)) := by
    apply tendsto_nhds_of_eventually_eq
    exact (hEventually C).mono fun n hn => Finset.prod_congr rfl fun x hx => by simp [hn x hx]
  have hb : (∫⁻ C, b C ∂μ.toMeasure) ≤ (1 - ENNReal.ofReal I)⁻¹ := by
    calc
      _ = ∫⁻ C, liminf (fun n : ℕ => B n C) atTop ∂μ.toMeasure :=
        lintegral_congr fun C => (hBC C).liminf_eq.symm
      _ ≤ liminf (fun n : ℕ => ∫⁻ C, B n C ∂μ.toMeasure) atTop := lintegral_liminf_le hBm
      _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall fun n : ℕ =>
        (hμ.lintegral_markedProduct_abs_le hs ε (n + 1) hε _ (hqm n) M
          (fun x => (hqa n x).trans (hM x)) (hqs n) (hIn n)).trans
            (ENNReal.inv_le_inv.mpr (tsub_le_tsub_left (ENNReal.ofReal_mono (hin n)) _))).frequently
  have hbtop : (∫⁻ C, b C ∂μ.toMeasure) < ∞ := hb.trans_lt (ENNReal.inv_lt_top.mpr
    (tsub_pos_of_lt (by simpa only [I, D, ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hsmall)))
  have hbf (C : Configuration) : b C = ENNReal.ofReal (C.realMarkedProduct ε hε (fun x => |q x|)) := by
    change C.markedProduct ε hε (fun x => |q x|) = _
    rw [Configuration.markedProduct, Configuration.realMarkedProduct,
      ENNReal.ofReal_prod_of_nonneg (fun x _ => by positivity)]
    exact Finset.prod_congr rfl fun x _ => by
      rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  have hbb := stronglyMeasurable_of_tendsto atTop (fun n => (hBm n).stronglyMeasurable)
    (tendsto_pi_nhds.mpr hBC)
  let G : Configuration → ℝ := fun C => C.realMarkedProduct ε hε (fun x => |q x|)
  have hG₀ (C : Configuration) : 0 ≤ G C := Finset.prod_nonneg fun _ _ => by positivity
  have hGm : AEStronglyMeasurable G μ.toMeasure := by
    have he : G = fun C => (b C).toReal := funext fun C => by
      rw [hbf, ENNReal.toReal_ofReal (hG₀ C)]
    rw [he]
    exact (ENNReal.measurable_toReal.comp hbb.measurable).aestronglyMeasurable
  have hGi : Integrable G μ.toMeasure := (lintegral_ofReal_ne_top_iff_integrable hGm
    (Eventually.of_forall hG₀)).mp (by simpa only [G, ← hbf] using hbtop.ne)
  have hFnm (n : ℕ) : AEStronglyMeasurable (fun C : Configuration => C.realMarkedProduct ε hε (qn n)) μ.toMeasure := by
    simp_rw [Configuration.realMarkedProduct_eq_tsum_factorial]
    exact (Measurable.tsum fun k => measurable_const.mul
      (Configuration.measurable_factorialStatistic k ε (n + 1) hε _
        (measurable_productTest (hqm n) k) (support_productTest (hqs n) k))).aestronglyMeasurable
  have hLimL : Tendsto (fun n => ∫ C : Configuration, C.realMarkedProduct ε hε (qn n) ∂μ.toMeasure)
      atTop (𝓝 (∫ C : Configuration, C.realMarkedProduct ε hε q ∂μ.toMeasure)) := by
    apply tendsto_integral_of_dominated_convergence G hFnm hGi
    · intro n
      exact Eventually.of_forall fun C => by
        rw [Real.norm_eq_abs, Configuration.realMarkedProduct, Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun x _ =>
          (abs_add_le _ _).trans (by simpa only [abs_one] using add_le_add_right (hqa n x) 1))
    · exact Eventually.of_forall fun C => tendsto_nhds_of_eventually_eq
        ((hEventually C).mono fun n hn => Finset.prod_congr rfl fun x hx => by simp [hn x hx])
  have hRank : ∀ k : ℕ, Tendsto (fun n => annularFredholmTerm K (qn n) k) atTop
        (𝓝 (annularFredholmTerm K q k)) ∧ ∀ n, ‖annularFredholmTerm K (qn n) k‖ ≤ I ^ k := by
    intro k
    cases k with
    | zero => simp [annularFredholmTerm]
    | succ k =>
      let W (z : Row (k + 1)) := ((k + 1).factorial : ℝ) * ∏ i, D (z i)
      let F (f : ℝ → ℝ) (z : Row (k + 1)) := (∏ i, f (z i)) * (Matrix.of fun i j => K (z i, z j)).det
      have hWi : Integrable W := by
        have hp : Integrable (fun z : Row (k + 1) => ∏ i, D (z i)) := by
          rw [volume_pi]
          exact Integrable.fintype_prod (fun _ => hI)
        exact hp.const_mul _
      have hW (n : ℕ) (z : Row (k + 1)) : ‖F (qn n) z‖ ≤ W z := by
        rw [Real.norm_eq_abs]
        refine (abs_markedHuaPickrellIntegrand_le s hs _ (hqn0 n) z).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun i _ => mul_nonneg (abs_nonneg _) (hDdiag (z i)))
            (fun i _ => hDn n (z i))) (by positivity)
      have hFm (n : ℕ) : Measurable (F (qn n)) := measurable_markedHuaPickrellIntegrand s (hqm n) _
      refine ⟨?_, fun n => ?_⟩
      · apply Tendsto.const_mul
        apply tendsto_integral_of_dominated_convergence W (fun n => (hFm n).aestronglyMeasurable)
          hWi (fun n => Eventually.of_forall (hW n))
        refine Eventually.of_forall fun z => tendsto_nhds_of_eventually_eq ?_
        have ht := (Finset.univ : Finset (Fin (k + 1))).eventually_all.mpr
          (fun i _ => hA_lt (z i))
        exact ht.mono fun n hn => congrArg (· * (Matrix.of fun i j => K (z i, z j)).det)
          (Finset.prod_congr rfl fun i hi => indicator_of_mem (show z i ∈ A n from hn i hi) _)
      · change ‖((k + 1).factorial : ℝ)⁻¹ * ∫ z, F (qn n) z‖ ≤ I ^ (k + 1)
        rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((k + 1).factorial : ℝ)⁻¹)]
        have hInt := integral_mono (hWi.mono' (hFm n).aestronglyMeasurable
          (Eventually.of_forall (hW n))).norm hWi (hW n)
        refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hInt) (by positivity)).trans_eq ?_
        rw [show (∫ z, W z) = ((k + 1).factorial : ℝ) * I ^ (k + 1) by
          simp only [W, integral_const_mul, integral_fintype_prod_volume_eq_pow, Fintype.card_fin, I],
          ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hLimR := tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_norm_lt_one (by simpa [Real.norm_of_nonneg hI₀] using hsmall))
    (fun k => (hRank k).1) (Eventually.of_forall fun n k => (hRank k).2 n)
  exact tendsto_nhds_unique hLimL (hLimR.congr (fun n => (hEq n).symm))

/-- In the exterior, the mark `-1` kills configurations with a particle
there. On the interior it leaves the desired test mark. -/
def exteriorVoidMark (R : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if R < |x| then -1 else q x

theorem Configuration.realMarkedProduct_exteriorVoidMark (C : Configuration)
    (ε R : ℝ) (hε : 0 < ε) (hεR : ε ≤ R) (q : ℝ → ℝ) :
    C.realMarkedProduct ε hε (exteriorVoidMark R q) =
      (Configuration.exteriorVoid R).indicator (fun C => C.realMarkedProduct ε hε q) C := by
  classical
  by_cases hC : C ∈ Configuration.exteriorVoid R
  · rw [indicator_of_mem hC, Configuration.realMarkedProduct, Configuration.realMarkedProduct]
    apply Finset.prod_congr rfl
    intro x hx
    have hp := (C.finite_tail ε hε).mem_toFinset.mp hx
    rw [exteriorVoidMark, ite_eq_right (not_lt_of_ge (hC x hp.1))]
  · rw [indicator_of_notMem hC]
    change ¬ (∀ x ∈ C.points, |x| ≤ R) at hC
    push Not at hC
    obtain ⟨x, hx, hRx⟩ := hC
    apply Finset.prod_eq_zero ((C.finite_tail ε hε).mem_toFinset.mpr ⟨hx, hεR.trans_lt hRx⟩)
    simp [exteriorVoidMark, hRx]

/-- The integral Fredholm series for the joint event and the interior
marked statistic. This is the numerator in Bufetov's conditioning identity. -/
theorem IsHuaPickrellPointLaw.exteriorVoid_integral_eq_fredholmSeries {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (ε R : ℝ) (hε : 0 < ε) (hεR : ε ≤ R) (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ)
    (hM : ∀ x, |q x| ≤ M) (hsupp : ∀ x, ¬ ε < |x| → q x = 0)
    (hI : Integrable (fun x : ℝ => |exteriorVoidMark R q x| * huaPickrellKernel s x x))
    (hsmall : (∫ x : ℝ, |exteriorVoidMark R q x| * huaPickrellKernel s x x) < 1) :
    (∫ C in Configuration.exteriorVoid R, C.realMarkedProduct ε hε q ∂μ.toMeasure) =
      ∑' k, annularFredholmTerm (fun z => huaPickrellKernel s z.1 z.2) (exteriorVoidMark R q) k := by
  have hm : Measurable (exteriorVoidMark R q) := by
    have he : exteriorVoidMark R q = {x : ℝ | R < |x|}.piecewise (fun _ => (-1 : ℝ)) q := by
      funext x
      by_cases hx : R < |x| <;> simp [exteriorVoidMark, Set.piecewise, hx]
    rw [he]
    exact measurable_const.piecewise (isOpen_lt continuous_const continuous_abs).measurableSet hq
  have hb (x : ℝ) : |exteriorVoidMark R q x| ≤ max 1 M := by
    by_cases hx : R < |x|
    · simp [exteriorVoidMark, hx]
    · simpa [exteriorVoidMark, hx] using ((hM x).trans (le_max_right 1 M))
  have hS (x : ℝ) (hx : ¬ ε < |x|) : exteriorVoidMark R q x = 0 := by
    rw [exteriorVoidMark, ite_eq_right (fun h => hx (hεR.trans_lt h)), hsupp x hx]
  rw [← integral_indicator (Configuration.measurableSet_exteriorVoid (hε.trans_le hεR))]
  simp_rw [← Configuration.realMarkedProduct_exteriorVoidMark _ ε R hε hεR q]
  exact hμ.integral_exterior_realMarkedProduct hs ε hε _ hm _ hb hS hI hsmall

end
end JointMoments
