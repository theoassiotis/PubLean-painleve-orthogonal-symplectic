import JointMoments.ISDEKernel
import ISDE.Intertwiners.HuaPickrellExplicitEquilibrium
import Mathlib.MeasureTheory.Integral.Pi

/-! A diagonal bound on the absolute factorial terms used in the
multiplicative-functional expansion of Bufetov, Proposition 2.7. The
factorial in this bound cancels the number of orders of a marked tuple. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace JointMoments
noncomputable section

theorem huaPickrellKernel_zero_left (s y : ℝ) : huaPickrellKernel s 0 y = 0 := by
  have hP : kernelP s 0 = 0 := by
    simp [kernelP, Real.zero_rpow (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  have hQ : kernelQ s 0 = 0 := by simp [kernelQ]
  unfold huaPickrellKernel
  by_cases hy : 0 = y
  · simp [hy.symm, hP, hQ]
  · simp [hy, hP, hQ]

theorem huaPickrellKernel_symm (s x y : ℝ) :
    huaPickrellKernel s x y = huaPickrellKernel s y x := by
  by_cases hxy : x = y
  · subst y; rfl
  unfold huaPickrellKernel
  rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]
  congr 1
  field_simp [sub_ne_zero.mpr hxy, sub_ne_zero.mpr (Ne.symm hxy)]
  ring

theorem measurable_huaPickrellKernel (s : ℝ) : Measurable (fun p : ℝ × ℝ => huaPickrellKernel s p.1 p.2) := by
  classical
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0}
  let f := fun p : ℝ × ℝ => huaPickrellKernel s p.1 p.2
  have hU : MeasurableSet U :=
    (isClosed_singleton.isOpen_compl.preimage continuous_fst).measurableSet.inter
      (isClosed_singleton.isOpen_compl.preimage continuous_snd).measurableSet
  have hf : ContinuousOn f U := by
    simp only [f, huaPickrellKernel_eq_isde]
    exact (ISDE.continuousOn_huaPickrellBesselKernel s).mono (fun _ hp => ⟨hp.1, hp.2⟩)
  have he : U.piecewise f (fun _ => 0) = f := by
    funext p
    by_cases hp : p ∈ U
    · exact piecewise_eq_of_mem _ _ _ hp
    · rw [piecewise_eq_of_notMem _ _ _ hp]
      change ¬ (p.1 ≠ 0 ∧ p.2 ≠ 0) at hp
      change 0 = huaPickrellKernel s p.1 p.2
      rcases not_and_or.mp hp with h | h
      · rw [not_ne_iff.mp h, huaPickrellKernel_zero_left]
      · rw [not_ne_iff.mp h, huaPickrellKernel_symm s p.1 0, huaPickrellKernel_zero_left]
  change Measurable f
  rw [← he]
  exact hf.measurable_piecewise continuous_zero.continuousOn hU

theorem huaPickrellKernel_diagonal_nonneg (s : ℝ) (hs : -(1 / 2 : ℝ) < s) {x : ℝ} (hx : x ≠ 0) :
    0 ≤ huaPickrellKernel s x x := by
  have hn := ISDE.huaPickrellCorrelation_nonneg_of_kernelLimit
    (ISDE.huaPickrellKernelLimit s (by linarith)) (y := fun _ : Fin 1 => x) (fun _ => hx)
  change 0 ≤ Matrix.det (fun _ _ : Fin 1 => ISDE.huaPickrellBesselKernel s x x) at hn
  rwa [huaPickrellKernel_eq_isde, ← Matrix.det_fin_one (fun _ _ : Fin 1 => ISDE.huaPickrellBesselKernel s x x)]

theorem huaPickrellKernel_abs_le_diagonal (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    |huaPickrellKernel s x y| ≤ Real.sqrt (huaPickrellKernel s x x) *
      Real.sqrt (huaPickrellKernel s y y) := by
  let z : Fin 2 → ℝ := ![x, y]
  have hz : ∀ i, z i ≠ 0 := by intro i; fin_cases i <;> assumption
  have h := ISDE.huaPickrellCorrelation_nonneg_of_kernelLimit
    (ISDE.huaPickrellKernelLimit s (by linarith)) hz
  change 0 ≤ (Matrix.of fun i j => ISDE.huaPickrellBesselKernel s (z i) (z j)).det at h
  simp only [Matrix.det_fin_two, Matrix.of_apply, ← huaPickrellKernel_eq_isde] at h
  change 0 ≤ huaPickrellKernel s x x * huaPickrellKernel s y y -
    huaPickrellKernel s x y * huaPickrellKernel s y x at h
  rw [huaPickrellKernel_symm s y x, ← sq] at h
  rw [← Real.sqrt_mul (huaPickrellKernel_diagonal_nonneg s hs hx)]
  exact (Real.le_sqrt (abs_nonneg _)
    (mul_nonneg (huaPickrellKernel_diagonal_nonneg s hs hx)
      (huaPickrellKernel_diagonal_nonneg s hs hy))).mpr (by simpa only [sq_abs] using sub_nonneg.mp h)

private theorem abs_det_le_factorial_prod {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (d : Fin k → ℝ) (hM : ∀ i j, |M i j| ≤ d i * d j) :
    |M.det| ≤ (k.factorial : ℝ) * ∏ i, d i ^ 2 := by
  classical
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), ∏ i, d i ^ 2 := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ i, d (σ i) * d i := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hM _ _)
        _ = ∏ i, d i ^ 2 := by
          simp only [pow_two, Finset.prod_mul_distrib, Equiv.prod_comp (σ : Fin k ≃ Fin k) d]
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- An absolute correlation bound from the one- and two-point positivity
and the determinant expansion. It holds on the full real Hua–Pickrell range. -/
theorem abs_huaPickrellDeterminant_le_factorial_diagonal (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, z i ≠ 0) :
    |(Matrix.of fun i j => huaPickrellKernel s (z i) (z j)).det| ≤
      (k.factorial : ℝ) * ∏ i, huaPickrellKernel s (z i) (z i) := by
  let d : Fin k → ℝ := fun i => Real.sqrt (huaPickrellKernel s (z i) (z i))
  have h := abs_det_le_factorial_prod (Matrix.of fun i j => huaPickrellKernel s (z i) (z j))
    d (fun i j => huaPickrellKernel_abs_le_diagonal s hs (hz i) (hz j))
  simpa only [d, Real.sq_sqrt (huaPickrellKernel_diagonal_nonneg s hs (hz _))] using h

/-- Absolute marked rank integrands are dominated by a product of one-point
diagonals. A mark at the puncture is immaterial to the process. -/
theorem abs_markedHuaPickrellIntegrand_le (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (q : ℝ → ℝ) (h0 : q 0 = 0) {k : ℕ} (z : Fin k → ℝ) :
    |(∏ i, q (z i)) * (Matrix.of fun i j => huaPickrellKernel s (z i) (z j)).det| ≤
      (k.factorial : ℝ) * ∏ i, (|q (z i)| * huaPickrellKernel s (z i) (z i)) := by
  by_cases hz : ∀ i, z i ≠ 0
  · rw [abs_mul, Finset.abs_prod]
    calc
      _ ≤ (∏ i, |q (z i)|) * ((k.factorial : ℝ) * ∏ i, huaPickrellKernel s (z i) (z i)) :=
        mul_le_mul_of_nonneg_left (abs_huaPickrellDeterminant_le_factorial_diagonal s hs z hz)
          (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      _ = _ := by rw [Finset.prod_mul_distrib]; ring
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    have he := not_ne_iff.mp hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (he ▸ h0), zero_mul, abs_zero,
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [he, h0, abs_zero, zero_mul]), mul_zero]

theorem measurable_markedHuaPickrellIntegrand (s : ℝ) {q : ℝ → ℝ} (hq : Measurable q) (k : ℕ) :
    Measurable (fun z : Fin k → ℝ =>
      (∏ i, q (z i)) * (Matrix.of fun i j => huaPickrellKernel s (z i) (z j)).det) := by
  apply Measurable.mul (Finset.measurable_fun_prod _ (fun i _ => hq.comp (measurable_pi_apply i)))
  have hm : Measurable (fun z : Fin k → ℝ => (Matrix.of fun i j => huaPickrellKernel s (z i) (z j))) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact (measurable_huaPickrellKernel s).comp
      ((measurable_pi_apply i : Measurable (fun z : Fin k → ℝ => z i)).prodMk (measurable_pi_apply j))
  exact continuous_id.matrix_det.measurable.comp hm

end
end JointMoments
