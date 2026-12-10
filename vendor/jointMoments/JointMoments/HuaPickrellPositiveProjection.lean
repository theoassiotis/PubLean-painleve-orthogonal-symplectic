import JointMoments.HuaPickrellCayleyTailBridge
import JointMoments.HuaPickrellProjectionRealization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Qiu's nonnegative-parameter convolution limit. The actual finite CD
quotient gives a global inverse-distance bound. At a fixed nonzero row
coordinate, the local compact bound handles the diagonal and together the
two bounds give an integrable squared-row envelope. -/

open Filter MeasureTheory Set
open scoped Topology

namespace JointMoments
noncomputable section

private theorem abs_sign_eq_one {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

private theorem tendsto_gauged (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Tendsto (fun n => ISDE.huaPickrellGaugedKernel s hs n (x, y)) atTop (𝓝 (huaPickrellKernel s x y)) := by
  rw [huaPickrellKernel_eq_isde]
  apply (ISDE.huaPickrellKernelLimit s (by linarith) {x, y} ((finite_singleton y).insert x).isCompact ?_).tendsto_at
    ⟨by simp, by simp⟩
  intro z hz
  rcases hz with h | h
  · exact h ▸ hx
  · exact (mem_singleton_iff.mp h) ▸ hy

private theorem gauged_product_integral (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (n : ℕ)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∫ z, ISDE.huaPickrellGaugedKernel s hs n (x, z) * ISDE.huaPickrellGaugedKernel s hs n (y, z)) =
      ISDE.huaPickrellGaugedKernel s hs n (x, y) := by
  let N : ℝ := (n + 1 : ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  let G := ISDE.huaPickrellFiniteKernel s (n + 1) (by linarith)
  let a := (Real.sign x * Real.sign y) ^ (n + 1)
  have hz0 : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff]
  have hh : (fun z => ISDE.huaPickrellGaugedKernel s hs n (x, z) *
        ISDE.huaPickrellGaugedKernel s hs n (y, z)) =ᵐ[volume]
      fun z => (a * N ^ 2) * (G (N * x) (N * z) * G (N * z) (N * y)) := by
    filter_upwards [hz0] with z hz
    have hsign : Real.sign z * Real.sign z = 1 := by
      rcases lt_or_gt_of_ne hz with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
    have he : (Real.sign x * Real.sign z) ^ (n + 1) *
        (Real.sign y * Real.sign z) ^ (n + 1) = a := by
      rw [← mul_pow, mul_mul_mul_comm, hsign, mul_one]
    simp only [ISDE.huaPickrellGaugedKernel, ISDE.huaPickrellRescaledKernel]
    change (((Real.sign x * Real.sign z) ^ (n + 1)) * (N * G (N * x) (N * z))) *
      (((Real.sign y * Real.sign z) ^ (n + 1)) * (N * G (N * y) (N * z))) = _
    have hG : G (N * y) (N * z) = G (N * z) (N * y) :=
      ISDE.huaPickrellFiniteKernel_comm s (n + 1) (by linarith) _ _
    rw [hG]
    calc
      _ = ((Real.sign x * Real.sign z) ^ (n + 1) * (Real.sign y * Real.sign z) ^ (n + 1)) *
          N ^ 2 * (G (N * x) (N * z) * G (N * z) (N * y)) := by ring
      _ = _ := by rw [he]
  rw [integral_congr_ae hh, integral_const_mul, Measure.integral_comp_mul_left
    (fun z => G (N * x) z * G z (N * y)), abs_of_pos (inv_pos.mpr hN), smul_eq_mul]
  unfold G
  rw [ISDE.integral_huaPickrellFiniteKernel_comp]
  change a * N ^ 2 * (N⁻¹ * _) = a * (N * _)
  field_simp
  rw [mul_comm N x, mul_comm N y]

private theorem gauged_sq_le_integrable (s : ℝ) (hs : 0 ≤ s) {x : ℝ} (hx : x ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (n : ℕ) (z : ℝ), z ≠ 0 →
        ISDE.huaPickrellGaugedKernel s (by linarith) n (x, z) ^ 2 ≤ B / (1 + z ^ 2) := by
  have hs' : (-1 / 2 : ℝ) < s := by linarith
  obtain ⟨c, hc, hCD⟩ := exists_huaPickrellRescaledKernel_sq_offDiagonal_bound s hs
  let δ := |x| / 2
  let T := 2 * |x| + 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let W := Metric.closedBall x δ
  have hW : W ⊆ ISDE.huaPickrellPointSpace := by
    intro z hz hz0
    subst z
    have he : |x| ≤ δ := by simpa [W, Metric.mem_closedBall, Real.dist_eq] using hz
    dsimp [δ] at he hδ
    linarith
  obtain ⟨M, hM, hLocal⟩ := ISDE.exists_bound_huaPickrellRescaledKernel
    (ISDE.huaPickrellKernelLimit s (by linarith)) (isCompact_closedBall x δ) hW
  let L := max (M ^ 2) (c / δ ^ 2)
  have hL : 0 ≤ L := (sq_nonneg M).trans (le_max_left _ _)
  let B := L * (1 + T ^ 2) + 8 * c
  refine ⟨B, by dsimp [B]; positivity, fun n z hz => ?_⟩
  have hga : |ISDE.huaPickrellGaugedKernel s hs' n (x, z)| =
      |ISDE.huaPickrellRescaledKernel s hs' n (x, z)| := by
    simp [ISDE.huaPickrellGaugedKernel, abs_mul, abs_pow, abs_sign_eq_one hx, abs_sign_eq_one hz]
  rw [← sq_abs _, hga, sq_abs]
  apply (le_div_iff₀ (by positivity : 0 < 1 + z ^ 2)).mpr
  by_cases hzT : |z| ≤ T
  · have hbL : ISDE.huaPickrellRescaledKernel s hs' n (x, z) ^ 2 ≤ L := by
      by_cases hWz : z ∈ W
      · have hh := pow_le_pow_left₀ (abs_nonneg _)
          (hLocal n (x, z) ⟨Metric.mem_closedBall_self hδ.le, hWz⟩) 2
        rw [sq_abs] at hh
        exact hh.trans (le_max_left _ _)
      · have hδz : δ < |x - z| := by
          have hh : ¬ |z - x| ≤ δ := by simpa only [W, Metric.mem_closedBall, Real.dist_eq] using hWz
          simpa only [abs_sub_comm] using lt_of_not_ge hh
        have hnz : x ≠ z := by intro he; rw [he, sub_self, abs_zero] at hδz; linarith
        exact (hCD n x z hnz).trans ((div_le_div_of_nonneg_left hc (by positivity)
          (pow_le_pow_left₀ hδ.le hδz.le 2)).trans (le_max_right _ _))
    have hsz : z ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg _) hzT 2
    exact (mul_le_mul hbL (by linarith : 1 + z ^ 2 ≤ 1 + T ^ 2)
      (by positivity) hL).trans (le_add_of_nonneg_right (by positivity))
  · have hzlarge : T < |z| := lt_of_not_ge hzT
    have hzpos : 0 < |z| := abs_pos.mpr hz
    have htri : |z| ≤ |x - z| + |x| := by
      have h := abs_add_le (z - x) x
      rwa [sub_add_cancel, abs_sub_comm (a := z)] at h
    have hhalf : |z| / 2 ≤ |x - z| := by dsimp [T] at hzlarge; linarith
    have hnz : x ≠ z := by intro h; rw [h, sub_self, abs_zero] at hhalf; linarith
    have hsq : ISDE.huaPickrellRescaledKernel s hs' n (x, z) ^ 2 ≤ 4 * c / z ^ 2 := by
      refine (hCD n x z hnz).trans ((div_le_div_of_nonneg_left hc (by positivity)
        (pow_le_pow_left₀ (by positivity) hhalf 2)).trans_eq ?_)
      rw [div_pow, sq_abs]
      ring
    have e : 1 ≤ z ^ 2 := by
      rw [← sq_abs z]
      have ht : (1 : ℝ) ≤ |z| := by dsimp [T] at hzlarge; linarith [abs_nonneg x]
      exact (by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ht 2)
    calc
      _ ≤ (4 * c / z ^ 2) * (1 + z ^ 2) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ (4 * c / z ^ 2) * (2 * z ^ 2) := by gcongr; linarith
      _ = 8 * c := by field_simp; ring
      _ ≤ B := le_add_of_nonneg_left (by positivity)

private theorem measurable_real_sign : Measurable Real.sign := by
  apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
  intro x hx
  have hx0 : x ≠ 0 := hx
  apply ContinuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hx0 with h | h
  · exact continuousAt_const.congr ((eventually_lt_nhds h).mono fun y hy => (Real.sign_of_neg hy).symm)
  · exact continuousAt_const.congr ((eventually_gt_nhds h).mono fun y hy => (Real.sign_of_pos hy).symm)

private theorem measurable_gauged_row (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (n : ℕ) (x : ℝ) :
    Measurable (fun y => ISDE.huaPickrellGaugedKernel s hs n (x, y)) := by
  exact ((measurable_real_sign.const_mul (Real.sign x)).pow_const (n + 1)).mul
    ((ISDE.continuous_huaPickrellRescaledKernel s hs n).measurable.comp (measurable_const.prodMk measurable_id))

/-- Qiu Proposition 3.7 for nonnegative real parameters. The signed finite
kernel convolution converges to the exact infinite convolution. -/
theorem huaPickrellKernel_reproducing_of_nonneg (s : ℝ) (hs : 0 ≤ s)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∫ z, huaPickrellKernel s x z * huaPickrellKernel s y z) = huaPickrellKernel s x y := by
  have hs' : (-1 / 2 : ℝ) < s := by linarith
  let F (n : ℕ) (z : ℝ) := ISDE.huaPickrellGaugedKernel s hs' n (x, z) *
    ISDE.huaPickrellGaugedKernel s hs' n (y, z)
  obtain ⟨A, hA, hxBound⟩ := gauged_sq_le_integrable s hs hx
  obtain ⟨B, hB, hyBound⟩ := gauged_sq_le_integrable s hs hy
  let W : ℝ → ℝ := fun z => (A + B) / (1 + z ^ 2)
  have hWi : Integrable W := by
    simpa only [W, CauchyMoments.cauchyWeight, neg_one_mul, Real.rpow_neg_one, div_eq_mul_inv] using
      (CauchyMoments.integrable_cauchyWeight 1 (by norm_num)).const_mul (A + B)
  have hlim : Tendsto (fun n => ∫ z, F n z) atTop
      (𝓝 (∫ z, huaPickrellKernel s x z * huaPickrellKernel s y z)) := by
    apply tendsto_integral_of_dominated_convergence W
      (fun n => ((measurable_gauged_row s hs' n x).mul (measurable_gauged_row s hs' n y)).aestronglyMeasurable)
      hWi
    · intro n
      filter_upwards [show ∀ᵐ z : ℝ, z ≠ 0 by simp [ae_iff]] with z hz
      change ‖ISDE.huaPickrellGaugedKernel s hs' n (x, z) *
        ISDE.huaPickrellGaugedKernel s hs' n (y, z)‖ ≤ W z
      rw [Real.norm_eq_abs, abs_mul]
      have hxz := hxBound n z hz
      have hyz := hyBound n z hz
      have h := two_mul_le_add_sq
        |ISDE.huaPickrellGaugedKernel s hs' n (x, z)| |ISDE.huaPickrellGaugedKernel s hs' n (y, z)|
      rw [sq_abs, sq_abs] at h
      dsimp [W]
      rw [add_div]
      linarith [mul_nonneg (abs_nonneg (ISDE.huaPickrellGaugedKernel s hs' n (x, z)))
        (abs_nonneg (ISDE.huaPickrellGaugedKernel s hs' n (y, z)))]
    · filter_upwards [show ∀ᵐ z : ℝ, z ≠ 0 by simp [ae_iff]] with z hz
      exact (tendsto_gauged s hs' hx hz).mul (tendsto_gauged s hs' hy hz)
  have hfin : Tendsto (fun n => ∫ z, F n z) atTop (𝓝 (huaPickrellKernel s x y)) :=
    (tendsto_gauged s hs' hx hy).congr (fun n => (gauged_product_integral s hs' n hx hy).symm)
  exact tendsto_nhds_unique hlim hfin

/-- The actual nonnegative-parameter Hua–Pickrell projection as a bounded
operator on the Lebesgue real `L²` space. -/
theorem exists_huaPickrellKernelOperator_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    ∃ P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
      IsStarProjection P ∧ ‖P‖ ≤ 1 ∧
      ∀ f : Lp ℝ 2 (volume : Measure ℝ), P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y :=
  exists_huaPickrellKernelOperator_of_reproducing (by linarith)
    (fun _ _ hx hy => huaPickrellKernel_reproducing_of_nonneg s hs hx hy)

end
end JointMoments
