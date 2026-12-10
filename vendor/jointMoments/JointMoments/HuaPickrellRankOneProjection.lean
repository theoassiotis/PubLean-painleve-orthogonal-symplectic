import JointMoments.ExteriorL2Operator
import JointMoments.ExteriorTraceBound
import JointMoments.HuaPickrellPositiveProjection

/-! The Hilbert-space rank-one argument in Qiu, Proposition 3.7. The
perturbation is orthogonal to the shifted projection as soon as the original
kernel has been realized as a contraction. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped InnerProductSpace ENNReal

namespace JointMoments
noncomputable section

theorem isStarProjection_add_rankOne_of_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : E →L[ℝ] E) (hP : IsStarProjection P)
    (e : E) (he : ‖e‖ = 1) (hT : ‖P + rankOne ℝ e e‖ ≤ 1) :
    IsStarProjection (P + rankOne ℝ e e) := by
  let R := rankOne ℝ e e
  have hR : IsStarProjection R := isStarProjection_rankOne_self he
  obtain ⟨hPP, hPs⟩ := isStarProjection_iff'.mp hP
  obtain ⟨hRR, hRs⟩ := isStarProjection_iff'.mp hR
  have hRe : R e = e := by simp [R, he]
  have hPPe : P (P e) = P e := congrArg (fun T : E →L[ℝ] E => T e) hPP
  have hi : ⟪P e, e⟫_ℝ = ‖P e‖ ^ 2 := by
    calc
      _ = ⟪P (P e), e⟫_ℝ := by rw [hPPe]
      _ = ⟪P e, P e⟫_ℝ := by
        rw [ContinuousLinearMap.star_eq_adjoint] at hPs
        rw [← hPs, ContinuousLinearMap.adjoint_inner_left, hPs]
      _ = _ := real_inner_self_eq_norm_sq _
  have hn : ‖P e + e‖ ≤ 1 := by
    have hf := (P + R).le_opNorm e
    change ‖P e + R e‖ ≤ ‖P + R‖ * ‖e‖ at hf
    rw [hRe, he, mul_one] at hf
    exact hf.trans hT
  have hPe : P e = 0 := by
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [norm_add_sq_real, he, hi] at hSq
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖P e‖, norm_nonneg (P e)]
  have hPR : P * R = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    change P (R f) = 0
    simp [R, hPe]
  have hRP : R * P = 0 := by
    simpa only [star_mul, hRs, hPs, star_zero] using congrArg star hPR
  apply isStarProjection_iff'.mpr
  exact ⟨by rw [add_mul, mul_add, mul_add, hPP, hRR, hPR, hRP, add_zero, zero_add],
    by rw [star_add, hPs, hRs]⟩

local notation "RealL2" => Lp ℝ 2 (volume : Measure ℝ)

private def positiveIndicator : RealL2 →L[ℝ] RealL2 := indicatorOnL2 (Ioi 0) measurableSet_Ioi

/-- Multiplication by the sign, with its null value at zero ignored in `L²`. -/
def huaPickrellSignOnL2 : RealL2 →L[ℝ] RealL2 := positiveIndicator - (1 - positiveIndicator)

theorem huaPickrellSignOnL2_apply_ae (f : RealL2) :
    huaPickrellSignOnL2 f =ᵐ[volume] fun x => Real.sign x * f x := by
  change ⇑(positiveIndicator f - (1 - positiveIndicator) f) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub (positiveIndicator f) ((1 - positiveIndicator) f),
    indicatorOnL2_apply_ae (Ioi (0 : ℝ)) measurableSet_Ioi f,
    one_sub_indicatorOnL2_apply_ae (Ioi (0 : ℝ)) measurableSet_Ioi f,
    show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx hq hn hx0
  change positiveIndicator f x = (Ioi (0 : ℝ)).indicator f x at hq
  change (1 - positiveIndicator) f x = (Ioi (0 : ℝ))ᶜ.indicator f x at hn
  rw [hx, Pi.sub_apply, hq, hn]
  rcases lt_or_gt_of_ne hx0 with h | h
  · simp [h, h.le, Real.sign_of_neg]
  · simp [h, Real.sign_of_pos]

theorem huaPickrellSignOnL2_mul_self : huaPickrellSignOnL2 * huaPickrellSignOnL2 = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [huaPickrellSignOnL2_apply_ae (huaPickrellSignOnL2 f), huaPickrellSignOnL2_apply_ae f,
    show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx hy h0
  change huaPickrellSignOnL2 (huaPickrellSignOnL2 f) x = f x
  rw [hx, hy]
  rcases lt_or_gt_of_ne h0 with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

theorem huaPickrellSignOnL2_star : star huaPickrellSignOnL2 = huaPickrellSignOnL2 := by
  have hQ : ContinuousLinearMap.adjoint positiveIndicator = positiveIndicator :=
    indicatorOnL2_star (Ioi (0 : ℝ)) measurableSet_Ioi
  have hOne : ContinuousLinearMap.adjoint (1 : RealL2 →L[ℝ] RealL2) = 1 :=
    ContinuousLinearMap.adjoint_one
  change ContinuousLinearMap.adjoint (positiveIndicator - (1 - positiveIndicator)) = _
  rw [map_sub, map_sub, hOne, hQ]
  rfl

private theorem measurable_huaPickrellShiftVector (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    Measurable (huaPickrellShiftVector s) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro x hx
  let c := (2 : ℝ) ^ (2 * s + 1 / 2) * Real.Gamma (s + 3 / 2)
  have hc : c ≠ 0 := (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by linarith : 0 < s + 3 / 2))).ne'
  have h : (fun x => ISDE.huaPickrellBesselY2 s x / c) = huaPickrellShiftVector s := by
    funext z
    unfold ISDE.huaPickrellBesselY2 huaPickrellShiftVector
    rw [div_eq_iff hc]
    unfold c
    ring
  rw [← h]
  exact ((ISDE.contDiffAt_huaPickrellBesselY2 s hx).continuousAt.div_const c).continuousWithinAt

private theorem memLp_normalizedShift (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    MemLp (fun x => Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x) 2 volume :=
  (memLp_two_iff_integrable_sq ((measurable_huaPickrellShiftVector s hs).const_mul _).aestronglyMeasurable).mpr
    (by simpa only [mul_pow] using (integrable_huaPickrellShiftVector_sq s hs).const_mul _)

private def normalizedShiftL2 (s : ℝ) (hs : -(1 / 2 : ℝ) < s) : RealL2 :=
  (memLp_normalizedShift s hs).toLp _

private theorem normalizedShiftL2_apply_ae (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    normalizedShiftL2 s hs =ᵐ[volume] fun x => Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x :=
  MemLp.coeFn_toLp (memLp_normalizedShift s hs)

private theorem norm_normalizedShiftL2 (s : ℝ) (hs : -(1 / 2 : ℝ) < s) : ‖normalizedShiftL2 s hs‖ = 1 := by
  let e := normalizedShiftL2 s hs
  have he : ‖e‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_normalized_huaPickrellShiftVector_sq s hs]
    apply integral_congr_ae
    filter_upwards [normalizedShiftL2_apply_ae s hs] with x hx
    change e x = _ at hx
    rw [RCLike.inner_apply, hx, RCLike.conj_to_real, pow_two]
  change ‖e‖ = 1
  nlinarith [norm_nonneg e]

private theorem integrable_mul_of_memLp_two {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) : Integrable (fun x => f x * g x) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with x hfx hgx
  simp [RCLike.inner_apply, hfx, hgx, mul_comm]

private theorem huaPickrellShiftedOperator_action {s : ℝ} (hs : -(1 / 2 : ℝ) < s)
    (Pplus : RealL2 →L[ℝ] RealL2)
    (hPplus : ∀ f : RealL2, Pplus f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel (s + 1) x y * f y) :
    ∀ f : RealL2, ((huaPickrellSignOnL2 * Pplus * huaPickrellSignOnL2 +
      rankOne ℝ (normalizedShiftL2 s hs) (normalizedShiftL2 s hs)) f : RealL2) =ᵐ[volume]
        fun x => ∫ y, huaPickrellKernel s x y * f y := by
  let U := huaPickrellSignOnL2
  let e := normalizedShiftL2 s hs
  let u := fun x => Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x
  intro f
  filter_upwards [hPplus (U f), huaPickrellSignOnL2_apply_ae (Pplus (U f)),
    normalizedShiftL2_apply_ae s hs, Lp.coeFn_add (U (Pplus (U f))) (rankOne ℝ e e f),
    Lp.coeFn_smul ⟪e, f⟫_ℝ e, show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]]
    with x hplus hU hxE hadd hsmul hx0
  have hAction : ((U * Pplus * U) f : RealL2) = U (Pplus (U f)) := rfl
  symm
  change _ = ((U * Pplus * U + rankOne ℝ e e) f : RealL2) x
  rw [show ((U * Pplus * U + rankOne ℝ e e) f : RealL2) =
      U (Pplus (U f)) + rankOne ℝ e e f from congrArg (· + rankOne ℝ e e f) hAction,
    hadd, Pi.add_apply, hU, hplus, rankOne_apply, hsmul, Pi.smul_apply, smul_eq_mul, hxE]
  have hi : ⟪e, f⟫_ℝ = ∫ y, u y * f y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [normalizedShiftL2_apply_ae s hs] with y hy
    simpa [RCLike.inner_apply, u, mul_comm] using congrArg (f y * ·) hy
  have hsplus : -(1 / 2 : ℝ) < s + 1 := by linarith
  have hK := integrable_mul_of_memLp_two (memLp_huaPickrellKernel_row (s + 1) hsplus hx0) (Lp.memLp (U f))
  have hu := integrable_mul_of_memLp_two (memLp_normalizedShift s hs) (Lp.memLp f)
  rw [hi, mul_comm (∫ y, u y * f y), ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hK.const_mul _) (hu.const_mul _)]
  apply integral_congr_ae
  filter_upwards [huaPickrellSignOnL2_apply_ae f, show ∀ᵐ y : ℝ, y ≠ 0 by simp [ae_iff]]
    with y hy hy0
  change U f y = _ at hy
  rw [hy, huaPickrellKernel_parameter_shift s hs hx0 hy0]
  have ha : 0 ≤ s + 1 / 2 := by linarith
  calc
    _ = Real.sign x * (huaPickrellKernel (s + 1) x y * (Real.sign y * f y)) +
        (Real.sqrt (s + 1 / 2) ^ 2) * huaPickrellShiftVector s x * huaPickrellShiftVector s y * f y := by
          rw [Real.sq_sqrt ha]
          ring
    _ = _ := by ring

/-- Qiu's parameter-shift step at the level of the actual integral operators.
It proves the lower-parameter projection from the shifted projection and
the norm-one bound for the original integral operator. -/
theorem isStarProjection_huaPickrellKernelOperator_of_shift {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (P Pplus : RealL2 →L[ℝ] RealL2)
    (hP : ∀ f : RealL2, P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y)
    (hPplus : ∀ f : RealL2, Pplus f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel (s + 1) x y * f y)
    (hcontraction : ‖P‖ ≤ 1) (hproject : IsStarProjection Pplus) : IsStarProjection P := by
  let U := huaPickrellSignOnL2
  let B := U * Pplus * U
  obtain ⟨hp, hstar⟩ := isStarProjection_iff'.mp hproject
  have hU : U * U = 1 := huaPickrellSignOnL2_mul_self
  have hUS : star U = U := huaPickrellSignOnL2_star
  have hB : IsStarProjection B := isStarProjection_iff'.mpr ⟨by
    calc
      B * B = U * Pplus * (U * U) * Pplus * U := by simp only [B, mul_assoc]
      _ = B := by rw [hU, mul_one, mul_assoc U Pplus Pplus, hp], by
    simp only [B, star_mul, hUS, hstar, mul_assoc]⟩
  have heq : P = B + rankOne ℝ (normalizedShiftL2 s hs) (normalizedShiftL2 s hs) :=
    ContinuousLinearMap.ext fun f =>
      Lp.ext ((hP f).trans (huaPickrellShiftedOperator_action hs Pplus hPplus f).symm)
  rw [heq] at hcontraction ⊢
  exact isStarProjection_add_rankOne_of_norm_le_one B hB _ (norm_normalizedShiftL2 s hs) hcontraction

private theorem realL2_norm_sq (f : RealL2) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, pow_two]

/-- The existing finite-to-infinite row inequality already forces the shift
vector to be orthogonal to the shifted space. This provides the projection
also in Qiu's remaining negative-parameter range. -/
theorem exists_huaPickrellKernelOperator (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∃ P : RealL2 →L[ℝ] RealL2, IsStarProjection P ∧
      ∀ f : RealL2, P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y := by
  by_cases hs0 : 0 ≤ s
  · obtain ⟨P, hp, _, hA⟩ := exists_huaPickrellKernelOperator_of_nonneg s hs0
    exact ⟨P, hp, hA⟩
  have ht : 0 ≤ s + 1 := by linarith
  obtain ⟨P, hp, _, hA⟩ := exists_huaPickrellKernelOperator_of_nonneg (s + 1) ht
  let U := huaPickrellSignOnL2
  let B := U * P * U
  let e := normalizedShiftL2 s hs
  let u := fun x => Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x
  have he : ‖e‖ = 1 := norm_normalizedShiftL2 s hs
  have hr : ∀ᵐ x : ℝ, e x = u x := normalizedShiftL2_apply_ae s hs
  obtain ⟨hPP, hPs⟩ := isStarProjection_iff'.mp hp
  have hUU : U * U = 1 := huaPickrellSignOnL2_mul_self
  have hUs : star U = U := huaPickrellSignOnL2_star
  have hBB : B * B = B := by
    calc
      _ = U * P * (U * U) * P * U := by simp only [B, mul_assoc]
      _ = _ := by rw [hUU, mul_one, mul_assoc U P P, hPP]
  have hBs : star B = B := by simp only [B, star_mul, hUs, hPs, mul_assoc]
  have hAe : ∀ᵐ x : ℝ, B e x = ∫ y, (Real.sign x * Real.sign y *
      huaPickrellKernel (s + 1) x y) * u y := by
    filter_upwards [huaPickrellSignOnL2_apply_ae (P (U e)), hA (U e)] with x hx hxP
    change U (P (U e)) x = _
    rw [hx, hxP, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [huaPickrellSignOnL2_apply_ae e, hr] with y hy he
    change U e y = _ at hy
    rw [hy, he]
    ring
  have hpoint : ∀ᵐ x : ℝ, u x * B e x ≤ 0 := by
    filter_upwards [huaPickrell_row_integral_sq_le s hs, hAe,
      show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx hxA hx0
    let r := hx.1.toLp (huaPickrellKernel s x)
    let b := r - u x • e
    have hbAE : ∀ᵐ y : ℝ, b y = Real.sign x * Real.sign y * huaPickrellKernel (s + 1) x y := by
      filter_upwards [MemLp.coeFn_toLp hx.1, Lp.coeFn_sub r (u x • e),
        Lp.coeFn_smul (u x) e, hr, show ∀ᵐ y : ℝ, y ≠ 0 by simp [ae_iff]]
        with y hy hsub hsmul hye hy0
      change r y = _ at hy
      change b y = _
      rw [show b y = (r y - (u x • e : RealL2) y) from hsub, hsmul, Pi.smul_apply, hy, hye, smul_eq_mul,
        huaPickrellKernel_parameter_shift s hs hx0 hy0]
      dsimp [u]
      rw [show Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x *
          (Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s y) =
          (s + 1 / 2) * huaPickrellShiftVector s x * huaPickrellShiftVector s y by
          calc
            _ = Real.sqrt (s + 1 / 2) ^ 2 * huaPickrellShiftVector s x * huaPickrellShiftVector s y := by ring
            _ = _ := by rw [Real.sq_sqrt (by linarith : 0 ≤ s + 1 / 2)]]
      ring
    have hsign (z : ℝ) (hz : z ≠ 0) : Real.sign z ^ 2 = 1 := by
      rcases lt_or_gt_of_ne hz with h | h <;> norm_num [Real.sign_of_neg, Real.sign_of_pos, h]
    have hbN : ‖b‖ ^ 2 = huaPickrellKernel (s + 1) x x := by
      rw [realL2_norm_sq]
      calc
        _ = ∫ y, huaPickrellKernel (s + 1) x y ^ 2 := by
          apply integral_congr_ae
          filter_upwards [hbAE, show ∀ᵐ y : ℝ, y ≠ 0 by simp [ae_iff]] with y hy hy0
          rw [hy, mul_pow, mul_pow, hsign x hx0, hsign y hy0, one_mul, one_mul]
        _ = _ := by
          simpa only [pow_two] using huaPickrellKernel_reproducing_of_nonneg (s + 1) ht hx0 hx0
    have hrN : ‖r‖ ^ 2 ≤ huaPickrellKernel s x x := by
      rw [realL2_norm_sq]
      exact le_of_eq_of_le (integral_congr_ae ((MemLp.coeFn_toLp hx.1).mono
        (fun z hz => congrArg (· ^ 2) hz))) hx.2
    have hD : huaPickrellKernel s x x = huaPickrellKernel (s + 1) x x + u x ^ 2 := by
      rw [huaPickrellKernel_parameter_shift s hs hx0 hx0, ← pow_two (Real.sign x), hsign x hx0, one_mul]
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ s + 1 / 2)]
      ring
    have hinner : ⟪b, e⟫_ℝ = B e x := by
      rw [hxA, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hbAE, hr] with y hy hye
      rw [RCLike.inner_apply, RCLike.conj_to_real, hy, hye, mul_comm]
    have hSum : b + u x • e = r := sub_add_cancel _ _
    rw [← hSum, norm_add_sq_real, hbN, real_inner_smul_right, hinner,
      norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, hD] at hrN
    linarith
  have hInner : ⟪e, B e⟫_ℝ ≤ 0 := by
    rw [L2.inner_def]
    apply integral_nonpos_of_ae
    filter_upwards [hpoint, hr] with x hx he
    change ⟪e x, B e x⟫_ℝ ≤ (0 : ℝ)
    simpa only [RCLike.inner_apply, RCLike.conj_to_real, he, mul_comm] using hx
  have hBe : B e = 0 := by
    have heq : ‖B e‖ ^ 2 = ⟪e, B e⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      have h := ContinuousLinearMap.adjoint_inner_left B (B e) e
      rw [← ContinuousLinearMap.star_eq_adjoint, hBs] at h
      have hfix : B (B e) = B e := congrArg (fun T : RealL2 →L[ℝ] RealL2 => T e) hBB
      rwa [hfix] at h
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (B e), sq_nonneg ‖B e‖]
  let R := rankOne ℝ e e
  have hR : IsStarProjection R := isStarProjection_rankOne_self (𝕜 := ℝ) he
  obtain ⟨hRR, hRs⟩ := isStarProjection_iff'.mp hR
  have hBR : B * R = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    change B (rankOne ℝ e e f) = 0
    simp [hBe]
  have hRB : R * B = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    change rankOne ℝ e e (B f) = 0
    have hAdj : ContinuousLinearMap.adjoint B = B := hBs
    rw [rankOne_apply, ← ContinuousLinearMap.adjoint_inner_left, hAdj, hBe, inner_zero_left, zero_smul]
  refine ⟨B + R, isStarProjection_iff'.mpr ⟨?_, ?_⟩, huaPickrellShiftedOperator_action hs P hA⟩
  · rw [add_mul, mul_add, mul_add, hBB, hBR, hRB, hRR, add_zero, zero_add]
  · have hAdj : ContinuousLinearMap.adjoint B = B := hBs
    have hAdjR : ContinuousLinearMap.adjoint R = R := hRs
    change ContinuousLinearMap.adjoint (B + R) = B + R
    rw [map_add, hAdj, hAdjR]

end
end JointMoments
