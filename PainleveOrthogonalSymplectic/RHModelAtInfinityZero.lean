module

public import PainleveOrthogonalSymplectic.RHSmallTimeModelDerivative
public import PainleveOrthogonalSymplectic.RHMatrixReflection
public import PainleveOrthogonalSymplectic.MomentMajorants
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-!
The actual zero-time coefficient of the model Riemann–Hilbert problem.
The uniform expansion (34) determines the coefficient, and the circle
representation (43) gives its limit from positive time, used in (172).
-/

open Complex Filter MeasureTheory Set
open scoped Topology Matrix Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic
noncomputable section

/-- The function in (21), evaluated on the first coefficient from (29). -/
def rhModelV (C₁ : RHMatrix) : ℂ := Complex.I * C₁ 0 1

/-- The actual zero-time matrix satisfies the full model RHP with (34). -/
theorem besselZeroModel_modelRH {a : ℝ} (ha : -1 < a) :
    ModelRH a 0 (besselZeroModel a) (besselZeroFirstCoefficient a) :=
  besselZeroModel_modelRH_of_expansion ha (besselZeroFirstCoefficient a) (besselZeroUniformExpansion_all ha)

/-- At zero time the first coefficient is uniquely the Bessel coefficient in (34). -/
theorem ModelRH.zero_coefficient_eq_bessel {a : ℝ} (ha : -1 < a) {Ψ : ℂ → RHMatrix}
    {C : RHMatrix} (h : ModelRH a 0 Ψ C) :
    C = besselZeroFirstCoefficient a :=
  h.coefficient_unique (besselZeroModel_modelRH ha)

/-- The initial value in (172), with the sign convention (21). -/
theorem rhModelV_besselZeroFirstCoefficient (a : ℝ) :
    rhModelV (besselZeroFirstCoefficient a) = (((1 - 4 * a ^ 2) / 8 : ℝ) : ℂ) := by
  unfold rhModelV
  push_cast
  linear_combination -2 * besselZeroFirstCoefficient_sigma_cancel a

theorem ModelRH.v_zero {a : ℝ} (ha : -1 < a) {Ψ : ℂ → RHMatrix}
    {C : RHMatrix} (h : ModelRH a 0 Ψ C) :
    rhModelV C = (((1 - 4 * a ^ 2) / 8 : ℝ) : ℂ) := by
  rw [h.zero_coefficient_eq_bessel ha, rhModelV_besselZeroFirstCoefficient]

theorem norm_rhModelV_sub_le (C D : RHMatrix) : ‖rhModelV C - rhModelV D‖ ≤ ‖C - D‖ := by
  rw [rhModelV, rhModelV, ← mul_sub, norm_mul, norm_I, one_mul]
  exact norm_rhEntry_le (C - D) 0 1

set_option backward.isDefEq.respectTransparency false in
private theorem norm_matchingCircle_linear_coefficient_le
    {T : ℝ} [Fact (0 < T)] {a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) (Δ : MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => relativeCircleJump A a x R t i j) :
    let linear : RHMatrix := fun i j =>
      clockwiseCircleCoefficient R (fun z => (rhMatchingExtension A a x z - 1) i j)
    ‖linear‖ ≤ 4 * R * ‖matrixCircleIdentity (Fin 2) T‖ * ‖Δ‖ := by
  let L : RHMatrix := fun i j =>
    clockwiseCircleCoefficient R (fun z => (rhMatchingExtension A a x z - 1) i j)
  let I₀ := matrixCircleIdentity (Fin 2) T
  let M := matrixCircleRightJump Δ
  let P := matrixCircleCoefficientOpCLM (T := T) R
  have hRep' (i j : Fin 2) : (M I₀ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j := by
    filter_upwards [coeFn_matrixCircleRightJump Δ I₀ i j,
      ae_all_iff.mpr (fun k : Fin 2 => coeFn_matrixCircleIdentity (T := T) i k),
      hRep i j, relativeCircleJump_ae_eq_rhMatchingExtension_entry (T := T) ha hx hR hR₁ hA i j]
      with t hM hI hΔ hExt
    rw [← hExt, ← hΔ, hM, Fin.sum_univ_two, hI 0, hI 1]
    fin_cases i <;> simp
  have hL : P (M I₀) = L := by
    ext i j
    change matrixCircleCoefficientOpCLM (T := T) R (M I₀) i j = _
    rw [matrixCircleCoefficientOpCLM_apply, matrixCircleCauchyCoefficientCLM_apply]
    exact circleCauchyCoefficientCLM_eq_contour hR _ _ (hRep' i j)
  have hP : ‖P‖ ≤ 2 * R := by
    simpa only [P, abs_of_pos hR] using norm_matrixCircleCoefficientOpCLM_le (T := T) R
  have hM : ‖M‖ ≤ 2 * ‖Δ‖ := by
    simpa only [M, Fintype.card_fin, Nat.cast_ofNat] using norm_matrixCircleRightJump_le Δ
  change ‖L‖ ≤ _
  rw [← hL]
  calc
    _ ≤ ‖P‖ * ‖M I₀‖ := P.le_opNorm _
    _ ≤ (2 * R) * ((2 * ‖Δ‖) * ‖I₀‖) := mul_le_mul hP
      ((M.le_opNorm I₀).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg I₀)))
      (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [I₀]; ring

/-- The positive-time first coefficient tends to the zero-time Bessel coefficient
at the circle's matching rate, for every shape in the admissible range. -/
theorem eventually_exists_modelRH_coefficient_sub_besselZero_le {a R : ℝ}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) :
    ∃ K > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Ψ C,
      ModelRH a x Ψ C ∧ ‖C - besselZeroFirstCoefficient a‖ ≤ K * matchingRate a x := by
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  let I₀ := matrixCircleIdentity (Fin 2) (2 * Real.pi)
  obtain ⟨A, hA, hAdet, _, B, hB, hModel⟩ :=
    exists_modelRH_small_time_coefficient_of_zero ha hR hR₁ (besselZeroModel_modelRH ha)
  obtain ⟨D, hD, hDelta⟩ :=
    exists_norm_localThetaCircleError (T := 2 * Real.pi) ha hR hR₁ hA hAdet
  let K := B + 4 * R * ‖I₀‖ * D
  have hK : 0 < K := add_pos_of_pos_of_nonneg hB (by positivity)
  refine ⟨K, hK, ?_⟩
  have hsmall := (tendsto_matchingRate_zero ha).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hModel, hDelta, hsmall] with x hx hModel hDelta hxSmall
  have hx₀ : 0 < x := hx
  obtain ⟨Ψ, C, hΨ, hError⟩ := hModel
  obtain ⟨Δ, hRep, hSize, _, _⟩ := hDelta
  let L : RHMatrix := fun i j =>
    clockwiseCircleCoefficient R (fun z => (rhMatchingExtension A a x z - 1) i j)
  have hL := norm_matchingCircle_linear_coefficient_le ha hx₀.le hR hR₁ hA Δ hRep
  change ‖L‖ ≤ 4 * R * ‖I₀‖ * ‖Δ‖ at hL
  have hRate : 0 ≤ matchingRate a x := by
    unfold matchingRate
    split_ifs <;> positivity
  have hRateSq : matchingRate a x ^ 2 ≤ matchingRate a x := by
    nlinarith [mul_nonneg hRate (sub_nonneg.mpr hxSmall.le)]
  refine ⟨Ψ, C, hΨ, ?_⟩
  calc
    _ = ‖(C - besselZeroFirstCoefficient a - L) + L‖ := by rw [sub_add_cancel]
    _ ≤ ‖C - besselZeroFirstCoefficient a - L‖ + ‖L‖ := norm_add_le _ _
    _ ≤ B * matchingRate a x ^ 2 + 4 * R * ‖I₀‖ * ‖Δ‖ := add_le_add hError hL
    _ ≤ B * matchingRate a x + 4 * R * ‖I₀‖ * (D * matchingRate a x) :=
      add_le_add (mul_le_mul_of_nonneg_left hRateSq hB.le)
        (mul_le_mul_of_nonneg_left hSize (by positivity))
    _ = K * matchingRate a x := by dsimp only [K]; ring

/-- Any choice of the actual model coefficient near zero has the same limit. -/
theorem tendsto_modelRH_coefficient_besselZero {a : ℝ} (ha : -1 < a) {C : ℝ → RHMatrix}
    (hC : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Ψ, ModelRH a x Ψ (C x)) :
    Tendsto C (𝓝[>] (0 : ℝ)) (𝓝 (besselZeroFirstCoefficient a)) := by
  obtain ⟨K, hK, hsmall⟩ := eventually_exists_modelRH_coefficient_sub_besselZero_le
    (R := 1 / 2) ha (by norm_num) (by norm_num)
  have hKlim : Tendsto (fun x => K * matchingRate a x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_matchingRate_zero ha).const_mul K
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hKlim)
  filter_upwards [hsmall, hC] with x hsmall hC
  obtain ⟨Ψ, D, hΨ, hD⟩ := hsmall
  obtain ⟨Φ, hΦ⟩ := hC
  rw [hΦ.coefficient_unique hΨ]
  exact hD

/-- The positive-time value of (21) tends to the exact initial value in (172). -/
theorem tendsto_modelRH_v_at_zero {a : ℝ} (ha : -1 < a) {C : ℝ → RHMatrix}
    (hC : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Ψ, ModelRH a x Ψ (C x)) :
    Tendsto (fun x => rhModelV (C x)) (𝓝[>] (0 : ℝ))
      (𝓝 ((((1 - 4 * a ^ 2) / 8 : ℝ) : ℂ))) := by
  have hcontinuous : Continuous rhModelV := continuous_const.mul (rhEntryCLM 0 1).continuous
  rw [← rhModelV_besselZeroFirstCoefficient a]
  exact hcontinuous.continuousAt.tendsto.comp (tendsto_modelRH_coefficient_besselZero ha hC)

private theorem hasDerivAt_rhModelV {C : ℝ → RHMatrix} {C' : RHMatrix} {x : ℝ}
    (h : HasDerivAt C C' x) :
    HasDerivAt (fun y => rhModelV (C y)) (rhModelV C') x := by
  let L : RHMatrix →L[ℝ] ℂ := ((Complex.I : ℂ) • rhEntryCLM 0 1).restrictScalars ℝ
  change HasDerivAt (fun y => L (C y)) (L C') x
  exact L.hasFDerivAt.comp_hasDerivAt x h

/-- The first-derivative majorant is integrable through zero, including the
integer-shape logarithm and every negative shape in the admissible range. -/
theorem intervalIntegrable_rho_one_at_zero {a z : ℝ} (ha : -1 < a) (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    IntervalIntegrable (rho a 1) volume 0 z := by
  classical
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 z := intervalIntegrable_const
  change IntervalIntegrable (fun x : ℝ => 1 + x ^ (a + 1 - ((1 : ℕ) : ℝ)) *
    if isNonnegativeInteger a then |Real.log x| else 1) volume 0 z
  by_cases h : isNonnegativeInteger a
  · simpa only [rho, Nat.cast_one, add_sub_cancel_right, ite_eq_left h, Real.rpow_eq_pow] using
      h1.add (intervalIntegrable_rpow_mul_abs_log ha hz hz₁)
  · simpa only [rho, Nat.cast_one, add_sub_cancel_right, ite_eq_right h, mul_one, Real.rpow_eq_pow] using
      h1.add (intervalIntegral.intervalIntegrable_rpow' ha (a := 0) (b := z))

/-- For the actual small-positive-time model, the first derivative of (21) is
integrable from zero and integrates to the centered term used in (172). -/
theorem exists_smallTimeModel_v_integral {a : ℝ} (ha : -1 < a) :
    ∃ (C : ℝ → RHMatrix) (ε K : ℝ), 0 < ε ∧ 0 < K ∧
      let v : ℝ → ℂ := fun x => rhModelV (C x)
      (∀ x ∈ Ioc (0 : ℝ) ε, (∃ Ψ, ModelRH a x Ψ (C x)) ∧ ‖deriv v x‖ ≤ K * rho a 1 x) ∧
      Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 ((((1 - 4 * a ^ 2) / 8 : ℝ) : ℂ))) ∧
      ∀ z ∈ Ioc (0 : ℝ) ε, IntervalIntegrable (deriv v) volume 0 z ∧
        (∫ x in (0 : ℝ)..z, deriv v x) = v z - (((1 - 4 * a ^ 2) / 8 : ℝ) : ℂ) := by
  obtain ⟨C, K, hK, hData⟩ := exists_smallTimeModel_coefficient_derivative ha
  obtain ⟨ε₀, hε₀, hData⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hData
  let ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ zero_lt_one
  have hε₁ : ε ≤ 1 := min_le_right _ _
  let v : ℝ → ℂ := fun x => rhModelV (C x)
  have hData' (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) ε) :
      ∃ Ψ, ModelRH a x Ψ (C x) ∧ HasDerivAt C (deriv C x) x ∧ ‖deriv C x‖ ≤ K * rho a 1 x :=
    hData ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  have hDeriv (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) ε) : HasDerivAt v (deriv v x) x := by
    obtain ⟨_, _, hC', _⟩ := hData' x hx
    exact (hasDerivAt_rhModelV hC').differentiableAt.hasDerivAt
  have hBound (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) ε) : ‖deriv v x‖ ≤ K * rho a 1 x := by
    obtain ⟨_, _, hC', hbound⟩ := hData' x hx
    rw [(hasDerivAt_rhModelV hC').deriv, rhModelV, norm_mul, norm_I, one_mul]
    exact (norm_rhEntry_le (deriv C x) 0 1).trans hbound
  have hV : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 ((((1 - 4 * a ^ 2) / 8 : ℝ) : ℂ))) := by
    apply tendsto_modelRH_v_at_zero ha
    filter_upwards [Ioc_mem_nhdsGT hε] with x hx
    obtain ⟨Ψ, hΨ, _, _⟩ := hData' x hx
    exact ⟨Ψ, hΨ⟩
  refine ⟨C, ε, K, hε, hK, ?_, hV, ?_⟩
  · intro x hx
    obtain ⟨Ψ, hΨ, _, _⟩ := hData' x hx
    exact ⟨⟨Ψ, hΨ⟩, hBound x hx⟩
  · intro z hz
    have hint : IntervalIntegrable (deriv v) volume 0 z := by
      refine ((intervalIntegrable_rho_one_at_zero ha hz.1.le (hz.2.trans hε₁)).const_mul K).mono_fun'
        (aestronglyMeasurable_deriv v _) ?_
      rw [uIoc_of_le hz.1.le]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      exact hBound x ⟨hx.1, hx.2.trans hz.2⟩
    exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hz.1
      (fun x hx => hDeriv x ⟨hx.1, hx.2.le.trans hz.2⟩) hint hV
      ((hDeriv z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩

end
end PainleveOrthogonalSymplectic
