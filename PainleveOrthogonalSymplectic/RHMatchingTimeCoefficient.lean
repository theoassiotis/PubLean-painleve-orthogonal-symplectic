module

public import PainleveOrthogonalSymplectic.RHMatchingTimeOperator
public import PainleveOrthogonalSymplectic.CircleCauchyInfinity

/-! Real-time differentiation of the literal first clockwise-circle coefficient.
The coefficient map here uses the RH matrix operator norm, with its factor 2. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]

private theorem norm_rhMatrix_le_two_entryBound {A : RHMatrix} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, ‖A i j‖ ≤ B) : ‖A‖ ≤ 2 * B := by
  rw [Matrix.linfty_opNorm_def]
  let b : NNReal := ⟨B, hB⟩
  change ((↑(Finset.univ.sup (fun i => ∑ j, ‖A i j‖₊)) : ℝ)) ≤ ((↑(2 * b) : ℝ))
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  calc
    (∑ j : Fin 2, ‖A i j‖₊) ≤ ∑ _j : Fin 2, b :=
      Finset.sum_le_sum fun j _ => NNReal.coe_le_coe.mp (h i j)
    _ = _ := by simp [two_mul]

def matrixCircleCoefficientEntryCLM (R : ℝ) (i j : Fin 2) :
    MatrixCircleL2 (Fin 2) T →L[ℂ] ℂ :=
  ((circleCauchyCoefficientCLM T R).comp (ContinuousLinearMap.proj j)).comp
    (ContinuousLinearMap.proj i)

/-- The exact first coefficient as a CLM with the RH matrix operator norm. -/
def matrixCircleCoefficientOpCLM (R : ℝ) : MatrixCircleL2 (Fin 2) T →L[ℂ] RHMatrix :=
  (matrixCircleCoefficientEntryCLM R 0 0).smulRight (Matrix.single 0 0 1) +
  (matrixCircleCoefficientEntryCLM R 0 1).smulRight (Matrix.single 0 1 1) +
  (matrixCircleCoefficientEntryCLM R 1 0).smulRight (Matrix.single 1 0 1) +
  (matrixCircleCoefficientEntryCLM R 1 1).smulRight (Matrix.single 1 1 1)

@[simp] theorem matrixCircleCoefficientOpCLM_apply (R : ℝ) (e : MatrixCircleL2 (Fin 2) T) :
    matrixCircleCoefficientOpCLM R e = matrixCircleCauchyCoefficientCLM (Fin 2) T R e := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixCircleCoefficientOpCLM, matrixCircleCoefficientEntryCLM,
      matrixCircleCauchyCoefficientCLM_apply, ContinuousLinearMap.comp_apply]

theorem norm_matrixCircleCoefficientOpCLM_le (R : ℝ) :
    ‖matrixCircleCoefficientOpCLM (T := T) R‖ ≤ 2 * |R| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro e
  rw [matrixCircleCoefficientOpCLM_apply]
  apply (norm_rhMatrix_le_two_entryBound (B := |R| * ‖e‖) (by positivity) ?_).trans_eq (by ring)
  intro i j
  rw [matrixCircleCauchyCoefficientCLM_apply]
  exact ((circleCauchyCoefficientCLM T R).le_opNorm (e i j)).trans
    (mul_le_mul (norm_circleCauchyCoefficientCLM_le R)
      ((norm_le_pi_norm (e i) j).trans (norm_le_pi_norm e i)) (norm_nonneg _) (abs_nonneg R))

/-- The genuine error density `(I+u)Δ`. -/
def matrixCircleTimeDensity (Δ : MatrixCircleLInf (Fin 2) T) : MatrixCircleL2 (Fin 2) T :=
  matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError Δ)

/-- The literal first coefficient of the clockwise Cauchy error. -/
def matrixCircleTimeCoefficient (R : ℝ) (Δ : MatrixCircleLInf (Fin 2) T) : RHMatrix :=
  matrixCircleCoefficientOpCLM R (matrixCircleTimeDensity Δ)

@[simp] theorem matrixCircleTimeCoefficient_eq (R : ℝ) (Δ : MatrixCircleLInf (Fin 2) T) :
    matrixCircleTimeCoefficient R Δ =
      matrixCircleCauchyCoefficientCLM (Fin 2) T R (matrixCircleTimeDensity Δ) :=
  matrixCircleCoefficientOpCLM_apply R _

/-- Identification with actual clockwise contour coefficients, not a supplied
formal coefficient. -/
theorem exists_matrixCircleTimeCoefficient_contour {R : ℝ} (hR : 0 < R)
    (Δ : MatrixCircleLInf (Fin 2) T) :
    ∃ g : Fin 2 → Fin 2 → ℂ → ℂ,
      (∀ i j, CircleIntegrable (g i j) 0 R) ∧
      (∀ i j, matrixCircleTimeCoefficient R Δ i j = clockwiseCircleCoefficient R (g i j)) ∧
      ∀ i j t, g i j (circleRadialPoint R t) = matrixCircleTimeDensity Δ i j t := by
  obtain ⟨g, hRep, hInt, _, _, hCoeff, _⟩ :=
    exists_matrixCircleCauchy_analyticInfinity hR (matrixCircleTimeDensity Δ)
  exact ⟨g, hInt, fun i j => by rw [matrixCircleTimeCoefficient_eq]; exact (hCoeff i j).symm, hRep⟩

private theorem hasDerivAt_realRightJump
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : HasDerivAt Δ Δ' x) :
    HasDerivAt (fun y => (matrixCircleRightJump (Δ y)).restrictScalars ℝ)
      ((matrixCircleRightJump Δ').restrictScalars ℝ) x := by
  let L : (MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T) →L[ℝ]
      (MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T) :=
    ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ
  exact L.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_matrixCircleRightJump hΔ)

/-- Real-time differentiation of the actual error density by the product rule. -/
theorem hasDerivAt_matrixCircleTimeDensity
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : HasDerivAt Δ Δ' x) (hsmall : 2 * ‖Δ x‖ < 1) :
    HasDerivAt (fun y => matrixCircleTimeDensity (Δ y))
      (matrixCircleRightJump Δ' (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError (Δ x)) +
        matrixCircleRightJump (Δ x) (deriv (fun y => matrixCircleTimeError (Δ y)) x)) x := by
  have hu := (hasDerivAt_matrixCircleTimeError hΔ hsmall).differentiableAt.hasDerivAt
  have hv := (hasDerivAt_const x (matrixCircleIdentity (Fin 2) T)).add hu
  have he := (hasDerivAt_realRightJump hΔ).clm_apply hv
  simpa only [matrixCircleTimeDensity, Pi.add_apply, zero_add, ContinuousLinearMap.coe_restrictScalars'] using he

/-- Differentiation commutes with the actual first-coefficient functional
in the RH matrix operator norm. -/
theorem hasDerivAt_matrixCircleTimeCoefficient {R : ℝ}
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : HasDerivAt Δ Δ' x) (hsmall : 2 * ‖Δ x‖ < 1) :
    HasDerivAt (fun y => matrixCircleTimeCoefficient R (Δ y))
      (matrixCircleCoefficientOpCLM R
        (matrixCircleRightJump Δ' (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError (Δ x)) +
          matrixCircleRightJump (Δ x) (deriv (fun y => matrixCircleTimeError (Δ y)) x))) x := by
  exact ((matrixCircleCoefficientOpCLM R).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_matrixCircleTimeDensity hΔ hsmall)

/-- Uniform first-coefficient derivative bound for a jump below one quarter. -/
theorem norm_deriv_matrixCircleTimeCoefficient_le {R : ℝ}
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {Δ' : MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : HasDerivAt Δ Δ' x) (hsmall : 2 * ‖Δ x‖ ≤ 1 / 2) :
    ‖deriv (fun y => matrixCircleTimeCoefficient R (Δ y)) x‖ ≤
      16 * |R| * ‖matrixCircleIdentity (Fin 2) T‖ * ‖Δ'‖ := by
  have hs : 2 * ‖Δ x‖ < 1 := by linarith
  have hU := norm_rhCircleError_le hs (rhCircleError_matrixCircleTimeError (by norm_num : 0 < (1 : ℝ)) _ hs)
  have hUn : ‖matrixCircleTimeError (Δ x)‖ ≤ ‖matrixCircleIdentity (Fin 2) T‖ := by
    refine hU.trans ((div_le_iff₀ (by linarith : 0 < 1 - 2 * ‖Δ x‖)).mpr ?_)
    nlinarith [norm_nonneg (matrixCircleIdentity (Fin 2) T)]
  have hUp : ‖deriv (fun y => matrixCircleTimeError (Δ y)) x‖ ≤
      8 * ‖matrixCircleIdentity (Fin 2) T‖ * ‖Δ'‖ := by
    calc
      _ ≤ (2 * ‖Δ'‖ * (‖matrixCircleIdentity (Fin 2) T‖ + ‖matrixCircleTimeError (Δ x)‖)) /
          (1 - 2 * ‖Δ x‖) := norm_deriv_matrixCircleTimeError_le hΔ hs
      _ ≤ (2 * ‖Δ'‖ * (‖matrixCircleIdentity (Fin 2) T‖ + ‖matrixCircleTimeError (Δ x)‖)) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ ≤ (2 * ‖Δ'‖ * (‖matrixCircleIdentity (Fin 2) T‖ + ‖matrixCircleIdentity (Fin 2) T‖)) / (1 / 2) := by
        gcongr
      _ = _ := by ring
  rw [(hasDerivAt_matrixCircleTimeCoefficient hΔ hs).deriv]
  refine ((matrixCircleCoefficientOpCLM R).le_opNorm _).trans ?_
  have hA : ‖matrixCircleRightJump Δ'
      (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError (Δ x))‖ ≤
      4 * ‖matrixCircleIdentity (Fin 2) T‖ * ‖Δ'‖ := by
    refine ((matrixCircleRightJump Δ').le_opNorm _).trans ?_
    have hm := norm_matrixCircleRightJump_le Δ'
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hm
    nlinarith [norm_add_le (matrixCircleIdentity (Fin 2) T) (matrixCircleTimeError (Δ x)),
      norm_nonneg Δ', norm_nonneg (matrixCircleIdentity (Fin 2) T),
      mul_le_mul hm (norm_add_le (matrixCircleIdentity (Fin 2) T) (matrixCircleTimeError (Δ x)))
        (norm_nonneg _) (by positivity)]
  have hB : ‖matrixCircleRightJump (Δ x) (deriv (fun y => matrixCircleTimeError (Δ y)) x)‖ ≤
      4 * ‖matrixCircleIdentity (Fin 2) T‖ * ‖Δ'‖ := by
    refine ((matrixCircleRightJump (Δ x)).le_opNorm _).trans ?_
    have hm := norm_matrixCircleRightJump_le (Δ x)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hm
    have hh := mul_le_mul hm hUp (norm_nonneg _) (by positivity)
    have hp := mul_le_mul_of_nonneg_right hsmall
      (by positivity : 0 ≤ 8 * ‖matrixCircleIdentity (Fin 2) T‖ * ‖Δ'‖)
    nlinarith
  have hn := norm_matrixCircleCoefficientOpCLM_le (T := T) R
  have ht := (norm_add_le _ _).trans (add_le_add hA hB)
  have hh := mul_le_mul hn ht (norm_nonneg _) (by positivity)
  nlinarith

/-- The actual matching jump has a first contour coefficient whose real-time
derivative obeys C·rho(a,1,x) uniformly for small positive x. -/
theorem exists_matchingCircleTimeCoefficientFamily {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hAdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1) :
    ∃ (Δ : ℝ → MatrixCircleLInf (Fin 2) T) (K : ℝ), 0 < K ∧
      (∀ y ∈ Ioc (0 : ℝ) R, ∀ i j,
        (Δ y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => relativeCircleJump A a y R t i j) ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ),
        rhCircleError R (Δ x) (matrixCircleTimeError (Δ x)) ∧
        HasDerivAt (fun y => matrixCircleTimeCoefficient R (Δ y))
          (deriv (fun y => matrixCircleTimeCoefficient R (Δ y)) x) x ∧
        ‖deriv (fun y => matrixCircleTimeCoefficient R (Δ y)) x‖ ≤ K * rho a 1 x := by
  obtain ⟨Δ, C₀, C₁, hC₀, hC₁, hRep, hNorm, hD⟩ :=
    exists_matchingCircleTimeFamily (T := T) ha hR hR₁ hA hAdet
  let K := 16 * R * (1 + ‖matrixCircleIdentity (Fin 2) T‖) * C₁
  refine ⟨Δ, K, by dsimp [K]; positivity, hRep, ?_⟩
  have hT : Tendsto (fun x => C₀ * matchingRate a x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_matchingRate_zero ha).const_mul C₀
  have hcap : 0 < min R (Real.exp (-1)) := lt_min hR (Real.exp_pos _)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hcap),
    hT.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hx hxc hsmall
  have hx' : x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))) := ⟨hx, hxc⟩
  have hxR : x ∈ Ioc (0 : ℝ) R := ⟨hx, hxc.le.trans (min_le_left _ _)⟩
  have hs : 2 * ‖Δ x‖ ≤ 1 / 2 := by linarith [hNorm x hxR]
  have hs' : 2 * ‖Δ x‖ < 1 := by linarith
  have hd := (hD x hx').1
  refine ⟨rhCircleError_matrixCircleTimeError hR _ hs',
    (hasDerivAt_matrixCircleTimeCoefficient hd hs').differentiableAt.hasDerivAt, ?_⟩
  calc
    _ ≤ 16 * |R| * ‖matrixCircleIdentity (Fin 2) T‖ * ‖deriv Δ x‖ :=
      norm_deriv_matrixCircleTimeCoefficient_le hd hs
    _ ≤ 16 * R * (1 + ‖matrixCircleIdentity (Fin 2) T‖) * (C₁ * rho a 1 x) := by
      rw [abs_of_pos hR]
      gcongr
      · exact le_add_of_nonneg_left zero_le_one
      · exact (hD x hx').2
    _ = K * rho a 1 x := by dsimp [K]; ring

/-- Every admissible real Bessel shape supplies the actual first circle
coefficient derivative estimate, including integer orders. -/
theorem exists_besselMatchingCircleTimeCoefficientFamily {a R : ℝ}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) :
    ∃ (A : ℂ → RHMatrix) (Δ : ℝ → MatrixCircleLInf (Fin 2) T) (K : ℝ),
      AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧ 0 < K ∧
      EqOn (besselThetaModel a) (rhLocalTheta A a 0) (Metric.ball 0 1 ∩ Complex.slitPlane) ∧
      (∀ y ∈ Ioc (0 : ℝ) R, ∀ i j,
        (Δ y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => besselModelCircleJump A a y R t i j) ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ),
        rhCircleError R (Δ x) (matrixCircleTimeError (Δ x)) ∧
        HasDerivAt (fun y => matrixCircleTimeCoefficient R (Δ y))
          (deriv (fun y => matrixCircleTimeCoefficient R (Δ y)) x) x ∧
        ‖deriv (fun y => matrixCircleTimeCoefficient R (Δ y)) x‖ ≤ K * rho a 1 x := by
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  obtain ⟨Δ, K, hK, hRep, hCoeff⟩ := exists_matchingCircleTimeCoefficientFamily (T := T) ha hR hR₁ hA hdet
  refine ⟨A, Δ, K, hA, hK, he, ?_, hCoeff⟩
  intro y hy i j
  have hEq : besselModelCircleJump (T := T) A a y R = relativeCircleJump A a y R := by
    funext t
    simp only [besselModelCircleJump, relativeCircleJump]
    split_ifs with hz
    · rw [he hz]
    · rfl
  simpa only [hEq] using hRep y hy i j

end PainleveOrthogonalSymplectic
end
