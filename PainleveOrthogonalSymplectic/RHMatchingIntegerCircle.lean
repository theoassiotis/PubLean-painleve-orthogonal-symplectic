module

public import PainleveOrthogonalSymplectic.BesselIntegerMatching
public import PainleveOrthogonalSymplectic.RHMatchingCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Actual integer Bessel specialization of the small-time matching circle.
The endpoint m=0 retains its logarithmic matching rate. -/

open Filter MeasureTheory Set
open scoped Classical Topology ENNReal Matrix Matrix.Norms.Operator


@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The actual integer Bessel sector matrix supplies a time-independent
analytic determinant-one local prefactor. -/
theorem exists_besselThetaInteger_eq_rhLocalTheta (m : ℕ) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) ∧
      EqOn (besselThetaInteger m) (rhLocalTheta A (m : ℝ) 0)
        (Metric.ball 0 1 ∩ Complex.slitPlane) := by
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaInteger_origin_factor_det_one m
  exact ⟨A, hA, fun ξ _ => hdet ξ, he⟩

/-- Equation (41) for the actual integer Bessel denominator, including the
logarithmic endpoint m=0. The same prefactor works for all small positive times. -/
theorem exists_norm_besselThetaInteger_matchingJump_le {R : ℝ} (m : ℕ)
    (hR : 0 < R) (hR₁ : R < 1) :
    ∃ (A : ℂ → RHMatrix) (C : ℝ), AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) ∧ 0 < C ∧
      ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane → ∀ x ∈ Ioc (0 : ℝ) R,
        ‖rhQuotient (rhLocalTheta A (m : ℝ) x ξ) (besselThetaInteger m ξ) - 1‖ ≤
          C * max x (x ^ ((m : ℝ) + 1) * |Real.log x|) := by
  have ha : -1 < (m : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaInteger_eq_rhLocalTheta m
  obtain ⟨C, hC, hBound⟩ := exists_norm_rhLocalTheta_matchingJump_le ha hR hR₁ hA hdet
  refine ⟨A, 2 * C, hA, hdet, by positivity, ?_⟩
  intro ξ hξ hslit x hx
  have hBall : ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, Metric.mem_sphere.mp hξ]
    exact hR₁
  rw [he ⟨hBall, hslit⟩]
  refine (hBound ξ hξ hslit x hx).trans ?_
  change C * matchingRate (m : ℝ) x ≤ _
  have hm : isNonnegativeInteger (m : ℝ) := ⟨m, rfl⟩
  simpa only [ite_eq_left hm, mul_comm (2 : ℝ) C, mul_assoc] using
    mul_le_mul_of_nonneg_left (matchingRate_le_paper (m : ℝ) hx.1) hC.le

/-- Equation (42), uniformly in spectral position for every actual time jet. -/
theorem exists_norm_iteratedDeriv_besselThetaInteger_matchingJump_le {R : ℝ} (m : ℕ)
    (hR : 0 < R) (hR₁ : R < 1) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) ∧ ∀ k : ℕ, ∃ C > (0 : ℝ),
        ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
          ∀ x ∈ Ioc (0 : ℝ) (min R (Real.exp (-1))),
            ‖iteratedDeriv k (fun y : ℝ => rhQuotient
              (rhLocalTheta A (m : ℝ) y ξ) (besselThetaInteger m ξ)) x‖ ≤
                C * rho (m : ℝ) k x := by
  have ha : -1 < (m : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaInteger_eq_rhLocalTheta m
  have hsub : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro ξ hξ
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hξ]
  refine ⟨A, hA, hdet, fun k => ?_⟩
  obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_rhLocalTheta_matchingJump_le
    ha hR (hA.continuousOn.mono hsub) k
  refine ⟨C, hC, fun ξ hξ hslit x hx => ?_⟩
  rw [he ⟨hsub hξ, hslit⟩]
  exact hBound ξ hξ hslit x hx

theorem tendsto_matchingRate_zero {a : ℝ} (ha : -1 < a) :
    Tendsto (matchingRate a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  change Tendsto (fun x : ℝ => if a = 0 then x * (1 + |Real.log x|)
    else x ^ (min 1 (a + 1) : ℝ)) (𝓝[>] 0) (𝓝 0)
  by_cases h0 : a = 0
  · subst a
    have hlog : Tendsto (fun x : ℝ => x * |Real.log x|) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).abs
      have he : (fun x : ℝ => |Real.log x * x ^ (1 : ℝ)|) =ᶠ[𝓝[>] 0]
          fun x => x * |Real.log x| := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [Real.rpow_one, abs_mul, abs_of_pos (show 0 < x from hx)]
        ring
      have h' : Tendsto (fun x : ℝ => |Real.log x * x ^ (1 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
        simpa only [abs_zero] using h
      exact h'.congr' he
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [matchingRate, ite_true, mul_add, mul_one, zero_add] using hid.add hlog
  · have hq : 0 < min 1 (a + 1) := lt_min zero_lt_one (by linarith)
    have h := (Real.continuousAt_rpow_const 0 (min 1 (a + 1)) (Or.inr hq.le)).tendsto
    simpa only [matchingRate, ite_eq_right h0, Real.zero_rpow hq.ne'] using
      h.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))

/-- The circle error is specified by its actual singular-integral equation,
its exact additive jump, and its strong radial L² traces. -/
def rhCircleError {T : ℝ} [Fact (0 < T)] (R : ℝ)
    (Δ : MatrixCircleLInf (Fin 2) T) (u : MatrixCircleL2 (Fin 2) T) : Prop :=
  u = matrixCircleCauchyMinus (Fin 2) T
    (matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u)) ∧
  let Rminus := matrixCircleIdentity (Fin 2) T + u
  let e := matrixCircleRightJump Δ Rminus
  let Rplus := matrixCircleIdentity (Fin 2) T + matrixCircleCauchyPlus (Fin 2) T e
  let radial := fun r => matrixCircleIdentity (Fin 2) T +
    matrixCircleCauchyAtRadius (Fin 2) T R r e
  Rplus - Rminus = e ∧
    Tendsto radial (𝓝[<] R) (𝓝 Rminus) ∧ Tendsto radial (𝓝[>] R) (𝓝 Rplus)

theorem existsUnique_rhCircleError {T : ℝ} [Fact (0 < T)] {R : ℝ}
    (hR : 0 < R) (Δ : MatrixCircleLInf (Fin 2) T) (hΔ : 2 * ‖Δ‖ < 1) :
    ∃! u : MatrixCircleL2 (Fin 2) T, rhCircleError R Δ u := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_matrixCircleSmallNormSolution Δ (by simpa using hΔ)
  refine ⟨u, ⟨hu, matrixCircleSmallNorm_boundaryJump Δ hu,
    matrixCircleSmallNorm_boundaryLimits hR Δ hu⟩, fun v hv => huniq v hv.1⟩

/-- A generic analytic determinant-one prefactor has a genuinely small circle
jump for every admissible real shape, with a unique normalized L² error. -/
theorem existsUnique_localThetaCircleError {T : ℝ} [Fact (0 < T)]
    {a R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hdet : ∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Δ : MatrixCircleLInf (Fin 2) T,
      (∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => relativeCircleJump A a x R t i j) ∧
      (2 : ℝ) * ‖Δ‖ < 1 ∧ ∃! u : MatrixCircleL2 (Fin 2) T, rhCircleError R Δ u := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_rhLocalTheta_matchingJump_le ha hR hR₁ hA hdet
  have hT : Tendsto (fun x => C * matchingRate a x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_matchingRate_zero ha).const_mul C
  have hnear : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < R := nhdsWithin_le_nhds (Iio_mem_nhds hR)
  filter_upwards [self_mem_nhdsWithin, hnear,
    hT.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with x hx hxR hsmall
  have hx₀ : 0 < x := hx
  have hx' : x ∈ Ioc 0 R := ⟨hx₀, hxR.le⟩
  obtain ⟨Δ, hΔ, hAe⟩ := exists_relativeCircleJump_LInf (T := T) (K := C * matchingRate a x) ha hx₀.le hR
    (mul_nonneg hC.le (by unfold matchingRate; split_ifs <;> positivity)) hA (by
      intro z hz hslit
      exact hBound z hz hslit x hx')
  have hSmall : (2 : ℝ) * ‖Δ‖ < 1 := by
    change ‖Δ‖ ≤ C * matchingRate a x at hΔ
    linarith
  exact ⟨Δ, hAe, hSmall, existsUnique_rhCircleError hR Δ hSmall⟩

/-- The actual L∞ multiplier inherits the uniform vanishing matching rate. -/
theorem exists_norm_localThetaCircleError {T : ℝ} [Fact (0 < T)]
    {a R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hdet : ∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) :
    ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Δ : MatrixCircleLInf (Fin 2) T,
      (∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => relativeCircleJump A a x R t i j) ∧
      ‖Δ‖ ≤ C * matchingRate a x ∧ (2 : ℝ) * ‖Δ‖ < 1 ∧ ∃! u : MatrixCircleL2 (Fin 2) T, rhCircleError R Δ u := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_rhLocalTheta_matchingJump_le ha hR hR₁ hA hdet
  refine ⟨C, hC, ?_⟩
  have hT : Tendsto (fun x => C * matchingRate a x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_matchingRate_zero ha).const_mul C
  have hnear : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < R := nhdsWithin_le_nhds (Iio_mem_nhds hR)
  filter_upwards [self_mem_nhdsWithin, hnear,
    hT.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with x hx hxR hsmall
  have hx₀ : 0 < x := hx
  have hx' : x ∈ Ioc 0 R := ⟨hx₀, hxR.le⟩
  obtain ⟨Δ, hΔ, hAe⟩ := exists_relativeCircleJump_LInf (T := T) (K := C * matchingRate a x) ha hx₀.le hR
    (mul_nonneg hC.le (by unfold matchingRate; split_ifs <;> positivity)) hA (by
      intro z hz hslit
      exact hBound z hz hslit x hx')
  have hSmall : (2 : ℝ) * ‖Δ‖ < 1 := by
    change ‖Δ‖ ≤ C * matchingRate a x at hΔ
    linarith
  exact ⟨Δ, hAe, hΔ, hSmall, existsUnique_rhCircleError hR Δ hSmall⟩

/-- Equations (40)–(43) for the actual integer Bessel model, including m=0. -/
theorem existsUnique_integerBesselCircleSmallNorm {T : ℝ} [Fact (0 < T)]
    {R : ℝ} (m : ℕ) (hR : 0 < R) (hR₁ : R < 1) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) ∧
      EqOn (besselThetaInteger m) (rhLocalTheta A (m : ℝ) 0)
        (Metric.ball 0 1 ∩ Complex.slitPlane) ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Δ : MatrixCircleLInf (Fin 2) T,
        (∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => relativeCircleJump A (m : ℝ) x R t i j) ∧
        (2 : ℝ) * ‖Δ‖ < 1 ∧ ∃! u : MatrixCircleL2 (Fin 2) T, rhCircleError R Δ u := by
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaInteger_eq_rhLocalTheta m
  exact ⟨A, hA, hdet, he, existsUnique_localThetaCircleError (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)) hR hR₁ hA hdet⟩

/-- Quantitative control of the unique L² error by the actual jump multiplier. -/
theorem norm_rhCircleError_le {T : ℝ} [Fact (0 < T)] {R : ℝ}
    {Δ : MatrixCircleLInf (Fin 2) T} {u : MatrixCircleL2 (Fin 2) T}
    (hΔ : 2 * ‖Δ‖ < 1) (hu : rhCircleError R Δ u) :
    ‖u‖ ≤ (2 * ‖Δ‖ * ‖matrixCircleIdentity (Fin 2) T‖) / (1 - 2 * ‖Δ‖) := by
  have hb : ‖u‖ ≤ 2 * ‖Δ‖ * (‖matrixCircleIdentity (Fin 2) T‖ + ‖u‖) := by
    calc
      ‖u‖ = ‖matrixCircleCauchyMinus (Fin 2) T
          (matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u))‖ := congrArg norm hu.1
      _ ≤ ‖matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_matrixCircleCauchyMinus_le (ι := Fin 2) (T := T)))
      _ ≤ ‖matrixCircleRightJump Δ‖ * ‖matrixCircleIdentity (Fin 2) T + u‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * ‖Δ‖ * (‖matrixCircleIdentity (Fin 2) T‖ + ‖u‖) := by
        have hb := norm_matrixCircleRightJump_le Δ
        simp only [Fintype.card_fin, Nat.cast_ofNat] at hb
        exact mul_le_mul hb (norm_add_le _ _) (norm_nonneg _) (by positivity)
  exact (le_div_iff₀ (by linarith : 0 < 1 - 2 * ‖Δ‖)).mpr (by nlinarith)

/-- The normalized L² error is of the same vanishing order as the circle jump. -/
theorem exists_norm_localThetaCircleError_rate {T : ℝ} [Fact (0 < T)]
    {a R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hdet : ∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) :
    ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Δ : MatrixCircleLInf (Fin 2) T,
      (∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => relativeCircleJump A a x R t i j) ∧
      (2 : ℝ) * ‖Δ‖ < 1 ∧
      (∃! u : MatrixCircleL2 (Fin 2) T, rhCircleError R Δ u) ∧
      ∀ u : MatrixCircleL2 (Fin 2) T, rhCircleError R Δ u → ‖u‖ ≤ C * matchingRate a x := by
  obtain ⟨C, hC, hNear⟩ := exists_norm_localThetaCircleError (T := T) ha hR hR₁ hA hdet
  have hT : Tendsto (fun x => C * matchingRate a x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_matchingRate_zero ha).const_mul C
  refine ⟨4 * C * (1 + ‖matrixCircleIdentity (Fin 2) T‖), by positivity, ?_⟩
  filter_upwards [hNear, self_mem_nhdsWithin,
    hT.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hx hx₀ hquarter
  obtain ⟨Δ, hAe, hΔ, hSmall, hUnique⟩ := hx
  refine ⟨Δ, hAe, hSmall, hUnique, fun u hu => ?_⟩
  have hden : (1 : ℝ) / 2 ≤ 1 - 2 * ‖Δ‖ := by linarith
  have hxpos : 0 < x := hx₀
  have hrate : 0 ≤ matchingRate a x := by
    unfold matchingRate
    split_ifs <;> positivity
  calc
    ‖u‖ ≤ (2 * ‖Δ‖ * ‖matrixCircleIdentity (Fin 2) T‖) / (1 - 2 * ‖Δ‖) :=
      norm_rhCircleError_le hSmall hu
    _ ≤ (2 * ‖Δ‖ * ‖matrixCircleIdentity (Fin 2) T‖) / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 4 * ‖Δ‖ * ‖matrixCircleIdentity (Fin 2) T‖ := by ring
    _ ≤ 4 * (C * matchingRate a x) * (1 + ‖matrixCircleIdentity (Fin 2) T‖) := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    _ = 4 * C * (1 + ‖matrixCircleIdentity (Fin 2) T‖) * matchingRate a x := by ring

/-- The actual zero-time model for every admissible real shape: the removable
integer K value is selected exactly at nonnegative integers. -/
def besselThetaModel (a : ℝ) (ξ : ℂ) : RHMatrix :=
  if h : isNonnegativeInteger a then besselThetaInteger (Classical.choose h) ξ
  else besselThetaNoninteger a ξ

@[simp] theorem besselThetaModel_natCast (m : ℕ) :
    besselThetaModel (m : ℝ) = besselThetaInteger m := by
  have hm : isNonnegativeInteger (m : ℝ) := ⟨m, rfl⟩
  have hc : Classical.choose hm = m := by
    have h := Classical.choose_spec hm
    exact_mod_cast h.symm
  funext ξ
  simp only [besselThetaModel, dite_eq_left hm, hc]

private theorem sine_ne_zero_of_not_integer {a : ℝ} (ha : -1 < a)
    (hn : ¬ isNonnegativeInteger a) :
    Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0 := by
  intro hs
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heC : (a : ℂ) = (k : ℂ) :=
    mul_left_cancel₀ hp (hk.trans (mul_comm _ _))
  have he : a = (k : ℝ) := by exact_mod_cast heC
  have hki : (-1 : ℤ) < k := by exact_mod_cast (he ▸ ha)
  have hk₀ : 0 ≤ k := by omega
  apply hn
  refine ⟨k.toNat, ?_⟩
  exact he.trans (by exact_mod_cast (Int.toNat_of_nonneg hk₀).symm)

/-- Every real shape a>-1 has the actual analytic determinant-one Bessel
prefactor; no determinant hypothesis is supplied by the caller. -/
theorem exists_besselThetaModel_eq_rhLocalTheta {a : ℝ} (ha : -1 < a) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) ∧
      EqOn (besselThetaModel a) (rhLocalTheta A a 0)
        (Metric.ball 0 1 ∩ Complex.slitPlane) := by
  by_cases hn : isNonnegativeInteger a
  · obtain ⟨m, rfl⟩ := hn
    simpa only [besselThetaModel_natCast] using exists_besselThetaInteger_eq_rhLocalTheta m
  · simpa only [Set.EqOn, besselThetaModel, dite_eq_right hn] using
      exists_besselThetaNoninteger_eq_rhLocalTheta ha (sine_ne_zero_of_not_integer ha hn)

/-- The actual all-shape Bessel sector matrix has determinant one. -/
theorem det_besselThetaModel {a : ℝ} (ha : -1 < a) {ξ : ℂ} (hξ : ξ ≠ 0) :
    (besselThetaModel a ξ).det = 1 := by
  by_cases hn : isNonnegativeInteger a
  · obtain ⟨m, rfl⟩ := hn
    rw [besselThetaModel_natCast]
    exact det_besselThetaInteger m hξ
  · have hs := sine_ne_zero_of_not_integer ha hn
    have hp : ξ ^ ((a : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
    simp only [besselThetaModel, dite_eq_right hn,
      besselThetaNoninteger_eq_regular_mul a hξ hs, Matrix.det_mul,
      det_besselThetaRegular a ξ hs, det_rhDiagonal, det_rhUpper, det_rhSectorFactor,
      show -(a : ℂ) / 2 = -((a : ℂ) / 2) by ring, Complex.cpow_neg,
      mul_inv_cancel₀ hp, mul_one]

/-- The actual all-shape Bessel matching perturbation on the circle. -/
def besselModelCircleJump {T : ℝ} (A : ℂ → RHMatrix) (a x R : ℝ)
    (t : AddCircle T) : RHMatrix :=
  let z := circleRadialPoint R t
  if z ∈ Metric.ball 0 1 ∩ Complex.slitPlane then
    rhQuotient (rhLocalTheta A a x z) (besselThetaModel a z) - 1 else 0

private theorem besselModelCircleJump_eq_relative {a : ℝ} {A : ℂ → RHMatrix}
    (he : EqOn (besselThetaModel a) (rhLocalTheta A a 0)
      (Metric.ball 0 1 ∩ Complex.slitPlane)) {T : ℝ} (x R : ℝ) :
    besselModelCircleJump (T := T) A a x R = relativeCircleJump A a x R := by
  funext t
  simp only [besselModelCircleJump, relativeCircleJump]
  split_ifs with hz
  · rw [he hz]
  · rfl

/-- Equations (41)–(43) uniformly on the matching circle for every fixed
real a>-1. A single actual Bessel prefactor supplies the norm bound, every
positive-time jet, and the unique normalized error with its strong L² jump. -/
theorem exists_besselThetaModel_matchingCircle {T : ℝ} [Fact (0 < T)]
    {a R : ℝ} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) ∧
      EqOn (besselThetaModel a) (rhLocalTheta A a 0) (Metric.ball 0 1 ∩ Complex.slitPlane) ∧
      (∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
        ∀ x ∈ Ioc (0 : ℝ) R,
          ‖rhQuotient (rhLocalTheta A a x ξ) (besselThetaModel a ξ) - 1‖ ≤
            C * max x (if isNonnegativeInteger a then x ^ (a + 1) * |Real.log x|
              else x ^ (a + 1))) ∧
      (∀ k : ℕ, ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
        ∀ x ∈ Ioc (0 : ℝ) (min R (Real.exp (-1))),
          ‖iteratedDeriv k (fun y : ℝ => rhQuotient
            (rhLocalTheta A a y ξ) (besselThetaModel a ξ)) x‖ ≤ C * rho a k x) ∧
      ∃ D > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Δ : MatrixCircleLInf (Fin 2) T,
        (∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => besselModelCircleJump A a x R t i j) ∧
        ‖Δ‖ ≤ D * matchingRate a x ∧ (2 : ℝ) * ‖Δ‖ < 1 ∧ ∃! u : MatrixCircleL2 (Fin 2) T, rhCircleError R Δ u := by
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  have hsub : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro ξ hξ
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hξ]
  refine ⟨A, hA, hdet, he, ?_, ?_, ?_⟩
  · obtain ⟨C, hC, hBound⟩ := exists_norm_rhLocalTheta_matchingJump_le ha hR hR₁ hA hdet
    refine ⟨2 * C, by positivity, fun ξ hξ hslit x hx => ?_⟩
    rw [he ⟨hsub hξ, hslit⟩]
    refine (hBound ξ hξ hslit x hx).trans ?_
    change C * matchingRate a x ≤ _
    rw [mul_comm (2 : ℝ) C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (matchingRate_le_paper a hx.1) hC.le
  · intro k
    obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_rhLocalTheta_matchingJump_le
      ha hR (hA.continuousOn.mono hsub) k
    refine ⟨C, hC, fun ξ hξ hslit x hx => ?_⟩
    rw [he ⟨hsub hξ, hslit⟩]
    exact hBound ξ hξ hslit x hx
  · simpa only [besselModelCircleJump_eq_relative he] using
      exists_norm_localThetaCircleError (T := T) ha hR hR₁ hA hdet

/-- The actual normalized all-shape Bessel error satisfies the vanishing
L² matching estimate, with no supplied determinant or solvability assumptions. -/
theorem exists_besselThetaModel_circleError_rate {T : ℝ} [Fact (0 < T)]
    {a R : ℝ} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) ∧
      EqOn (besselThetaModel a) (rhLocalTheta A a 0) (Metric.ball 0 1 ∩ Complex.slitPlane) ∧
      ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Δ : MatrixCircleLInf (Fin 2) T,
        (∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t => besselModelCircleJump A a x R t i j) ∧
        (2 : ℝ) * ‖Δ‖ < 1 ∧
        (∃! u : MatrixCircleL2 (Fin 2) T, rhCircleError R Δ u) ∧
        ∀ u : MatrixCircleL2 (Fin 2) T, rhCircleError R Δ u →
          ‖u‖ ≤ C * matchingRate a x := by
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  refine ⟨A, hA, hdet, he, ?_⟩
  simpa only [besselModelCircleJump_eq_relative he] using
    exists_norm_localThetaCircleError_rate (T := T) ha hR hR₁ hA hdet

end PainleveOrthogonalSymplectic
end
