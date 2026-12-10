module

public import PainleveOrthogonalSymplectic.RHModelGlobal
public import PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient
import Mathlib.Tactic

/-! Uniform differentiated model normalization remainders from the physical circle
Cauchy reconstruction, with the actual zero-time Bessel expansion. -/

open Filter Set MeasureTheory Complex
open scoped Topology ContDiff Matrix Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]

private theorem rhCircleCoefficient_eq_op (R : ℝ) (f : MatrixCircleL2 (Fin 2) T) :
    rhCircleCauchyCoefficientCLM T R f = matrixCircleCoefficientOpCLM R f := by
  ext i j
  rw [rhCircleCauchyCoefficientCLM_apply, matrixCircleCoefficientOpCLM_apply,
    matrixCircleCauchyCoefficientCLM_apply]

/-- The exterior model remainder depends linearly on its physical `L²` density. -/
def modelExteriorRemainderCLM (R : ℝ) (z : ℂ) (Z : RHMatrix) :
    MatrixCircleL2 (Fin 2) T →L[ℂ] RHMatrix :=
  (((ContinuousLinearMap.mul ℂ RHMatrix).flip Z).comp (rhCircleCauchyEvaluationCLM T R z)) -
    z⁻¹ • matrixCircleCoefficientOpCLM R

@[simp] theorem modelExteriorRemainderCLM_apply (R : ℝ) (z : ℂ) (Z : RHMatrix)
    (f : MatrixCircleL2 (Fin 2) T) :
    modelExteriorRemainderCLM R z Z f =
      rhCircleCauchyEvaluationCLM T R z f * Z - z⁻¹ • matrixCircleCoefficientOpCLM R f := rfl

/-- The exact decomposition retaining both powers of the inverse spectral radius. -/
theorem modelExteriorRemainderCLM_decomposition (R : ℝ) (z : ℂ) (Z : RHMatrix)
    (f : MatrixCircleL2 (Fin 2) T) :
    modelExteriorRemainderCLM R z Z f =
      (rhCircleCauchyEvaluationCLM T R z f - z⁻¹ • matrixCircleCoefficientOpCLM R f) * Z +
        z⁻¹ • (matrixCircleCoefficientOpCLM R f * (Z - 1)) := by
  rw [modelExteriorRemainderCLM_apply, ← smul_mul_assoc]
  noncomm_ring

/-- Quantitative physical Cauchy estimate for the entire exterior output functional. -/
theorem norm_modelExteriorRemainderCLM_apply_le {R M H : ℝ} (hR : 0 < R)
    (_hM : 0 ≤ M) (_hH : 0 ≤ H) {z : ℂ} (hz : 2 * R ≤ ‖z‖) {Z : RHMatrix}
    (hZ : ‖Z‖ ≤ M) (hZI : ‖Z - 1‖ ≤ H / ‖z‖) (f : MatrixCircleL2 (Fin 2) T) :
    ‖modelExteriorRemainderCLM R z Z f‖ ≤
      ((4 * R ^ 2 * M + 2 * R * H) / ‖z‖ ^ 2) * ‖f‖ := by
  have hzpos : 0 < ‖z‖ := (by positivity : 0 < 2 * R).trans_le hz
  have hrem := norm_rhCircleCauchyEvaluationCLM_remainder_le hR f hz
  rw [rhCircleCoefficient_eq_op] at hrem
  have hCoeff : ‖matrixCircleCoefficientOpCLM R f‖ ≤ 2 * R * ‖f‖ := by
    exact ((matrixCircleCoefficientOpCLM R).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (by simpa only [abs_of_pos hR] using
        norm_matrixCircleCoefficientOpCLM_le (T := T) R) (norm_nonneg f))
  rw [modelExteriorRemainderCLM_decomposition]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ (‖rhCircleCauchyEvaluationCLM T R z f - z⁻¹ • matrixCircleCoefficientOpCLM R f‖ * ‖Z‖) +
        ‖z⁻¹‖ * (‖matrixCircleCoefficientOpCLM R f‖ * ‖Z - 1‖) := by
      exact add_le_add (norm_mul_le _ _) ((norm_smul _ _).le.trans
        (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)))
    _ ≤ (((4 * R ^ 2 / ‖z‖ ^ 2) * ‖f‖) * M) +
        ‖z⁻¹‖ * ((2 * R * ‖f‖) * (H / ‖z‖)) := by
      apply add_le_add
      · exact mul_le_mul hrem hZ (norm_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul hCoeff hZI (norm_nonneg _) (by positivity))
          (norm_nonneg _)
    _ = _ := by rw [norm_inv]; field_simp

theorem norm_modelExteriorRemainderCLM_le {R M H : ℝ} (hR : 0 < R)
    (hM : 0 ≤ M) (hH : 0 ≤ H) {z : ℂ} (hz : 2 * R ≤ ‖z‖) {Z : RHMatrix}
    (hZ : ‖Z‖ ≤ M) (hZI : ‖Z - 1‖ ≤ H / ‖z‖) :
    ‖modelExteriorRemainderCLM (T := T) R z Z‖ ≤
      (4 * R ^ 2 * M + 2 * R * H) / ‖z‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact norm_modelExteriorRemainderCLM_apply_le hR hM hH hz hZ hZI

/-- The actual zero-time model gives uniform exterior bounds needed by the linear output. -/
theorem exists_besselNormalized_exterior_bounds {a : ℝ} (ha : -1 < a) :
    ∃ S B H M : ℝ, 0 < S ∧ 1 ≤ S ∧ 0 < B ∧ 0 < H ∧ 0 < M ∧
      ∀ z ∈ rhDomain, S ≤ ‖z‖ →
        ‖besselZeroModel a z * rhInfinityNormalizer z - 1 -
          z⁻¹ • besselZeroFirstCoefficient a‖ ≤ B / ‖z‖ ^ 2 ∧
        ‖besselZeroModel a z * rhInfinityNormalizer z - 1‖ ≤ H / ‖z‖ ∧
        ‖besselZeroModel a z * rhInfinityNormalizer z‖ ≤ M := by
  obtain ⟨S₀, B, hS₀, hB, hBound⟩ := (besselZeroModel_modelRH ha).infinity
  let H := B + ‖besselZeroFirstCoefficient a‖
  refine ⟨max S₀ 1, B, H, 1 + H, by positivity, le_max_right _ _, hB,
    by dsimp [H]; positivity, by dsimp [H]; positivity, ?_⟩
  intro z hz hlarge
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hlarge
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hrem := hBound z hz ((le_max_left _ _).trans hlarge)
  have hZI : ‖besselZeroModel a z * rhInfinityNormalizer z - 1‖ ≤ H / ‖z‖ := by
    calc
      _ ≤ ‖besselZeroModel a z * rhInfinityNormalizer z - 1 - z⁻¹ • besselZeroFirstCoefficient a‖ +
          ‖z⁻¹ • besselZeroFirstCoefficient a‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (besselZeroModel a z * rhInfinityNormalizer z - 1 - z⁻¹ • besselZeroFirstCoefficient a)
          (z⁻¹ • besselZeroFirstCoefficient a)
      _ ≤ B / ‖z‖ ^ 2 + ‖z⁻¹ • besselZeroFirstCoefficient a‖ := add_le_add hrem le_rfl
      _ = B / ‖z‖ ^ 2 + ‖besselZeroFirstCoefficient a‖ / ‖z‖ := by
        rw [norm_smul, norm_inv]
        ring
      _ ≤ H / ‖z‖ := by
        dsimp [H]
        have hsq : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
        have hh := div_le_div_of_nonneg_left hB.le hzpos hsq
        simpa only [add_div] using add_le_add hh (le_refl (‖besselZeroFirstCoefficient a‖ / ‖z‖))
  refine ⟨hrem, hZI, ?_⟩
  calc
    _ ≤ ‖besselZeroModel a z * rhInfinityNormalizer z - 1‖ + ‖(1 : RHMatrix)‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (besselZeroModel a z * rhInfinityNormalizer z - 1) (1 : RHMatrix)
    _ ≤ H / ‖z‖ + 1 := by simpa only [norm_one] using add_le_add hZI (le_refl ‖(1 : RHMatrix)‖)
    _ ≤ 1 + H := by
      have hH : 0 ≤ H := by dsimp [H]; positivity
      have hh := div_le_self hH hz1
      linarith

private theorem iteratedDeriv_spectralCLM_comp (L : MatrixCircleL2 (Fin 2) T →L[ℂ] RHMatrix)
    {f : ℝ → MatrixCircleL2 (Fin 2) T} {x : ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f x) :
    iteratedDeriv k (fun y => L (f y)) x = L (iteratedDeriv k f x) := by
  let K := L.restrictScalars ℝ
  change iteratedDeriv k (K ∘ f) x = K (iteratedDeriv k f x)
  simp only [iteratedDeriv_eq_iteratedFDeriv, K.iteratedFDeriv_comp_left hf le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-- The normalized first-order remainder for a parameter family of actual model solutions. -/
def modelNormalizationRemainder (Ψ : ℝ → ℂ → RHMatrix) (C : ℝ → RHMatrix)
    (x : ℝ) (z : ℂ) : RHMatrix :=
  Ψ x z * rhInfinityNormalizer z - 1 - z⁻¹ • C x

/-- Uniform differentiated physical `|ξ|⁻²` normalization, for any actual model family.
No time-differentiability, Lax equation, or differentiated infinity estimate is a premise.
The positive interval and spectral cutoff work simultaneously for every derivative order. -/
theorem modelRH_uniform_spectral_time_jet_remainder {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ ε S : ℝ, 0 < ε ∧ 0 < S ∧
      ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ z ∈ rhDomain, S ≤ ‖z‖ →
        ∀ x ∈ Ioc (0 : ℝ) ε,
          ‖iteratedDeriv k (fun y => modelNormalizationRemainder Ψ C y z) x‖ ≤
            K * rho a k x / ‖z‖ ^ 2 := by
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  let R : ℝ := 1 / 2
  have hR : 0 < R := by norm_num [R]
  have hR₁ : R < 1 := by norm_num [R]
  obtain ⟨A, hA, hAdet, hAMatch⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  obtain ⟨D, hRep⟩ := exists_matrixCircleMatchingDefectFamily (T := 2 * Real.pi) ha hR hR₁ hA
  have hRel : ∀ x > (0 : ℝ), ∀ i j,
      (D x i j : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => relativeCircleJump A a x R t i j := by
    intro x hx i j
    exact (hRep x hx i j).trans
      (relativeCircleJump_ae_eq_rhMatchingExtension_entry ha hx.le hR hR₁ hA i j).symm
  obtain ⟨B₀, hB₀, hNear⟩ := exists_norm_localThetaCircleError (T := 2 * Real.pi) ha hR hR₁ hA hAdet
  have hRate : Tendsto (fun x => B₀ * matchingRate a x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_matchingRate_zero ha).const_mul B₀
  have hSmallNear : ∀ᶠ x in 𝓝[>] (0 : ℝ), 2 * ‖D x‖ ≤ 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin, hNear,
      hRate.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hx hNear hRate
    obtain ⟨D₀, hD₀Rep, hD₀Norm, _, _⟩ := hNear
    have hEq : D x = D₀ := by
      funext i j
      apply Lp.ext
      exact (hRel x hx i j).trans (hD₀Rep i j).symm
    rw [hEq]
    linarith
  obtain ⟨r, hr, hrsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hSmallNear
  let δ := min r (min (min R (Real.exp (-1))) 1)
  have hδ : 0 < δ := lt_min hr (lt_min (lt_min hR (Real.exp_pos _)) zero_lt_one)
  have hwin {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) δ) :
      x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))) :=
    ⟨hx.1, hx.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hs (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) δ) : 0 < x ∧ x ≤ 1 :=
    ⟨hx.1, hx.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsmall (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) δ) : 2 * ‖D x‖ ≤ 1 / 2 :=
    hrsub ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have hCont : ContDiffOn ℝ ∞ D (Ioi 0) :=
    contDiffOn_matrixCircleLInf_actualMatchingDefect ha hR hR₁ hA hRep
  have hD (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) δ) : ContDiffAt ℝ ∞ D x :=
    hCont.contDiffAt (Ioi_mem_nhds hx.1)
  have hCircle : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro z hz
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hz]
  obtain ⟨_, _, hHigher⟩ := matchingCircleLInf_higher_time_jets ha hR (hA.continuousOn.mono hCircle)
    (fun x hx => hRel x hx.1)
  have hDB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) δ,
      ‖iteratedDeriv k D x‖ ≤ K * rho a k x := by
    intro k
    cases k with
    | zero =>
      refine ⟨1, zero_lt_one, fun x hx => ?_⟩
      simp only [iteratedDeriv_zero, one_mul]
      linarith [hsmall x hx, rho_one_le a 0 hx.1.le]
    | succ k =>
      obtain ⟨K, hK, hKB⟩ := hHigher k
      exact ⟨K, hK, fun x hx => (hKB x (hwin hx)).2⟩
  obtain ⟨_, heB, _⟩ := exists_matrixCircleTimeCoefficient_higher_rho_bounds
    (R := R) ha hs hD hsmall hDB
  let e : ℝ → MatrixCircleL2 (Fin 2) (2 * Real.pi) := fun x => matrixCircleTimeDensity (D x)
  have heSmooth (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) δ) : ContDiffAt ℝ ∞ e x :=
    contDiffAt_matrixCircleTimeDensity (hD x hx) (lt_of_le_of_lt (hsmall x hx) (by norm_num))
  have hReconstruction := exists_modelRH_of_matching_defect_with_evaluation ha hR hR₁ hA hAdet hAMatch D hRep
  have hExterior (x : ℝ) (hx : 0 < x) (z : ℂ) (hz : z ∈ rhDomain) (hzR : R < ‖z‖) :
      modelNormalizationRemainder Ψ C x z =
        (besselZeroModel a z * rhInfinityNormalizer z - 1 - z⁻¹ • besselZeroFirstCoefficient a) +
          modelExteriorRemainderCLM R z (besselZeroModel a z * rhInfinityNormalizer z) (e x) := by
    obtain ⟨Φ, hΦ, _, hOut⟩ := hReconstruction x hx
    have hFun : Φ = Ψ x := hΦ.function_unique (hModel x hx)
    have hCoeff := hΦ.coefficient_unique (hModel x hx)
    have hΨ : Ψ x z * rhInfinityNormalizer z =
        (1 + rhCircleCauchyEvaluationCLM (2 * Real.pi) R z (e x)) *
          (besselZeroModel a z * rhInfinityNormalizer z) := by
      rw [← hFun, hOut z hz hzR, Matrix.mul_assoc]
    rw [modelNormalizationRemainder, hΨ, ← hCoeff, matrixCircleTimeCoefficient,
      modelExteriorRemainderCLM_apply, smul_add]
    noncomm_ring
  obtain ⟨S₀, B, H, M, hS₀, hS₁, hB, hH, hM, hZ⟩ := exists_besselNormalized_exterior_bounds ha
  let S := max S₀ (2 * R)
  let G := 4 * R ^ 2 * M + 2 * R * H
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨δ / 2, S, by positivity, hS₀.trans_le (le_max_left _ _), fun k => ?_⟩
  obtain ⟨K, hKpos, hKB⟩ := heB k
  refine ⟨B + G * K, by positivity, fun z hz hzS x hx => ?_⟩
  have hxδ : x ∈ Ioo (0 : ℝ) δ := ⟨hx.1, by linarith [hx.2]⟩
  have hz2R : 2 * R ≤ ‖z‖ := (le_max_right _ _).trans hzS
  have hzR : R < ‖z‖ := lt_of_lt_of_le (by linarith) hz2R
  obtain ⟨hZrem, hZI, hZM⟩ := hZ z hz ((le_max_left _ _).trans hzS)
  have hEq : (fun y => modelNormalizationRemainder Ψ C y z) =ᶠ[𝓝 x]
      (fun y => (besselZeroModel a z * rhInfinityNormalizer z - 1 - z⁻¹ • besselZeroFirstCoefficient a) +
        modelExteriorRemainderCLM R z (besselZeroModel a z * rhInfinityNormalizer z) (e y)) :=
    eventually_of_mem (Ioi_mem_nhds hx.1) (fun y hy => hExterior y hy z hz hzR)
  have hL : ‖modelExteriorRemainderCLM R z (besselZeroModel a z * rhInfinityNormalizer z)
      (iteratedDeriv k e x)‖ ≤ G * K * rho a k x / ‖z‖ ^ 2 := by
    calc
      _ ≤ (G / ‖z‖ ^ 2) * ‖iteratedDeriv k e x‖ :=
        norm_modelExteriorRemainderCLM_apply_le hR hM.le hH.le hz2R hZM hZI _
      _ ≤ (G / ‖z‖ ^ 2) * (K * rho a k x) :=
        mul_le_mul_of_nonneg_left (hKB x hxδ) (by positivity)
      _ = _ := by ring
  rw [hEq.iteratedDeriv_eq k]
  by_cases hk : k = 0
  · subst k
    simp only [iteratedDeriv_zero] at hL ⊢
    refine (norm_add_le _ _).trans ((add_le_add hZrem hL).trans ?_)
    have hρ := rho_one_le a 0 hx.1.le
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg ‖z‖)
    nlinarith
  · rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hk),
      iteratedDeriv_spectralCLM_comp _ ((heSmooth x hxδ).of_le (by simp))]
    exact hL.trans (div_le_div_of_nonneg_right (by nlinarith [rho_nonneg a k hx.1.le]) (sq_nonneg ‖z‖))

/-- Unconditional simultaneous version of (112) for the actual model, over the full
admissible shape range. The sole input is `a > -1`. -/
theorem exists_modelRH_uniform_spectral_time_jets {a : ℝ} (ha : -1 < a) :
    ∃ (Ψ : ℝ → ℂ → RHMatrix) (C : ℝ → RHMatrix),
      (∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) ∧
      ∃ ε S : ℝ, 0 < ε ∧ 0 < S ∧
        ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ z ∈ rhDomain, S ≤ ‖z‖ →
          ∀ x ∈ Ioc (0 : ℝ) ε,
            ‖iteratedDeriv k (fun y => modelNormalizationRemainder Ψ C y z) x‖ ≤
              K * rho a k x / ‖z‖ ^ 2 := by
  obtain ⟨C, hSmooth, hC⟩ := exists_modelRH_coefficient_smooth ha
  let Ψ (x : ℝ) : ℂ → RHMatrix := if hx : 0 < x then (hC x hx).choose else 0
  have hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x) := by
    intro x hx
    simpa only [Ψ, dite_eq_left hx] using (hC x hx).choose_spec
  exact ⟨Ψ, C, hModel, modelRH_uniform_spectral_time_jet_remainder ha hModel⟩

end PainleveOrthogonalSymplectic
