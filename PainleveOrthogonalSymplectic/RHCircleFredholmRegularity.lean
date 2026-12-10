module

public import PainleveOrthogonalSymplectic.RHCompactFredholm
public import PainleveOrthogonalSymplectic.CircleFourierRegularity
import all PainleveOrthogonalSymplectic.CircleFourierRegularity
import all PainleveOrthogonalSymplectic.CircleCauchy
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Compact left parametrices and Fourier regularity of circle equations. -/

open Complex Filter Set MeasureTheory
open private translateMatrixL2 translateMatrixLInf norm_translateMatrixL2_le
  translateMatrixL2_add translateMatrixL2_identity translateMatrixL2_cauchyMinus translateMatrixL2_rightJump
  matrixCircleRightJump_add_jump norm_translateMatrixLInf_sub_le
  from PainleveOrthogonalSymplectic.CircleFourierRegularity
open scoped Topology

public section
namespace PainleveOrthogonalSymplectic
noncomputable section

/-- A compact left-parametrix error rules out unit approximate null vectors
whose continuous separating coordinates all tend to zero. No regularity of the
kernel of `A` is assumed. -/
theorem not_unit_approximate_kernel_of_compact_left_parametrix
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E →L[ℂ] F) (B : F →L[ℂ] E)
    (hK : IsCompactOperator (1 - B.comp A : E →L[ℂ] E))
    (φ : ι → E →L[ℂ] ℂ)
    (hSep : ∀ x : E, (∀ i, φ i x = 0) → x = 0)
    (x : ℕ → E) (hUnit : ∀ n, ‖x n‖ = 1)
    (hA : Tendsto (fun n => A (x n)) atTop (𝓝 0))
    (hφ : ∀ i, Tendsto (fun n => φ i (x n)) atTop (𝓝 0)) : False := by
  let K : E →L[ℂ] E := 1 - B.comp A
  obtain ⟨S, hS, hKS⟩ := hK.image_closedBall_subset_compact (1 : ℝ)
  obtain ⟨y, _, σ, hσ, hy⟩ := hS.tendsto_subseq (x := fun n => K (x n)) (fun n =>
    hKS ⟨x n, by simp [Metric.mem_closedBall, dist_zero_right, hUnit n], rfl⟩)
  have hBA : Tendsto (fun n => B (A (x (σ n)))) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using B.continuous.continuousAt.tendsto.comp (hA.comp hσ.tendsto_atTop)
  have hx : Tendsto (fun n => x (σ n)) atTop (𝓝 y) := by
    have hh := hBA.add hy
    simpa only [zero_add] using hh.congr (fun n => by simp [K])
  have hy0 : y = 0 := hSep y (fun i => tendsto_nhds_unique
    ((φ i).continuous.continuousAt.tendsto.comp hx) ((hφ i).comp hσ.tendsto_atTop))
  have hn : ‖y‖ = 1 := tendsto_nhds_unique hx.norm
    (by simpa only [hUnit] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  simp [hy0] at hn

/-- Uniform bounds for the image under an operator and for each separating
coordinate imply a uniform norm bound when the operator has a compact-error
left parametrix. Coordinates may have different bounds. -/
theorem bounded_of_compact_left_parametrix_and_coordinates
    {E F ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E →L[ℂ] F) (B : F →L[ℂ] E)
    (hK : IsCompactOperator (1 - B.comp A : E →L[ℂ] E))
    (φ : ι → E →L[ℂ] ℂ)
    (hSep : ∀ x : E, (∀ i, φ i x = 0) → x = 0)
    (x : α → E) (hA : ∃ M : ℝ, ∀ a, ‖A (x a)‖ ≤ M)
    (hφ : ∀ i, ∃ M : ℝ, ∀ a, ‖φ i (x a)‖ ≤ M) :
    ∃ M : ℝ, ∀ a, ‖x a‖ ≤ M := by
  by_contra h
  push Not at h
  choose s hs using fun n : ℕ => h ((n : ℝ) + 1)
  let c : ℕ → ℂ := fun n => ((‖x (s n)‖ : ℂ))⁻¹
  let y : ℕ → E := fun n => c n • x (s n)
  have hp (n : ℕ) : 0 < ‖x (s n)‖ := lt_trans (by positivity) (hs n)
  have hc : Tendsto c atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n => ‖x (s n)‖) atTop atTop :=
      tendsto_atTop_mono (fun n => (hs n).le)
        (by simpa only [Nat.cast_add, Nat.cast_one] using
          ((tendsto_add_atTop_iff_nat 1).2 (tendsto_natCast_atTop_atTop (R := ℝ))))
    simpa only [c, Complex.ofReal_inv, Complex.ofReal_zero, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp hnorm)
  have hu (n : ℕ) : ‖y n‖ = 1 := by
    simp only [y, c, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hp n), inv_mul_cancel₀ (ne_of_gt (hp n))]
  have hyA : Tendsto (fun n => A (y n)) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := hA
    simpa only [y, map_smul] using hc.zero_smul_isBoundedUnder_le
      (show IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖A (x (s n))‖) from
        ⟨M, by
          change ∀ᶠ n : ℕ in atTop, _
          exact Eventually.of_forall (fun n => hM (s n))⟩)
  have hyφ (i : ι) : Tendsto (fun n => φ i (y n)) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := hφ i
    simpa only [y, map_smul] using hc.zero_smul_isBoundedUnder_le
      (show IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖φ i (x (s n))‖) from
        ⟨M, by
          change ∀ᶠ n : ℕ in atTop, _
          exact Eventually.of_forall (fun n => hM (s n))⟩)
  exact not_unit_approximate_kernel_of_compact_left_parametrix A B hK φ hSep y hu hyA hyφ

section FourierCoordinates
variable {T : ℝ} [Fact (0 < T)]

/-- Continuous Fourier-coordinate functional on normalized circle `L²`. -/
def circleFourierCoordinate (n : ℤ) : CircleL2 T →L[ℂ] ℂ :=
  innerSL ℂ ((fourierBasis (T := T)) n)

@[simp] theorem circleFourierCoordinate_apply (n : ℤ) (f : CircleL2 T) :
    circleFourierCoordinate (T := T) n f = fourierCoeff f n := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply]
  rfl

/-- Fourier coordinates separate circle `L²` functions. -/
theorem eq_zero_of_circleFourierCoordinate_eq_zero (f : CircleL2 T)
    (hf : ∀ n, circleFourierCoordinate (T := T) n f = 0) : f = 0 := by
  apply (fourierBasis (T := T)).repr.injective
  apply lp.ext
  funext n
  simpa only [fourierBasis_repr, map_zero, lp.coeFn_zero, Pi.zero_apply] using (by simpa only [circleFourierCoordinate_apply] using hf n : fourierCoeff f n = 0)

/-- Each Fourier coordinate of angular difference quotients is uniformly
bounded, even when their `L²` norms have not yet been controlled. -/
theorem norm_fourierCoeff_circleL2DifferenceQuotient_le
    (f : CircleL2 T) (n : ℤ) (t : ℝ) :
    ‖fourierCoeff (circleL2DifferenceQuotient T t f) n‖ ≤
      ‖(n : ℂ)‖ * ‖fourierCoeff f n‖ := by
  rw [fourierCoeff_circleL2DifferenceQuotient, norm_mul, norm_mul]
  have he : ‖Complex.exp (((n : ℂ) * I) * (t : ℂ)) - 1‖ ≤
      ‖(n : ℂ)‖ * ‖(t : ℂ)‖ := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (n : ℝ) * t)
    convert h using 1 <;> simp [Complex.ofReal_mul, mul_comm, mul_left_comm, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖(t : ℂ)⁻¹‖ * (‖(n : ℂ)‖ * ‖(t : ℂ)‖) :=
      mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ ‖(n : ℂ)‖ := by
      by_cases ht : t = 0
      · simp [ht]
      · rw [norm_inv]
        have ht' : ‖(t : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact_mod_cast ht)
        field_simp
        exact le_rfl

end FourierCoordinates

section MatrixRegularity
variable {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]

/-- Entrywise translation of matrix circle functions. -/
@[expose] def matrixCircleTranslation (t : AddCircle T) (u : MatrixCircleL2 ι T) :
    MatrixCircleL2 ι T := fun i j => circleL2Translation T t (u i j)

/-- Entrywise measure-preserving translation of the bounded jump. -/
@[expose] def matrixCircleJumpTranslation (t : AddCircle T) (Δ : MatrixCircleLInf ι T) :
    MatrixCircleLInf ι T := fun i j => Lp.compMeasurePreserving (fun x => x + t)
      (measurePreserving_add_right (@AddCircle.haarAddCircle T _) t) (Δ i j)

/-- Entrywise angular difference quotient in the matrix circle space. -/
def matrixCircleDifferenceQuotient (t : ℝ) (u : MatrixCircleL2 ι T) : MatrixCircleL2 ι T :=
  fun i j => circleL2DifferenceQuotient T t (u i j)

/-- Continuous entrywise Fourier coordinate. -/
def matrixCircleFourierCoordinate (k : ι × ι × ℤ) : MatrixCircleL2 ι T →L[ℂ] ℂ :=
  (circleFourierCoordinate (T := T) k.2.2).comp
    ((ContinuousLinearMap.proj k.2.1 : (ι → CircleL2 T) →L[ℂ] CircleL2 T).comp
      (ContinuousLinearMap.proj k.1 : MatrixCircleL2 ι T →L[ℂ] (ι → CircleL2 T)))

omit [Fintype ι] in
@[simp] theorem matrixCircleFourierCoordinate_apply (k : ι × ι × ℤ)
    (u : MatrixCircleL2 ι T) :
    matrixCircleFourierCoordinate (T := T) k u = fourierCoeff (u k.1 k.2.1) k.2.2 := by
  simp [matrixCircleFourierCoordinate]

/-- Entrywise Fourier coordinates separate the matrix circle space. -/
theorem eq_zero_of_matrixCircleFourierCoordinate_eq_zero (u : MatrixCircleL2 ι T)
    (hu : ∀ k, matrixCircleFourierCoordinate (T := T) k u = 0) : u = 0 := by
  funext i j
  apply eq_zero_of_circleFourierCoordinate_eq_zero
  intro n
  simpa using hu (i, j, n)

/-- A compact-error left parametrix upgrades a local bound on the operator
applied to difference quotients to the actual matrix `L²` bound. -/
theorem bounded_matrixCircleDifferenceQuotient_of_compact_left_parametrix
    (A B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)
    (hK : IsCompactOperator (1 - B.comp A : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T))
    (u : MatrixCircleL2 ι T) {D : ℝ}
    (hA : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖A (matrixCircleDifferenceQuotient t u)‖ ≤ D) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖matrixCircleDifferenceQuotient t u‖ ≤ M := by
  let S := {t : ℝ | ‖A (matrixCircleDifferenceQuotient t u)‖ ≤ D}
  obtain ⟨M, hM⟩ := bounded_of_compact_left_parametrix_and_coordinates A B hK
    (matrixCircleFourierCoordinate (T := T) (ι := ι))
    eq_zero_of_matrixCircleFourierCoordinate_eq_zero
    (fun t : S => matrixCircleDifferenceQuotient t.val u)
    ⟨D, fun t => t.property⟩ (fun k =>
      ⟨‖(k.2.2 : ℂ)‖ * ‖fourierCoeff (u k.1 k.2.1) k.2.2‖, fun t => by
        simpa only [matrixCircleFourierCoordinate_apply, matrixCircleDifferenceQuotient] using
          norm_fourierCoeff_circleL2DifferenceQuotient_le (u k.1 k.2.1) k.2.2 t.val⟩)
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  filter_upwards [hA] with t ht
  exact (hM ⟨t, ht⟩).trans (le_max_left _ _)

/-- The bounded-difference-quotient conclusion supplies exactly the entrywise
weighted Fourier summability needed for continuous Cauchy boundary values. -/
theorem summable_weighted_derivative_of_compact_left_parametrix
    (A B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)
    (hK : IsCompactOperator (1 - B.comp A : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T))
    (u : MatrixCircleL2 ι T) {D : ℝ}
    (hA : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖A (matrixCircleDifferenceQuotient t u)‖ ≤ D)
    (i j : ι) :
    Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff (u i j) n‖) ^ 2) := by
  obtain ⟨M, hM, hBound⟩ :=
    bounded_matrixCircleDifferenceQuotient_of_compact_left_parametrix A B hK u hA
  apply summable_weighted_derivative_of_bounded_circleL2DifferenceQuotient _ hM
  filter_upwards [hBound] with t ht
  exact ((norm_le_pi_norm (matrixCircleDifferenceQuotient t u i) j).trans
    (norm_le_pi_norm (matrixCircleDifferenceQuotient t u) i)).trans ht

/-- The circle singular-integral equation, with its fixed jump. -/
@[expose] def matrixCircleEquationOperator (Δ : MatrixCircleLInf ι T) :
    MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T :=
  1 - matrixCircleSmallNormOperator Δ

private theorem matrixCircleTranslation_cauchyMinus (t : AddCircle T) (f : MatrixCircleL2 ι T) :
    matrixCircleTranslation t (matrixCircleCauchyMinus ι T f) =
      matrixCircleCauchyMinus ι T (matrixCircleTranslation t f) :=
  translateMatrixL2_cauchyMinus t f

private theorem matrixCircleTranslation_rightJump (t : AddCircle T) (Δ : MatrixCircleLInf ι T)
    (f : MatrixCircleL2 ι T) :
    matrixCircleTranslation t (matrixCircleRightJump Δ f) =
      matrixCircleRightJump (matrixCircleJumpTranslation t Δ) (matrixCircleTranslation t f) :=
  translateMatrixL2_rightJump t Δ f

/-- Exact translated equation. Its only error is multiplication by the
translated jump difference; no smallness estimate is used. -/
theorem matrixCircleEquationOperator_translate_sub
    (Δ : MatrixCircleLInf ι T) (u b : MatrixCircleL2 ι T)
    (hu : matrixCircleEquationOperator Δ u = b) (t : AddCircle T) :
    matrixCircleEquationOperator Δ (matrixCircleTranslation t u - u) =
      matrixCircleTranslation t b - b + matrixCircleCauchyMinus ι T
        (matrixCircleRightJump (matrixCircleJumpTranslation t Δ - Δ) (matrixCircleTranslation t u)) := by
  let C := matrixCircleCauchyMinus ι T
  let dΔ := matrixCircleJumpTranslation t Δ - Δ
  have hSplit : matrixCircleJumpTranslation t Δ = Δ + dΔ := by dsimp [dΔ]; abel
  have ht : matrixCircleTranslation t u -
      C (matrixCircleRightJump Δ (matrixCircleTranslation t u)) -
      C (matrixCircleRightJump dΔ (matrixCircleTranslation t u)) = matrixCircleTranslation t b := by
    have hh := congrArg (matrixCircleTranslation t) hu
    change matrixCircleTranslation t (u - C (matrixCircleRightJump Δ u)) = _ at hh
    have hsub : matrixCircleTranslation t (u - C (matrixCircleRightJump Δ u)) =
        matrixCircleTranslation t u - matrixCircleTranslation t (C (matrixCircleRightJump Δ u)) := by
      funext i j
      exact map_sub (circleL2Translation T t) _ _
    rw [hsub, matrixCircleTranslation_cauchyMinus, matrixCircleTranslation_rightJump,
      hSplit, matrixCircleRightJump_add_jump, map_add] at hh
    exact (sub_sub _ _ _).trans hh
  change u - C (matrixCircleRightJump Δ u) = b at hu
  change (matrixCircleTranslation t u - u) - C (matrixCircleRightJump Δ (matrixCircleTranslation t u - u)) = _
  rw [← ht, ← hu, map_sub, map_sub]
  change _ = _ + C (matrixCircleRightJump dΔ (matrixCircleTranslation t u))
  abel

/-- Lipschitz jump and datum bound the operator applied to every short
positive angular difference quotient. -/
theorem norm_matrixCircleEquationOperator_differenceQuotient_le
    (Δ : MatrixCircleLInf ι T) (u b : MatrixCircleL2 ι T)
    (hu : matrixCircleEquationOperator Δ u = b) {L M t : ℝ}
    (hL : 0 ≤ L) (_hM : 0 ≤ M) (ht : 0 < t)
    (hLip : ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t)
    (hb : ‖matrixCircleTranslation (circleAngularShift T t) b - b‖ ≤ M * t) :
    ‖matrixCircleEquationOperator Δ (matrixCircleDifferenceQuotient t u)‖ ≤
      M + (Fintype.card ι : ℝ) * L * ‖u‖ := by
  let τ := circleAngularShift T t
  let dΔ := matrixCircleJumpTranslation τ Δ - Δ
  have hdΔ : ‖dΔ‖ ≤ L * t :=
    norm_translateMatrixLInf_sub_le τ Δ (mul_nonneg hL ht.le) hLip
  have hProd : ‖matrixCircleCauchyMinus ι T
      (matrixCircleRightJump dΔ (matrixCircleTranslation τ u))‖ ≤
      (Fintype.card ι : ℝ) * (L * t) * ‖u‖ := by
    calc
      _ ≤ ‖matrixCircleRightJump dΔ (matrixCircleTranslation τ u)‖ := by
        exact ((matrixCircleCauchyMinus ι T).le_opNorm _).trans
          (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
            (norm_matrixCircleCauchyMinus_le (ι := ι) (T := T)) (norm_nonneg _)))
      _ ≤ ‖matrixCircleRightJump dΔ‖ * ‖matrixCircleTranslation τ u‖ :=
        (matrixCircleRightJump dΔ).le_opNorm _
      _ ≤ _ := mul_le_mul ((norm_matrixCircleRightJump_le dΔ).trans
        (mul_le_mul_of_nonneg_left hdΔ (by positivity)))
        (norm_translateMatrixL2_le τ u) (norm_nonneg _) (by positivity)
  have hDQ : matrixCircleDifferenceQuotient t u =
      ((t : ℂ)⁻¹) • (matrixCircleTranslation τ u - u) := rfl
  rw [hDQ, map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
    matrixCircleEquationOperator_translate_sub Δ u b hu τ]
  calc
    _ ≤ t⁻¹ * (M * t + (Fintype.card ι : ℝ) * (L * t) * ‖u‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb hProd)) (inv_nonneg.mpr ht.le)
    _ = _ := by field_simp

/-- Compact-parametrix bound for the actual Lipschitz circle equation. -/
theorem bounded_differenceQuotient_of_lipschitz_matrixCircleEquation
    (Δ : MatrixCircleLInf ι T) (u b : MatrixCircleL2 ι T)
    (hu : matrixCircleEquationOperator Δ u = b)
    (B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)
    (hK : IsCompactOperator (1 - B.comp (matrixCircleEquationOperator Δ) :
      MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T))
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t)
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖matrixCircleTranslation (circleAngularShift T t) b - b‖ ≤ M * t) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖matrixCircleDifferenceQuotient t u‖ ≤ D := by
  apply bounded_matrixCircleDifferenceQuotient_of_compact_left_parametrix
    (matrixCircleEquationOperator Δ) B hK u (D := M + (Fintype.card ι : ℝ) * L * ‖u‖)
  filter_upwards [hLip, hb, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hΔ htB ht
  exact norm_matrixCircleEquationOperator_differenceQuotient_le Δ u b hu hL hM ht hΔ htB

/-- Every `L²` solution of the Lipschitz circle equation has an `H¹` Fourier
bound if the equation admits a compact-error left parametrix. -/
theorem summable_weighted_derivative_of_lipschitz_matrixCircleEquation
    (Δ : MatrixCircleLInf ι T) (u b : MatrixCircleL2 ι T)
    (hu : matrixCircleEquationOperator Δ u = b)
    (B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)
    (hK : IsCompactOperator (1 - B.comp (matrixCircleEquationOperator Δ) :
      MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T))
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t)
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖matrixCircleTranslation (circleAngularShift T t) b - b‖ ≤ M * t)
    (i j : ι) :
    Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff (u i j) n‖) ^ 2) := by
  apply summable_weighted_derivative_of_compact_left_parametrix
    (matrixCircleEquationOperator Δ) B hK u (D := M + (Fintype.card ι : ℝ) * L * ‖u‖) _ i j
  filter_upwards [hLip, hb, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hΔ htB ht
  exact norm_matrixCircleEquationOperator_differenceQuotient_le Δ u b hu hL hM ht hΔ htB

/-- In particular, kernel vectors have the required `H¹` Fourier regularity;
this conclusion is proved from compactness rather than assumed. -/
theorem summable_weighted_derivative_matrixCircle_kernel
    (Δ : MatrixCircleLInf ι T) (u : MatrixCircleL2 ι T)
    (hu : matrixCircleEquationOperator Δ u = 0)
    (B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)
    (hK : IsCompactOperator (1 - B.comp (matrixCircleEquationOperator Δ) :
      MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T))
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t)
    (i j : ι) :
    Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff (u i j) n‖) ^ 2) := by
  apply summable_weighted_derivative_of_lipschitz_matrixCircleEquation Δ u 0 hu B hK hL
    (M := 0) le_rfl hLip _ i j
  exact Eventually.of_forall (fun t => by
    have hh : matrixCircleTranslation (circleAngularShift T t) (0 : MatrixCircleL2 ι T) = 0 := by
      funext i j
      exact map_zero (circleL2Translation T (circleAngularShift T t))
    simp only [hh, sub_self, norm_zero, zero_mul, le_refl])

/-- The forcing term `C₋Δ`, represented as `C₋(I Δ)`, has an `L²` angular
Lipschitz bound when the bounded jump has one. -/
theorem norm_matrixCircle_forcing_translate_sub_le [DecidableEq ι]
    (Δ : MatrixCircleLInf ι T) {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hLip : ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t) :
    let b := matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T))
    ‖matrixCircleTranslation (circleAngularShift T t) b - b‖ ≤
      ((Fintype.card ι : ℝ) * L * ‖matrixCircleIdentity ι T‖) * t := by
  let τ := circleAngularShift T t
  let dΔ := matrixCircleJumpTranslation τ Δ - Δ
  let Id := matrixCircleIdentity ι T
  have hId : matrixCircleTranslation τ Id = Id := translateMatrixL2_identity τ
  have hSplit : matrixCircleJumpTranslation τ Δ = Δ + dΔ := by dsimp [dΔ]; abel
  have hEq : matrixCircleTranslation τ (matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ Id)) -
      matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ Id) =
      matrixCircleCauchyMinus ι T (matrixCircleRightJump dΔ Id) := by
    rw [matrixCircleTranslation_cauchyMinus, matrixCircleTranslation_rightJump, hId,
      hSplit, matrixCircleRightJump_add_jump, map_add, add_sub_cancel_left]
  change ‖matrixCircleTranslation τ (matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ Id)) -
    matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ Id)‖ ≤ _
  rw [hEq]
  have hdΔ : ‖dΔ‖ ≤ L * t := norm_translateMatrixLInf_sub_le τ Δ (mul_nonneg hL ht) hLip
  calc
    _ ≤ ‖matrixCircleRightJump dΔ Id‖ := ((matrixCircleCauchyMinus ι T).le_opNorm _).trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
        (norm_matrixCircleCauchyMinus_le (ι := ι) (T := T)) (norm_nonneg _)))
    _ ≤ ‖matrixCircleRightJump dΔ‖ * ‖Id‖ := (matrixCircleRightJump dΔ).le_opNorm _
    _ ≤ ((Fintype.card ι : ℝ) * (L * t)) * ‖Id‖ :=
      mul_le_mul_of_nonneg_right ((norm_matrixCircleRightJump_le dΔ).trans
        (mul_le_mul_of_nonneg_left hdΔ (by positivity))) (norm_nonneg _)
    _ = _ := by ring

/-- The usual inhomogeneous normalized circle equation supplies its precise
forcing term for the compact-parametrix regularity theorem. -/
theorem matrixCircleError_equation [DecidableEq ι]
    (Δ : MatrixCircleLInf ι T) (u : MatrixCircleL2 ι T)
    (hu : u = matrixCircleCauchyMinus ι T
      (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u))) :
    matrixCircleEquationOperator Δ u =
      matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T)) := by
  change u - matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ u) = _
  conv_lhs => lhs; rw [hu, map_add, map_add]
  abel

/-- Actual inhomogeneous RH circle solutions have bounded angular difference
quotients without a small-jump assumption. -/
theorem bounded_differenceQuotient_matrixCircleError [DecidableEq ι]
    (Δ : MatrixCircleLInf ι T) (u : MatrixCircleL2 ι T)
    (hu : u = matrixCircleCauchyMinus ι T
      (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)))
    (B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)
    (hK : IsCompactOperator (1 - B.comp (matrixCircleEquationOperator Δ) :
      MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T))
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖matrixCircleDifferenceQuotient t u‖ ≤ D := by
  apply bounded_differenceQuotient_of_lipschitz_matrixCircleEquation Δ u _
    (matrixCircleError_equation Δ u hu) B hK hL
    (M := (Fintype.card ι : ℝ) * L * ‖matrixCircleIdentity ι T‖) (by positivity) hLip
  filter_upwards [hLip, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht htPos
  exact norm_matrixCircle_forcing_translate_sub_le Δ hL htPos.le ht

/-- Entrywise `H¹` Fourier regularity of the actual inhomogeneous RH solution. -/
theorem summable_weighted_derivative_matrixCircleError_of_compact_left_parametrix [DecidableEq ι]
    (Δ : MatrixCircleLInf ι T) (u : MatrixCircleL2 ι T)
    (hu : u = matrixCircleCauchyMinus ι T
      (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)))
    (B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)
    (hK : IsCompactOperator (1 - B.comp (matrixCircleEquationOperator Δ) :
      MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T))
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t)
    (i j : ι) :
    Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff (u i j) n‖) ^ 2) := by
  obtain ⟨D, hD, hBound⟩ := bounded_differenceQuotient_matrixCircleError Δ u hu B hK hL hLip
  apply summable_weighted_derivative_of_bounded_circleL2DifferenceQuotient _ hD
  filter_upwards [hBound] with t ht
  exact ((norm_le_pi_norm (matrixCircleDifferenceQuotient t u i) j).trans
    (norm_le_pi_norm (matrixCircleDifferenceQuotient t u) i)).trans ht

/-- Product rule for the actual angular difference quotients: the jump
increment multiplies a translated `L²` density. -/
theorem matrixCircleDifferenceQuotient_rightJump
    (Δ : MatrixCircleLInf ι T) (f : MatrixCircleL2 ι T) (t : ℝ) :
    matrixCircleDifferenceQuotient t (matrixCircleRightJump Δ f) =
      matrixCircleRightJump Δ (matrixCircleDifferenceQuotient t f) +
        ((t : ℂ)⁻¹) • matrixCircleRightJump
          (matrixCircleJumpTranslation (circleAngularShift T t) Δ - Δ)
          (matrixCircleTranslation (circleAngularShift T t) f) := by
  let τ := circleAngularShift T t
  let dΔ := matrixCircleJumpTranslation τ Δ - Δ
  have hSplit : matrixCircleJumpTranslation τ Δ = Δ + dΔ := by dsimp [dΔ]; abel
  have hProd : matrixCircleTranslation τ (matrixCircleRightJump Δ f) - matrixCircleRightJump Δ f =
      matrixCircleRightJump Δ (matrixCircleTranslation τ f - f) +
      matrixCircleRightJump dΔ (matrixCircleTranslation τ f) := by
    rw [matrixCircleTranslation_rightJump, hSplit, matrixCircleRightJump_add_jump, map_sub]
    abel
  change ((t : ℂ)⁻¹) • (matrixCircleTranslation τ (matrixCircleRightJump Δ f) -
      matrixCircleRightJump Δ f) = _
  rw [hProd, smul_add]
  change _ = matrixCircleRightJump Δ (((t : ℂ)⁻¹) • (matrixCircleTranslation τ f - f)) + _
  rw [map_smul]

/-- Quantitative product estimate for Lipschitz jumps. -/
theorem norm_matrixCircleDifferenceQuotient_rightJump_le
    (Δ : MatrixCircleLInf ι T) (f : MatrixCircleL2 ι T) {L D t : ℝ}
    (hL : 0 ≤ L) (ht : 0 < t) (hf : ‖matrixCircleDifferenceQuotient t f‖ ≤ D)
    (hLip : ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t) :
    ‖matrixCircleDifferenceQuotient t (matrixCircleRightJump Δ f)‖ ≤
      (Fintype.card ι : ℝ) * ‖Δ‖ * D + (Fintype.card ι : ℝ) * L * ‖f‖ := by
  let τ := circleAngularShift T t
  let dΔ := matrixCircleJumpTranslation τ Δ - Δ
  have hdΔ : ‖dΔ‖ ≤ L * t := norm_translateMatrixLInf_sub_le τ Δ (mul_nonneg hL ht.le) hLip
  have hFirst : ‖matrixCircleRightJump Δ (matrixCircleDifferenceQuotient t f)‖ ≤
      (Fintype.card ι : ℝ) * ‖Δ‖ * D := by
    exact ((matrixCircleRightJump Δ).le_opNorm _).trans
      (mul_le_mul (norm_matrixCircleRightJump_le Δ) hf (norm_nonneg _) (by positivity))
  have hSecond : ‖((t : ℂ)⁻¹) • matrixCircleRightJump dΔ (matrixCircleTranslation τ f)‖ ≤
      (Fintype.card ι : ℝ) * L * ‖f‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc
      _ ≤ t⁻¹ * ((Fintype.card ι : ℝ) * (L * t) * ‖f‖) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
        exact ((matrixCircleRightJump dΔ).le_opNorm _).trans
          (mul_le_mul ((norm_matrixCircleRightJump_le dΔ).trans
            (mul_le_mul_of_nonneg_left hdΔ (by positivity)))
            (norm_translateMatrixL2_le τ f) (norm_nonneg _) (by positivity))
      _ = _ := by field_simp
  rw [matrixCircleDifferenceQuotient_rightJump]
  exact (norm_add_le _ _).trans (add_le_add hFirst hSecond)

/-- Products by Lipschitz matrix jumps retain the weighted Fourier bound,
with no regularity hypothesis on kernel vectors. -/
theorem summable_weighted_derivative_matrixCircleRightJump
    (Δ : MatrixCircleLInf ι T) (f : MatrixCircleL2 ι T)
    {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖matrixCircleDifferenceQuotient t f‖ ≤ D)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t)
    (i j : ι) :
    Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff (matrixCircleRightJump Δ f i j) n‖) ^ 2) := by
  have hBound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖matrixCircleDifferenceQuotient t (matrixCircleRightJump Δ f)‖ ≤
        (Fintype.card ι : ℝ) * ‖Δ‖ * D + (Fintype.card ι : ℝ) * L * ‖f‖ := by
    filter_upwards [hf, hLip, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht hΔ htPos
    exact norm_matrixCircleDifferenceQuotient_rightJump_le Δ f hL htPos ht hΔ
  apply summable_weighted_derivative_of_bounded_circleL2DifferenceQuotient _
    (D := (Fintype.card ι : ℝ) * ‖Δ‖ * D + (Fintype.card ι : ℝ) * L * ‖f‖) (by positivity)
  filter_upwards [hBound] with t ht
  exact ((norm_le_pi_norm (matrixCircleDifferenceQuotient t (matrixCircleRightJump Δ f) i) j).trans
    (norm_le_pi_norm (matrixCircleDifferenceQuotient t (matrixCircleRightJump Δ f)) i)).trans ht

/-- Constant matrix normalization does not change angular difference quotients. -/
theorem matrixCircleDifferenceQuotient_const_add [DecidableEq ι]
    (c : ℂ) (u : MatrixCircleL2 ι T) (t : ℝ) :
    matrixCircleDifferenceQuotient t (c • matrixCircleIdentity ι T + u) =
      matrixCircleDifferenceQuotient t u := by
  let τ := circleAngularShift T t
  have hId : matrixCircleTranslation τ (matrixCircleIdentity ι T) = matrixCircleIdentity ι T :=
    translateMatrixL2_identity τ
  funext i j
  have hEntry := congrFun (congrFun hId i) j
  change circleL2Translation T τ (matrixCircleIdentity ι T i j) = matrixCircleIdentity ι T i j at hEntry
  change ((t : ℂ)⁻¹) • (circleL2Translation T τ (c • matrixCircleIdentity ι T i j + u i j) -
      (c • matrixCircleIdentity ι T i j + u i j)) =
    ((t : ℂ)⁻¹) • (circleL2Translation T τ (u i j) - u i j)
  rw [map_add, map_smul, hEntry]
  congr 1
  abel

/-- The actual reconstruction density `(I+u)Δ` has the weighted Fourier
bound required for continuous interior and exterior Cauchy boundary values. -/
theorem summable_weighted_derivative_matrixCircleError_density_of_compact_left_parametrix
    [DecidableEq ι] (Δ : MatrixCircleLInf ι T) (u : MatrixCircleL2 ι T)
    (hu : u = matrixCircleCauchyMinus ι T
      (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)))
    (B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)
    (hK : IsCompactOperator (1 - B.comp (matrixCircleEquationOperator Δ) :
      MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T))
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t)
    (i j : ι) :
    Summable (fun n => ((n.natAbs : ℝ) *
      ‖fourierCoeff (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u) i j) n‖) ^ 2) := by
  obtain ⟨D, hD, hBound⟩ := bounded_differenceQuotient_matrixCircleError Δ u hu B hK hL hLip
  apply summable_weighted_derivative_matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)
    hL hD _ hLip i j
  filter_upwards [hBound] with t ht
  have hEq : matrixCircleDifferenceQuotient t (matrixCircleIdentity ι T + u) =
      matrixCircleDifferenceQuotient t u := by
    simpa only [one_smul] using matrixCircleDifferenceQuotient_const_add (1 : ℂ) u t
  rw [hEq]
  exact ht

/-- The homogeneous reconstruction density `u Δ` has the weighted Fourier
bound, obtained from the compact parametrix rather than an `H¹` kernel premise. -/
theorem summable_weighted_derivative_matrixCircle_homogeneous_density_of_compact_left_parametrix
    (Δ : MatrixCircleLInf ι T) (u : MatrixCircleL2 ι T)
    (hu : matrixCircleEquationOperator Δ u = 0)
    (B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)
    (hK : IsCompactOperator (1 - B.comp (matrixCircleEquationOperator Δ) :
      MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T))
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t)
    (i j : ι) :
    Summable (fun n => ((n.natAbs : ℝ) *
      ‖fourierCoeff (matrixCircleRightJump Δ u i j) n‖) ^ 2) := by
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖matrixCircleTranslation (circleAngularShift T t) (0 : MatrixCircleL2 ι T) - 0‖ ≤ 0 * t :=
    Eventually.of_forall (fun t => by
      have hh : matrixCircleTranslation (circleAngularShift T t) (0 : MatrixCircleL2 ι T) = 0 := by
        funext i j
        exact map_zero (circleL2Translation T (circleAngularShift T t))
      simp only [hh, sub_self, norm_zero, zero_mul, le_refl])
  obtain ⟨D, hD, hBound⟩ := bounded_differenceQuotient_of_lipschitz_matrixCircleEquation
    Δ u 0 hu B hK hL (M := 0) le_rfl hLip hb
  exact summable_weighted_derivative_matrixCircleRightJump Δ u hL hD hBound hLip i j

/-- An angular Lipschitz representative supplies the essential translated
jump estimate used in all compact-parametrix regularity statements. -/
theorem matrixCircle_ae_angular_lipschitz_of_representative
    (Δ : MatrixCircleLInf ι T) (d : ι → ι → AddCircle T → ℂ)
    (hd : ∀ i j, Δ i j =ᵐ[@AddCircle.haarAddCircle T _] d i j)
    {L : ℝ}
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ x : AddCircle T,
      ‖d i j (x + circleAngularShift T t) - d i j x‖ ≤ L * t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t := by
  filter_upwards [hLip] with t ht i j
  have hShift := (measurePreserving_add_right (@AddCircle.haarAddCircle T _)
    (circleAngularShift T t)).quasiMeasurePreserving.ae (hd i j)
  filter_upwards [hd i j, hShift] with x hx hx'
  rw [hx, hx']
  exact ht i j x

/-- A Lipschitz physical jump on the unit circle supplies the exact essential
angular hypothesis, with the same Lipschitz constant. -/
theorem matrixCircle_ae_angular_lipschitz_of_lipschitzOnWith
    (Δ : MatrixCircleLInf ι T) (J : ℂ → ι → ι → ℂ)
    (hRep : ∀ i j, Δ i j =ᵐ[@AddCircle.haarAddCircle T _]
      fun x => J (circleRadialPoint 1 x) i j)
    {L : NNReal} (hLip : ∀ i j, LipschitzOnWith L (fun z => J z i j) (Metric.sphere 0 1)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᵐ x ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ (L : ℝ) * t := by
  apply matrixCircle_ae_angular_lipschitz_of_representative Δ
    (fun i j x => J (circleRadialPoint 1 x) i j) hRep
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht i j x
  exact norm_unitCircle_angular_image_sub_le_of_lipschitzOnWith (hLip i j) x ht.le

end MatrixRegularity

end
end PainleveOrthogonalSymplectic
