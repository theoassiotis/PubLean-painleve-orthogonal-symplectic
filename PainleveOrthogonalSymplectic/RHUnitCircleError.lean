module

public import PainleveOrthogonalSymplectic.CircleFourierRegularity
public import PainleveOrthogonalSymplectic.RHModelFromCircle
public import PainleveOrthogonalSymplectic.RHMatchingIntegerCircle
import Mathlib.Tactic

/-! Ordinary matching-circle data from the continuous Laurent representatives
of the small-norm solution. -/

open Complex Filter Set MeasureTheory Metric
open scoped Topology Matrix Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic
noncomputable section

private theorem rhMatrix_eq_sum_entries (A : RHMatrix) :
    A = ∑ i : Fin 2, ∑ j : Fin 2, A i j • Matrix.single i j (1 : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

private theorem analyticAt_of_rhMatrix_entries {f : ℂ → RHMatrix} {z : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun w => f w i j) z) : AnalyticAt ℂ f z := by
  conv_lhs => equals (fun w => ∑ i : Fin 2, ∑ j : Fin 2, f w i j • Matrix.single i j (1 : ℂ)) =>
    exact funext fun w => rhMatrix_eq_sum_entries (f w)
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    Finset.analyticAt_fun_sum _ fun j _ => (h i j).smul analyticAt_const

private theorem continuousOn_of_rhMatrix_entries {f : ℂ → RHMatrix} {s : Set ℂ}
    (h : ∀ i j, ContinuousOn (fun w => f w i j) s) : ContinuousOn f s := by
  exact continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (h i))

private theorem norm_rhMatrix_le_twice {A : RHMatrix} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, ‖A i j‖ ≤ B) : ‖A‖ ≤ 2 * B := by
  rw [Matrix.linfty_opNorm_def]
  let b : NNReal := ⟨B, hB⟩
  change ((↑(Finset.univ.sup (fun i => ∑ j, ‖A i j‖₊)) : ℝ)) ≤ ((↑(2 * b) : ℝ))
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  calc
    (∑ j : Fin 2, ‖A i j‖₊) ≤ ∑ _j : Fin 2, b :=
      Finset.sum_le_sum (fun j _ => NNReal.coe_le_coe.mp (h i j))
    _ = _ := by simp [two_mul]

/-- Continuous Cauchy representatives with a pointwise jump give the
ordinary unit-circle error problem and its actual first contour coefficient. -/
theorem unitCircleErrorData_of_weighted_fourier {T : ℝ} [Fact (0 < T)]
    {e : MatrixCircleL2 (Fin 2) T} {J : ℂ → RHMatrix}
    (hDeriv : ∀ i j, Summable (fun n : ℤ => ((n.natAbs : ℝ) * ‖fourierCoeff (e i j) n‖) ^ 2))
    (hJump : ∀ z : ℂ, ‖z‖ = 1 → ∀ i j,
      ((1 : RHMatrix) i j + unitLaurentExterior (fourierCoeff (e i j)) z) =
        ∑ k, ((1 : RHMatrix) i k + unitLaurentInterior (fourierCoeff (e i k)) z) * J z k j) :
    RHCircleErrorData 1 J
      (fun z i j => (1 : RHMatrix) i j + unitLaurentInterior (fourierCoeff (e i j)) z)
      (fun z i j => (1 : RHMatrix) i j + unitLaurentExterior (fourierCoeff (e i j)) z)
      (matrixCircleCauchyCoefficientCLM (Fin 2) T 1 e) := by
  let a (i j : Fin 2) := fourierCoeff (e i j)
  have hSum (i j : Fin 2) : Summable (fun n => ‖a i j n‖) :=
    summable_norm_fourierCoeff_of_weighted_derivative _ (hDeriv i j)
  have hData (i j : Fin 2) := unitLaurent_analyticCoefficient_of_weighted_derivative (e i j) (hDeriv i j)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply analyticAt_of_rhMatrix_entries
    intro i j
    exact analyticAt_const.add (analyticOnNhd_unitLaurentInterior _ (hSum i j) z hz)
  · intro z hz
    apply analyticAt_of_rhMatrix_entries
    intro i j
    exact analyticAt_const.add (analyticOnNhd_unitLaurentExterior _ (hSum i j) z hz)
  · exact continuousOn_of_rhMatrix_entries (fun i j =>
      continuousOn_const.add (continuousOn_unitLaurentInterior _ (hSum i j)))
  · exact continuousOn_of_rhMatrix_entries (fun i j =>
      continuousOn_const.add (continuousOn_unitLaurentExterior _ (hSum i j)))
  · intro z hz
    ext i j
    exact hJump z hz i j
  · let B := ‖e‖ + 1
    have hB : 0 < B := by dsimp [B]; positivity
    refine ⟨2, 4 * B, by norm_num, by positivity, fun z hz => ?_⟩
    have hOut : 1 < ‖z‖ := by linarith
    have hEntryBound (i j : Fin 2) : ‖e i j‖ ≤ B :=
      ((norm_le_pi_norm (e i) j).trans (norm_le_pi_norm e i)).trans (le_add_of_nonneg_right zero_le_one)
    refine (norm_rhMatrix_le_twice (B := 2 * B / ‖z‖ ^ 2) (by positivity) ?_).trans_eq (by ring)
    intro i j
    change ‖(1 : RHMatrix) i j + unitLaurentExterior (a i j) z - (1 : RHMatrix) i j -
      z⁻¹ * matrixCircleCauchyCoefficientCLM (Fin 2) T 1 e i j‖ ≤ _
    rw [add_sub_cancel_left, ← clockwiseCircleTransform_unitLaurentDensity_outside _ (hSum i j) hOut]
    rw [matrixCircleCauchyCoefficientCLM_apply]
    calc
      _ ≤ (2 / ‖z‖ ^ 2) * ‖e i j‖ := (hData i j).2.2.2 z hz
      _ ≤ (2 / ‖z‖ ^ 2) * B := mul_le_mul_of_nonneg_left (hEntryBound i j) (by positivity)
      _ = _ := by ring

/-- A small Lipschitz defect on the unit circle gives the ordinary
inside/outside solution and its exterior coefficient from the L² equation. -/
theorem exists_unitCircleErrorData_of_lipschitz {T : ℝ} [Fact (0 < T)]
    (Δ : MatrixCircleLInf (Fin 2) T) (hΔ : (2 : ℝ) * ‖Δ‖ < 1)
    (D : ℂ → RHMatrix) (hD : ContinuousOn D (sphere 0 1))
    (hRep : ∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => D (circleRadialPoint 1 t) i j)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (i j : Fin 2) (s : AddCircle T),
      ‖D (circleRadialPoint 1 (s + circleAngularShift T t)) i j - D (circleRadialPoint 1 s) i j‖ ≤ L * t) :
    ∃ u : MatrixCircleL2 (Fin 2) T,
      u = matrixCircleCauchyMinus (Fin 2) T (matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u)) ∧
      ∃ inside outside : ℂ → RHMatrix,
        RHCircleErrorData 1 (fun z => 1 + D z) inside outside
          (matrixCircleCauchyCoefficientCLM (Fin 2) T 1
            (matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u))) := by
  have hΔ' : (Fintype.card (Fin 2) : ℝ) * ‖Δ‖ < 1 := by simpa using hΔ
  obtain ⟨u, hu, _⟩ := existsUnique_matrixCircleSmallNormSolution Δ hΔ'
  let e := matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u)
  let a (i j : Fin 2) := fourierCoeff (e i j)
  let inside : ℂ → RHMatrix := fun z i j => (1 : RHMatrix) i j + unitLaurentInterior (a i j) z
  let outside : ℂ → RHMatrix := fun z i j => (1 : RHMatrix) i j + unitLaurentExterior (a i j) z
  have hCd (i j : Fin 2) : ContinuousOn (fun z => D z i j) (sphere 0 1) :=
    (rhEntryCLM i j).continuous.comp_continuousOn hD
  have hDeriv (i j : Fin 2) : Summable (fun n : ℤ => ((n.natAbs : ℝ) * ‖a i j n‖) ^ 2) :=
    summable_weighted_derivative_of_lipschitz_matrixJump_representative
      Δ u hu hΔ' (fun i j t => D (circleRadialPoint 1 t) i j) hRep hL hLip i j
  refine ⟨u, hu, inside, outside, unitCircleErrorData_of_weighted_fourier hDeriv ?_⟩
  intro z hz i j
  have hj := matrixUnitCircle_pointwiseJump_of_lipschitz Δ u hu hΔ' D hCd hRep hL hLip hz i j
  change outside z i j = (inside z * (1 + D z)) i j
  rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
  change (1 : RHMatrix) i j + unitLaurentExterior (a i j) z =
    ((1 : RHMatrix) i j + unitLaurentInterior (a i j) z) + _
  change unitLaurentExterior (a i j) z - unitLaurentInterior (a i j) z =
    ∑ k : Fin 2, ((if i = k then 1 else 0) + unitLaurentInterior (a i k) z) * D z k j at hj
  calc
    _ = (1 : RHMatrix) i j + (unitLaurentInterior (a i j) z +
        (unitLaurentExterior (a i j) z - unitLaurentInterior (a i j) z)) := by abel
    _ = _ := by rw [hj]; simp only [inside, Matrix.one_apply, add_assoc]

/-- In (43) the contribution of the (L²) error to the first contour
coefficient is quadratic in the small jump defect. -/
theorem norm_matrixCircleCoefficient_sub_linear_le {T R : ℝ} [Fact (0 < T)]
    {Δ : MatrixCircleLInf (Fin 2) T} {u : MatrixCircleL2 (Fin 2) T}
    (hR : 0 < R) (hΔ : (2 : ℝ) * ‖Δ‖ ≤ 1 / 2) (hu : rhCircleError R Δ u) :
    let Id := matrixCircleIdentity (Fin 2) T
    let C := matrixCircleCauchyCoefficientCLM (Fin 2) T R
    let M := matrixCircleRightJump Δ
    @norm RHMatrix _ (C (M (Id + u)) - C (M Id)) ≤ 16 * R * ‖Id‖ * ‖Δ‖ ^ 2 := by
  let Id := matrixCircleIdentity (Fin 2) T
  let C := matrixCircleCauchyCoefficientCLM (Fin 2) T R
  let M := matrixCircleRightJump Δ
  have hSmall : 2 * ‖Δ‖ < 1 := by linarith
  have hU : ‖u‖ ≤ 4 * ‖Δ‖ * ‖Id‖ := by
    calc
      _ ≤ (2 * ‖Δ‖ * ‖Id‖) / (1 - 2 * ‖Δ‖) := norm_rhCircleError_le hSmall hu
      _ ≤ (2 * ‖Δ‖ * ‖Id‖) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = _ := by ring
  have hM : ‖M u‖ ≤ 2 * ‖Δ‖ * ‖u‖ := by
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    have h := norm_matrixCircleRightJump_le Δ
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hC : ‖C‖ ≤ R := by
    simpa only [abs_of_pos hR] using norm_matrixCircleCauchyCoefficientCLM_le (ι := Fin 2) (T := T) R
  have hEntry (i j : Fin 2) : ‖C (M u) i j‖ ≤ R * ‖M u‖ :=
    ((norm_le_pi_norm (C (M u) i) j).trans (norm_le_pi_norm (C (M u)) i)).trans
      ((ContinuousLinearMap.le_opNorm C (M u)).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))
  change @norm RHMatrix _ (C (M (Id + u)) - C (M Id)) ≤ _
  simp only [map_add, add_sub_cancel_left]
  calc
    @norm RHMatrix _ (C (M u)) ≤ 2 * (R * ‖M u‖) := norm_rhMatrix_le_twice (by positivity) hEntry
    _ ≤ 2 * (R * (2 * ‖Δ‖ * ‖u‖)) := by gcongr
    _ ≤ 2 * (R * (2 * ‖Δ‖ * (4 * ‖Δ‖ * ‖Id‖))) := by gcongr
    _ = _ := by ring

end
end PainleveOrthogonalSymplectic
