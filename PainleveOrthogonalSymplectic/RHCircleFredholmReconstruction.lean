module

public import PainleveOrthogonalSymplectic.RHUnitCircleError
public import PainleveOrthogonalSymplectic.RHModelHomogeneousFromCircle
import all PainleveOrthogonalSymplectic.RHUnitCircleError
import all PainleveOrthogonalSymplectic.RHModelFromCircle
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Ordinary circle reconstruction from the weighted Fourier coefficients of
the normalized and homogeneous Fredholm solutions. -/

open Complex Filter MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Operator Topology

open private analyticAt_of_rhMatrix_entries continuousOn_of_rhMatrix_entries norm_rhMatrix_le_twice
  from PainleveOrthogonalSymplectic.RHUnitCircleError

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

theorem unitCircleErrorData_of_weighted_solution {T : ℝ} [Fact (0 < T)]
    (Δ : MatrixCircleLInf (Fin 2) T) (u : MatrixCircleL2 (Fin 2) T)
    (hu : u = matrixCircleCauchyMinus (Fin 2) T (matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u)))
    (D : ℂ → RHMatrix) (hD : ContinuousOn D (sphere 0 1))
    (hRep : ∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => D (circleRadialPoint 1 t) i j)
    (hDeriv : ∀ i j, Summable (fun n : ℤ => ((n.natAbs : ℝ) *
      ‖fourierCoeff (matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u) i j) n‖) ^ 2)) :
    let e := matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u)
    RHCircleErrorData 1 (fun z => 1 + D z)
      (fun z i j => (1 : RHMatrix) i j + unitLaurentInterior (fourierCoeff (e i j)) z)
      (fun z i j => (1 : RHMatrix) i j + unitLaurentExterior (fourierCoeff (e i j)) z)
      (matrixCircleCauchyCoefficientCLM (Fin 2) T 1 e) := by
  let e := matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u)
  let a (i j : Fin 2) := fourierCoeff (e i j)
  let inside : ℂ → RHMatrix := fun z i j => (1 : RHMatrix) i j + unitLaurentInterior (a i j) z
  let outside : ℂ → RHMatrix := fun z i j => (1 : RHMatrix) i j + unitLaurentExterior (a i j) z
  have hCd (i j : Fin 2) : ContinuousOn (fun z => D z i j) (sphere 0 1) :=
    (rhEntryCLM i j).continuous.comp_continuousOn hD
  apply unitCircleErrorData_of_weighted_fourier hDeriv
  intro z hz i j
  have hj := matrixUnitCircle_pointwiseJump_of_weighted_fourier Δ u 1
    (by simpa only [one_smul] using hu) (by simpa only [one_smul] using hDeriv) D hCd hRep hz i j
  simp only [one_smul, one_mul] at hj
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

theorem unitCircleHomogeneousErrorData_of_weighted_solution {T : ℝ} [Fact (0 < T)]
    (Δ : MatrixCircleLInf (Fin 2) T) (u : MatrixCircleL2 (Fin 2) T)
    (hu : u = matrixCircleCauchyMinus (Fin 2) T (matrixCircleRightJump Δ u))
    (D : ℂ → RHMatrix) (hD : ContinuousOn D (sphere 0 1))
    (hRep : ∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => D (circleRadialPoint 1 t) i j)
    (hDeriv : ∀ i j, Summable (fun n : ℤ => ((n.natAbs : ℝ) *
      ‖fourierCoeff (matrixCircleRightJump Δ u i j) n‖) ^ 2)) :
    let e := matrixCircleRightJump Δ u
    RHCircleHomogeneousErrorData 1 (fun z => 1 + D z)
      (fun z i j => unitLaurentInterior (fourierCoeff (e i j)) z)
      (fun z i j => unitLaurentExterior (fourierCoeff (e i j)) z) := by
  let e := matrixCircleRightJump Δ u
  let a (i j : Fin 2) := fourierCoeff (e i j)
  let inside : ℂ → RHMatrix := fun z i j => unitLaurentInterior (a i j) z
  let outside : ℂ → RHMatrix := fun z i j => unitLaurentExterior (a i j) z
  have hSum (i j : Fin 2) : Summable (fun n => ‖a i j n‖) :=
    summable_norm_fourierCoeff_of_weighted_derivative _ (hDeriv i j)
  have hCd (i j : Fin 2) : ContinuousOn (fun z => D z i j) (sphere 0 1) :=
    (rhEntryCLM i j).continuous.comp_continuousOn hD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact analyticAt_of_rhMatrix_entries fun i j => analyticOnNhd_unitLaurentInterior _ (hSum i j) z hz
  · intro z hz
    exact analyticAt_of_rhMatrix_entries fun i j => analyticOnNhd_unitLaurentExterior _ (hSum i j) z hz
  · exact continuousOn_of_rhMatrix_entries fun i j => continuousOn_unitLaurentInterior _ (hSum i j)
  · exact continuousOn_of_rhMatrix_entries fun i j => continuousOn_unitLaurentExterior _ (hSum i j)
  · intro z hz
    ext i j
    have hj := matrixUnitCircle_pointwiseJump_of_weighted_fourier Δ u 0
      (by simpa only [zero_smul, zero_add] using hu) (by simpa only [zero_smul, zero_add] using hDeriv)
      D hCd hRep hz i j
    simp only [zero_smul, zero_add, zero_mul] at hj
    change outside z i j = (inside z * (1 + D z)) i j
    rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, ← sub_eq_iff_eq_add']
    exact hj
  · let C : RHMatrix := matrixCircleCauchyCoefficientCLM (Fin 2) T 1 e
    refine ⟨2, 4 * ‖e‖ + ‖C‖ + 1, by norm_num, by positivity, fun z hz => ?_⟩
    have hz' : 1 < ‖z‖ := by linarith
    have hApprox : ‖outside z - z⁻¹ • C‖ ≤ 4 * ‖e‖ / ‖z‖ ^ 2 := by
      refine (norm_rhMatrix_le_twice (B := 2 * ‖e‖ / ‖z‖ ^ 2) (by positivity) ?_).trans_eq
        (by ring)
      intro i j
      change ‖unitLaurentExterior (a i j) z - z⁻¹ * C i j‖ ≤ _
      rw [← clockwiseCircleTransform_unitLaurentDensity_outside _ (hSum i j) hz',
        show C i j = _ from matrixCircleCauchyCoefficientCLM_apply 1 e i j]
      have hData := unitLaurent_analyticCoefficient_of_weighted_derivative (e i j) (hDeriv i j)
      have hEntry : ‖e i j‖ ≤ ‖e‖ := (norm_le_pi_norm (e i) j).trans (norm_le_pi_norm e i)
      exact (hData.2.2.2 z hz).trans ((mul_le_mul_of_nonneg_left hEntry (by positivity)).trans_eq (by ring))
    have hPos : 0 < ‖z‖ := by linarith
    have hDenom : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
    calc
      _ = ‖(outside z - z⁻¹ • C) + z⁻¹ • C‖ := by rw [sub_add_cancel]
      _ ≤ ‖outside z - z⁻¹ • C‖ + ‖z⁻¹ • C‖ := norm_add_le _ _
      _ ≤ 4 * ‖e‖ / ‖z‖ + ‖C‖ / ‖z‖ :=
        add_le_add (hApprox.trans (div_le_div_of_nonneg_left (by positivity) hPos hDenom))
          (by rw [norm_smul, norm_inv, div_eq_mul_inv, mul_comm])
      _ ≤ _ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg z)

end PainleveOrthogonalSymplectic
