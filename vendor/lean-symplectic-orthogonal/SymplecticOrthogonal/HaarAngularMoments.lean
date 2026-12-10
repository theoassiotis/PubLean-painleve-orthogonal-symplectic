module

public import SymplecticOrthogonal.HaarRealCoefficients
public import SymplecticOrthogonal.JacobiPureAsymptotics
public import SymplecticOrthogonal.JacobiTorusMoments

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Complex.BigOperators

/-! Equality of the real characteristic coefficient laws transfers the Haar derivative
observables to the torus. The remaining input is the positive-node product test equality. -/

open MeasureTheory Matrix Polynomial Set
open scoped Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem matrix_eval_complex_eq_realCoefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (d : ℕ) (hd : Fintype.card ι ≤ d)
    (hA : ∀ j, (((A.charpolyRev.coeff j).re : ℝ) : ℂ) = A.charpolyRev.coeff j)
    (z : ℂ) :
    (1 - z • A).det = ∑ j : Fin (d + 1), (matrixRealCoefficients d A j : ℂ) * z ^ j.val := by
  have hdeg : A.charpolyRev.natDegree < d + 1 := by
    rw [← Matrix.reverse_charpoly]
    exact Nat.lt_succ_of_le (A.charpoly.reverse_natDegree_le.trans (by simpa using hd))
  rw [← eval_charpolyRev_eq_det, Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by rw [matrixRealCoefficients, hA]

private def angularBasis (j : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (θ : ℂ)) ^ j

private def angularFromCoefficients {d : ℕ} (c : Fin (d + 1) → ℝ) (θ : ℝ) : ℂ :=
  ∑ j, (c j : ℂ) * angularBasis j.val θ

private def angularDerivativeFromCoefficients {d : ℕ} (k : ℕ) (c : Fin (d + 1) → ℝ) : ℂ :=
  ∑ j, (c j : ℂ) * iteratedDeriv k (angularBasis j.val) 0

private theorem iteratedDeriv_angularFromCoefficients {d : ℕ} (k : ℕ) (c : Fin (d + 1) → ℝ) :
    iteratedDeriv k (angularFromCoefficients c) 0 = angularDerivativeFromCoefficients k c := by
  have hbasis (j : Fin (d + 1)) : ContDiffAt ℝ k (angularBasis j.val) 0 := by
    have hreal : ContDiffAt ℝ k ((↑) : ℝ → ℂ) 0 :=
      Complex.ofRealCLM.contDiff.contDiffAt
    exact ((contDiffAt_const.mul hreal).cexp).pow j.val
  unfold angularFromCoefficients angularDerivativeFromCoefficients
  rw [iteratedDeriv_fun_sum (fun j _ => (contDiffAt_const).mul (hbasis j))]
  exact Finset.sum_congr rfl fun j _ => iteratedDeriv_const_mul _ (hbasis j)

private theorem continuous_angularDerivativeFromCoefficients (d k : ℕ) :
    Continuous (angularDerivativeFromCoefficients (d := d) k) := by
  unfold angularDerivativeFromCoefficients
  exact continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const

private def angularJointFromCoefficients {d m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ)
    (c : Fin (d + 1) → ℝ) : ℝ :=
  Real.rpow ‖angularDerivativeFromCoefficients 0 c‖ h₀ *
    ∏ k, Real.rpow ‖angularDerivativeFromCoefficients (k.val + 1) c‖ (h k)

private theorem measurable_angularJointFromCoefficients {d m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ) :
    Measurable (angularJointFromCoefficients (d := d) h₀ h) := by
  unfold angularJointFromCoefficients
  exact ((continuous_angularDerivativeFromCoefficients _ _).norm.measurable.pow_const h₀).mul
    (Finset.measurable_prod _ fun k _ =>
      (continuous_angularDerivativeFromCoefficients _ _).norm.measurable.pow_const (h k))

private theorem angularJointIntegrand_eq_coefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (d : ℕ) (hd : Fintype.card ι ≤ d)
    (hA : ∀ j, (((A.charpolyRev.coeff j).re : ℝ) : ℂ) = A.charpolyRev.coeff j)
    {m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ) :
    angularJointIntegrand A h₀ h = angularJointFromCoefficients h₀ h (matrixRealCoefficients d A) := by
  have he : angularCharacteristic A = angularFromCoefficients (matrixRealCoefficients d A) := by
    funext θ
    exact matrix_eval_complex_eq_realCoefficients A d hd hA _
  have hzero : angularFromCoefficients (matrixRealCoefficients d A) 0 =
      angularDerivativeFromCoefficients 0 (matrixRealCoefficients d A) := by
    simpa only [iteratedDeriv_zero] using iteratedDeriv_angularFromCoefficients 0 (matrixRealCoefficients d A)
  simp only [angularJointIntegrand, angularJointFromCoefficients, he, hzero,
    iteratedDeriv_angularFromCoefficients]

theorem continuous_diagonalEigenangleMatrix (N : ℕ) :
    Continuous (@diagonalEigenangleMatrix N) := by
  unfold diagonalEigenangleMatrix
  apply continuous_matrix
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.diagonal_apply_eq]
    rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact continuous_const

private theorem diagonalEigenangleMatrix_norm_le_one {N : ℕ} (φ : Fin N → ℝ)
    (i j : SpIndex N) : ‖diagonalEigenangleMatrix φ i j‖ ≤ 1 := by
  unfold diagonalEigenangleMatrix
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.diagonal_apply_eq]
    rcases i with i | i <;>
      simp [Complex.norm_exp, Complex.mul_re, Complex.neg_re]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The real characteristic coefficient law follows from the normalized
positive-node characteristic product tests. -/
theorem characteristicCoefficients_map_eq_of_characteristicProducts
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [Fintype ι] [DecidableEq ι] {N : ℕ}
    (M : X → Matrix ι ι ℂ) (hM : Continuous M) (hd : Fintype.card ι ≤ 2 * N)
    (hreal : ∀ A j, ((((M A).charpolyRev.coeff j).re : ℝ) : ℂ) = (M A).charpolyRev.coeff j)
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure (Fin N → ℝ)} [IsFiniteMeasure ν]
    (htest : ∀ (k : ℕ) (z : Fin k → ℝ), (∀ i, 0 < z i) →
      (∫ A, ∏ i, (1 - (z i : ℂ) • M A).det ∂μ) =
        ∫ φ, ∏ i, (1 - (z i : ℂ) • diagonalEigenangleMatrix φ).det ∂ν) :
    μ.map (matrixRealCoefficients (2 * N) ∘ M) =
      ν.map (matrixRealCoefficients (2 * N) ∘ @diagonalEigenangleMatrix N) := by
  let d := 2 * N
  let f : X → Fin (d + 1) → ℝ := matrixRealCoefficients d ∘ M
  let g : (Fin N → ℝ) → Fin (d + 1) → ℝ :=
    matrixRealCoefficients d ∘ @diagonalEigenangleMatrix N
  let B : Set (SpMatrix N) := {A | ∀ i j, A i j ∈ Metric.closedBall (0 : ℂ) 1}
  let K := Set.range f ∪ matrixRealCoefficients d '' B
  have hf : Continuous f := (continuous_matrixRealCoefficients d).comp hM
  have hg : Continuous g := (continuous_matrixRealCoefficients d).comp (continuous_diagonalEigenangleMatrix N)
  have hB : IsCompact B := isCompact_pi_infinite fun _ : SpIndex N =>
    isCompact_pi_infinite fun _ : SpIndex N => isCompact_closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_range hf).union (hB.image (continuous_matrixRealCoefficients d))
  have hfK (x : X) : f x ∈ K := Or.inl (Set.mem_range_self x)
  have hgK (φ : Fin N → ℝ) : g φ ∈ K := by
    apply Or.inr
    refine ⟨diagonalEigenangleMatrix φ, ?_, rfl⟩
    intro i j
    simpa only [Metric.mem_closedBall, dist_zero_right] using diagonalEigenangleMatrix_norm_le_one φ i j
  have hcard : Fintype.card (SpIndex N) ≤ d := (card_spIndex N).le
  change μ.map f = ν.map g
  apply map_eq_of_integral_characteristicProducts hK hf.measurable hg.measurable hfK hgK
  · intro A z _
    exact matrix_eval_eq_realCoefficients (M A) d hd (hreal A) z
  · intro φ z _
    exact matrix_eval_eq_realCoefficients (diagonalEigenangleMatrix φ) d hcard
      (torus_charpolyRev_coeff_real φ) z
  · exact htest

private theorem integral_angularJoint_eq_of_coefficientLaw
    {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [Fintype ι] [DecidableEq ι] {N : ℕ}
    (M : X → Matrix ι ι ℂ) (hM : Continuous M) (hd : Fintype.card ι ≤ 2 * N)
    (hreal : ∀ A j, ((((M A).charpolyRev.coeff j).re : ℝ) : ℂ) = (M A).charpolyRev.coeff j)
    {μ : Measure X} {ν : Measure (Fin N → ℝ)}
    (hlaw : μ.map (matrixRealCoefficients (2 * N) ∘ M) =
      ν.map (matrixRealCoefficients (2 * N) ∘ @diagonalEigenangleMatrix N))
    {m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ) :
    (∫ A, angularJointIntegrand (M A) h₀ h ∂μ) =
      ∫ φ, torusAngularJointIntegrand h₀ h φ ∂ν := by
  let d := 2 * N
  let f : X → Fin (d + 1) → ℝ := matrixRealCoefficients d ∘ M
  let g : (Fin N → ℝ) → Fin (d + 1) → ℝ :=
    matrixRealCoefficients d ∘ @diagonalEigenangleMatrix N
  have hf : Continuous f := (continuous_matrixRealCoefficients d).comp hM
  have hg : Continuous g := (continuous_matrixRealCoefficients d).comp (continuous_diagonalEigenangleMatrix N)
  have hcard : Fintype.card (SpIndex N) ≤ d := (card_spIndex N).le
  change μ.map f = ν.map g at hlaw
  have hΦ : Measurable (angularJointFromCoefficients (d := d) h₀ h) :=
    measurable_angularJointFromCoefficients h₀ h
  simp_rw [fun A => angularJointIntegrand_eq_coefficients (M A) d hd (hreal A) h₀ h]
  have htor (φ : Fin N → ℝ) :
      torusAngularJointIntegrand h₀ h φ = angularJointFromCoefficients h₀ h (g φ) := by
    rw [← angularJointIntegrand_eq_torus_of_charpoly (diagonalEigenangleMatrix φ) φ h₀ h
      (charpoly_diagonalEigenangleMatrix φ)]
    exact angularJointIntegrand_eq_coefficients _ d hcard (torus_charpolyRev_coeff_real φ) h₀ h
  simp_rw [htor]
  change (∫ A, angularJointFromCoefficients h₀ h (f A) ∂μ) =
    ∫ φ, angularJointFromCoefficients h₀ h (g φ) ∂ν
  rw [← integral_map hf.measurable.aemeasurable hΦ.aestronglyMeasurable,
    ← integral_map hg.measurable.aemeasurable hΦ.aestronglyMeasurable, hlaw]

/-- Normalized Haar characteristic-product tests for the symplectic torus. -/
def USpCharacteristicProductTests : Prop :=
  ∀ (N k : ℕ) (z : Fin k → ℝ), (∀ i, 0 < z i) →
    (∫ A : Sp N, ∏ i, (1 - (z i : ℂ) • spMatrix A).det ∂spHaar N) =
      ∫ φ, ∏ i, (1 - (z i : ℂ) • diagonalEigenangleMatrix φ).det
        ∂eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))

/-- Normalized Haar characteristic-product tests for the even orthogonal torus. -/
def SOCharacteristicProductTests : Prop :=
  ∀ (N k : ℕ) (z : Fin k → ℝ), (∀ i, 0 < z i) →
    (∫ A : SO N, ∏ i, (1 - (z i : ℂ) • soComplexMatrix A).det ∂soHaar N) =
      ∫ φ, ∏ i, (1 - (z i : ℂ) • diagonalEigenangleMatrix φ).det
        ∂eigenangleLaw N (fun _ => 1)

theorem uspCharacteristicCoefficients_map_eq_torus
    (hTests : USpCharacteristicProductTests) (N : ℕ) :
    (spHaar N).map (matrixRealCoefficients (2 * N) ∘ spMatrix) =
      (eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))).map
        (matrixRealCoefficients (2 * N) ∘ @diagonalEigenangleMatrix N) := by
  have hmap : (eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))).map eigenangleCoordinates =
      jacobiLaw N (1 / 2) (1 / 2) := by
    simpa only [Real.rpow_zero, one_mul, zero_add] using map_usp_eigenangleLaw_eq_jacobiLaw N 0
  have hp := jacobi_isProbability N (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  let _ : IsProbabilityMeasure (eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_eigenangleCoordinates N).aemeasurable).1 (hmap ▸ hp)
  exact characteristicCoefficients_map_eq_of_characteristicProducts spMatrix (continuous_spMatrix N)
    (card_spIndex N).le (fun A j => spMatrix_charpolyRev_coeff_real A j) (hTests N)

theorem soCharacteristicCoefficients_map_eq_torus
    (hTests : SOCharacteristicProductTests) (N : ℕ) :
    (soHaar N).map (matrixRealCoefficients (2 * N) ∘ soComplexMatrix) =
      (eigenangleLaw N (fun _ => 1)).map
        (matrixRealCoefficients (2 * N) ∘ @diagonalEigenangleMatrix N) := by
  have hmap : (eigenangleLaw N (fun _ => 1)).map eigenangleCoordinates =
      jacobiLaw N (-1 / 2) (-1 / 2) := by
    simpa only [Real.rpow_zero, zero_sub, neg_div] using map_so_eigenangleLaw_eq_jacobiLaw N 0
  have hp := jacobi_isProbability N (-1 / 2) (-1 / 2) (by norm_num) (by norm_num)
  let _ : IsProbabilityMeasure (eigenangleLaw N (fun _ => 1)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_eigenangleCoordinates N).aemeasurable).1 (hmap ▸ hp)
  exact characteristicCoefficients_map_eq_of_characteristicProducts soComplexMatrix (continuous_soComplexMatrix N)
    (card_soIndex N).le (fun A j => soMatrix_charpolyRev_coeff_real A j) (hTests N)


theorem uspJointMoment_eq_torus_of_characteristicProducts
    (hTests : USpCharacteristicProductTests) (N : ℕ) {m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ) :
    uspJointMoment N h₀ h =
      ∫ φ, torusAngularJointIntegrand h₀ h φ ∂eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ)) :=
  integral_angularJoint_eq_of_coefficientLaw spMatrix (continuous_spMatrix N)
    (card_spIndex N).le (fun A j => spMatrix_charpolyRev_coeff_real A j)
    (uspCharacteristicCoefficients_map_eq_torus hTests N) h₀ h

theorem soJointMoment_eq_torus_of_characteristicProducts
    (hTests : SOCharacteristicProductTests) (N : ℕ) {m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ) :
    soJointMoment N h₀ h =
      ∫ φ, torusAngularJointIntegrand h₀ h φ ∂eigenangleLaw N (fun _ => 1) :=
  integral_angularJoint_eq_of_coefficientLaw soComplexMatrix (continuous_soComplexMatrix N)
    (card_soIndex N).le (fun A j => soMatrix_charpolyRev_coeff_real A j)
    (soCharacteristicCoefficients_map_eq_torus hTests N) h₀ h

/-- The symplectic asymptotic after the scalar Barnes limit and the Haar product tests. -/
theorem theorem1_3_USp_of_characteristicProducts
    (hTests : USpCharacteristicProductTests) (hBarnes : UnitaryPureBarnesLimit) :
    Theorem1_3_USp := by
  intro m h₀ h ν hh₀ hh hν
  have hs : 0 ≤ h₀ + ∑ i, h i := add_nonneg hh₀ (Finset.sum_nonneg fun i _ => hh i)
  have hP := tendsto_uspTorusPureMoment_of_unitaryBarnes hBarnes hs
  obtain ⟨hI, hL⟩ := tendsto_usp_torusAngularJointMoment_of_pure h₀ h hh₀ hh hν hP
  refine ⟨hI, ?_⟩
  simp_rw [uspJointMoment_eq_torus_of_characteristicProducts hTests]
  exact hL

/-- The even orthogonal asymptotic after the scalar Barnes limit and the Haar product tests. -/
theorem theorem1_3_SO_of_characteristicProducts
    (hTests : SOCharacteristicProductTests) (hBarnes : UnitaryPureBarnesLimit) :
    Theorem1_3_SO := by
  intro m h₀ h ν hh₀ hh hν
  have hs : 0 ≤ h₀ + ∑ i, h i := add_nonneg (by linarith) (Finset.sum_nonneg fun i _ => hh i)
  have hP := tendsto_soTorusPureMoment_of_unitaryBarnes hBarnes hs
  obtain ⟨hI, hL⟩ := tendsto_so_torusAngularJointMoment_of_pure h₀ h hh₀ hh hν hP
  refine ⟨hI, ?_⟩
  simp_rw [soJointMoment_eq_torus_of_characteristicProducts hTests]
  exact hL

end SymplecticOrthogonal
