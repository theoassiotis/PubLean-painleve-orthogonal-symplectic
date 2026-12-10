module

public import PainleveOrthogonalSymplectic.RHFiniteSegmentInteractions
public import PainleveOrthogonalSymplectic.RHMatchingTimeOperator
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic

/-! Bounded multiplication by an error-contour jump symbol, using the
genuine Hölder products of the angular and segment representatives. -/

open MeasureTheory Set
open scoped ENNReal Matrix

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

abbrev finiteSegmentJumpMeasure (L : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).restrict (Iic L)

abbrev MatrixFiniteSegmentLInf (L : ℝ) := Fin 2 → Fin 2 → Lp ℂ ∞ (finiteSegmentJumpMeasure L)

private def finiteSegmentScalarMultiply (L : ℝ) :
    Lp ℂ ∞ (finiteSegmentJumpMeasure L) →L[ℂ] FiniteSegmentL2 L →L[ℂ] FiniteSegmentL2 L :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (finiteSegmentJumpMeasure L) ∞ 2 2

private theorem finiteSegmentScalarMultiply_apply (L : ℝ) (d : Lp ℂ ∞ (finiteSegmentJumpMeasure L))
    (f : FiniteSegmentL2 L) : finiteSegmentScalarMultiply L d f = (d • f : FiniteSegmentL2 L) := by
  rw [finiteSegmentScalarMultiply, ContinuousLinearMap.holderL_apply_apply]
  rfl

/-- Actual matrix right multiplication on the finite arc-length segment. -/
@[no_expose] def matrixFiniteSegmentRightJump {L : ℝ} (d : MatrixFiniteSegmentLInf L) :
    MatrixFiniteSegmentL2 (Fin 2) L →L[ℂ] MatrixFiniteSegmentL2 (Fin 2) L :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    ∑ k : Fin 2, ((finiteSegmentScalarMultiply L) (d k j)).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => FiniteSegmentL2 L) k).comp
        (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin 2 => Fin 2 → FiniteSegmentL2 L) i))

theorem matrixFiniteSegmentRightJump_apply {L : ℝ} (d : MatrixFiniteSegmentLInf L)
    (f : MatrixFiniteSegmentL2 (Fin 2) L) (i j : Fin 2) :
    matrixFiniteSegmentRightJump d f i j = ∑ k : Fin 2, d k j • f i k := by
  simp [matrixFiniteSegmentRightJump, finiteSegmentScalarMultiply_apply]

theorem norm_matrixFiniteSegmentRightJump_le {L : ℝ} (d : MatrixFiniteSegmentLInf L) :
    ‖matrixFiniteSegmentRightJump d‖ ≤ 2 * ‖d‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [matrixFiniteSegmentRightJump_apply]
  calc
    _ ≤ ∑ k : Fin 2, ‖(d k j • f i k : FiniteSegmentL2 L)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 2, ‖d‖ * ‖f‖ := by
      apply Finset.sum_le_sum
      intro k _
      exact (Lp.norm_smul_le (r := 2) (d k j) (f i k)).trans
        (mul_le_mul ((norm_le_pi_norm (d k) j).trans (norm_le_pi_norm d k))
          ((norm_le_pi_norm (f i) k).trans (norm_le_pi_norm f i)) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp [two_mul, add_mul]

private theorem matrixFiniteSegmentRightJump_add {L : ℝ} (d e : MatrixFiniteSegmentLInf L) :
    matrixFiniteSegmentRightJump (d + e) = matrixFiniteSegmentRightJump d + matrixFiniteSegmentRightJump e := by
  apply ContinuousLinearMap.ext
  intro f
  funext i j
  simp only [add_apply, Pi.add_apply, matrixFiniteSegmentRightJump_apply,
    Lp.smul_add, Finset.sum_add_distrib]

private theorem matrixFiniteSegmentRightJump_smul {L : ℝ} (c : ℂ) (d : MatrixFiniteSegmentLInf L) :
    matrixFiniteSegmentRightJump (c • d) = c • matrixFiniteSegmentRightJump d := by
  apply ContinuousLinearMap.ext
  intro f
  funext i j
  simp only [smul_apply, Pi.smul_apply, matrixFiniteSegmentRightJump_apply,
    Lp.smul_assoc, Finset.smul_sum]

/-- The actual segment multiplier is bounded linear in the jump symbol. -/
@[no_expose] def matrixFiniteSegmentRightJumpCLM (L : ℝ) :
    MatrixFiniteSegmentLInf L →L[ℂ]
      (MatrixFiniteSegmentL2 (Fin 2) L →L[ℂ] MatrixFiniteSegmentL2 (Fin 2) L) :=
  ({ toFun := matrixFiniteSegmentRightJump
     map_add' := matrixFiniteSegmentRightJump_add
     map_smul' := matrixFiniteSegmentRightJump_smul } :
      MatrixFiniteSegmentLInf L →ₗ[ℂ] _).mkContinuous 2 norm_matrixFiniteSegmentRightJump_le

variable {κ : Type*} [Fintype κ]

abbrev FiniteErrorContourLInf (L : κ → ℝ) :=
  (MatrixCircleLInf (Fin 2) (2*Real.pi) × MatrixCircleLInf (Fin 2) (2*Real.pi)) ×
    ((j : κ) → MatrixFiniteSegmentLInf (L j))

/-- Right multiplication by the matrix symbol on the actual finite contour.
Each angular entry uses normalized Haar and each segment uses arc length. -/
def finiteErrorContourRightJump {L : κ → ℝ} (D : FiniteErrorContourLInf L) :
    FiniteErrorContourL2 (Fin 2) κ L →L[ℂ] FiniteErrorContourL2 (Fin 2) κ L :=
  let F := ContinuousLinearMap.fst ℂ (TwoCircleL2 (Fin 2) (2*Real.pi))
    ((j : κ) → MatrixFiniteSegmentL2 (Fin 2) (L j))
  let S := ContinuousLinearMap.snd ℂ (TwoCircleL2 (Fin 2) (2*Real.pi))
    ((j : κ) → MatrixFiniteSegmentL2 (Fin 2) (L j))
  let G₀ := ContinuousLinearMap.fst ℂ (MatrixCircleL2 (Fin 2) (2*Real.pi))
    (MatrixCircleL2 (Fin 2) (2*Real.pi))
  let G₁ := ContinuousLinearMap.snd ℂ (MatrixCircleL2 (Fin 2) (2*Real.pi))
    (MatrixCircleL2 (Fin 2) (2*Real.pi))
  (((matrixCircleRightJump D.1.1).comp (G₀.comp F)).prod
    ((matrixCircleRightJump D.1.2).comp (G₁.comp F))).prod
      (ContinuousLinearMap.pi fun j => (matrixFiniteSegmentRightJump (D.2 j)).comp
        ((ContinuousLinearMap.proj j).comp S))

theorem finiteErrorContourRightJump_apply {L : κ → ℝ} (D : FiniteErrorContourLInf L)
    (f : FiniteErrorContourL2 (Fin 2) κ L) :
    finiteErrorContourRightJump D f =
      ((matrixCircleRightJump D.1.1 f.1.1, matrixCircleRightJump D.1.2 f.1.2),
        fun j => matrixFiniteSegmentRightJump (D.2 j) (f.2 j)) := rfl

theorem norm_finiteErrorContourRightJump_le {L : κ → ℝ} (D : FiniteErrorContourLInf L) :
    ‖finiteErrorContourRightJump D‖ ≤ 2*‖D‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [finiteErrorContourRightJump_apply]
  apply (max_le_iff).mpr
  constructor
  · apply (max_le_iff).mpr
    constructor
    · have hD : ‖D.1.1‖ ≤ ‖D‖ := (norm_fst_le D.1).trans (norm_fst_le D)
      have hF : ‖f.1.1‖ ≤ ‖f‖ := (norm_fst_le f.1).trans (norm_fst_le f)
      have hJ := (matrixCircleRightJump D.1.1).le_opNorm f.1.1
      have hJ' : ‖matrixCircleRightJump D.1.1‖ ≤ 2 * ‖D.1.1‖ := by
        simpa using norm_matrixCircleRightJump_le D.1.1
      exact hJ.trans (mul_le_mul (hJ'.trans (mul_le_mul_of_nonneg_left hD (by positivity)))
        hF (norm_nonneg _) (by positivity))
    · have hD : ‖D.1.2‖ ≤ ‖D‖ := (norm_snd_le D.1).trans (norm_fst_le D)
      have hF : ‖f.1.2‖ ≤ ‖f‖ := (norm_snd_le f.1).trans (norm_fst_le f)
      have hJ := (matrixCircleRightJump D.1.2).le_opNorm f.1.2
      have hJ' : ‖matrixCircleRightJump D.1.2‖ ≤ 2 * ‖D.1.2‖ := by
        simpa using norm_matrixCircleRightJump_le D.1.2
      exact hJ.trans (mul_le_mul (hJ'.trans (mul_le_mul_of_nonneg_left hD (by positivity)))
        hF (norm_nonneg _) (by positivity))
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have hD : ‖D.2 j‖ ≤ ‖D‖ := (norm_le_pi_norm D.2 j).trans (norm_snd_le D)
    have hF : ‖f.2 j‖ ≤ ‖f‖ := (norm_le_pi_norm f.2 j).trans (norm_snd_le f)
    have hJ := (matrixFiniteSegmentRightJump (D.2 j)).le_opNorm (f.2 j)
    exact hJ.trans (mul_le_mul ((norm_matrixFiniteSegmentRightJump_le (D.2 j)).trans
      (mul_le_mul_of_nonneg_left hD (by positivity))) hF (norm_nonneg _) (by positivity))

/-- Bounded dependence of the full finite-contour multiplication operator on
its symbol. In particular, norm derivatives of the symbol give norm
derivatives of the operator once applied along the time axis. -/
@[no_expose] def finiteErrorContourRightJumpCLM (L : κ → ℝ) :
    FiniteErrorContourLInf L →L[ℂ]
      (FiniteErrorContourL2 (Fin 2) κ L →L[ℂ] FiniteErrorContourL2 (Fin 2) κ L) :=
  ({ toFun := finiteErrorContourRightJump
     map_add' := by
       intro D E
       apply ContinuousLinearMap.ext
       intro f
       simp only [finiteErrorContourRightJump_apply, add_apply, Prod.fst_add, Prod.snd_add,
         Pi.add_apply, matrixCircleRightJump_add_jump, matrixFiniteSegmentRightJump_add,
         Prod.mk_add_mk]
       rfl
     map_smul' := by
       intro c D
       apply ContinuousLinearMap.ext
       intro f
       have h₀ : (c • D).1.1 = c • D.1.1 := rfl
       have h₁ : (c • D).1.2 = c • D.1.2 := rfl
       have hS (j : κ) : (c • D).2 j = c • D.2 j := rfl
       simp only [RingHom.id_apply, finiteErrorContourRightJump_apply, smul_apply,
         h₀, h₁, hS, matrixCircleRightJump_smul_jump, matrixFiniteSegmentRightJump_smul,
         Prod.smul_mk]
       rfl } :
      FiniteErrorContourLInf L →ₗ[ℂ] _).mkContinuous 2 norm_finiteErrorContourRightJump_le

theorem finiteErrorContourRightJumpCLM_apply {L : κ → ℝ} (D : FiniteErrorContourLInf L) :
    finiteErrorContourRightJumpCLM L D = finiteErrorContourRightJump D := by
  unfold finiteErrorContourRightJumpCLM
  rfl

theorem norm_finiteErrorContourRightJumpCLM_le (L : κ → ℝ) :
    ‖finiteErrorContourRightJumpCLM L‖ ≤ 2 := by
  unfold finiteErrorContourRightJumpCLM
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _

end PainleveOrthogonalSymplectic
