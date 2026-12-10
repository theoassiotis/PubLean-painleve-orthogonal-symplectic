module

public import PainleveOrthogonalSymplectic.RHCircleFredholmScalar
public import PainleveOrthogonalSymplectic.RHMatchingTimeOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
import all PainleveOrthogonalSymplectic.CircleCauchy
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Tactic

/-! Compact parametrices for the clockwise circle equation. -/

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ENNReal Topology

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

section ProjectedProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- One minus the product of the two projected multipliers is an exact sum
of terms containing the projection commutator. -/
theorem one_sub_projectedMultiplier_mul (P M N : E →L[ℂ] E)
    (hP : P * P = P) (hMN : M * N = 1) :
    1 - (1 - P + P * M) * (1 - P + P * N) =
      -(P * M - M * P) * (1 - P) + P * (P * M - M * P) * N := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      _ = 1 - P - P + P * P := by noncomm_ring
      _ = _ := by rw [hP]; abel
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have h₁ : (1 - P + P * M) * (1 - P + P * N) =
      (1 - P) + P * M * (1 - P) + P * M * P * N := by
    calc
      _ = (1 - P) * (1 - P) + (1 - P) * P * N + P * M * (1 - P) + P * M * P * N := by
        noncomm_ring
      _ = _ := by rw [hQ, hQP, zero_mul, add_zero]
  have h₂ : (P * M - M * P) * (1 - P) = P * M * (1 - P) := by
    rw [sub_mul, mul_assoc M P, hPQ, mul_zero, sub_zero]
  have h₃ : P * (P * M - M * P) * N = P - P * M * P * N := by
    rw [mul_sub, sub_mul, ← mul_assoc P P M, hP, mul_assoc P M N, hMN, mul_one,
      ← mul_assoc P M P]
  rw [h₁, neg_mul, h₂, h₃]
  abel

/-- A projected multiplier has a compact right parametrix error as soon as
the ordinary multiplier is invertible and its projection commutator is compact. -/
theorem isCompactOperator_one_sub_projectedMultiplier_mul (P M N : E →L[ℂ] E)
    (hP : P * P = P) (hMN : M * N = 1) (hPM : IsCompactOperator (P * M - M * P : E →L[ℂ] E)) :
    IsCompactOperator (1 - (1 - P + P * M) * (1 - P + P * N) : E →L[ℂ] E) := by
  rw [one_sub_projectedMultiplier_mul P M N hP hMN]
  exact ((hPM.comp_clm (1 - P)).neg).add ((hPM.clm_comp P).comp_clm N)

end ProjectedProduct

section HilbertTransport

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem isCompactOperator_conj (e : E ≃L[ℂ] H) {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) : IsCompactOperator (e.conjContinuousAlgEquiv K) := by
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  exact (hK.comp_clm e.symm.toContinuousLinearMap).clm_comp e.toContinuousLinearMap

/-- The compact-parametrix Fredholm criterion transports to an equivalent
norm, in particular to the entrywise maximum norm on matrix circle L². -/
theorem isFredholm_of_compact_parametrix_equiv (e : E ≃L[ℂ] H) (A B : E →L[ℂ] E)
    (hLeft : IsCompactOperator (1 - B.comp A : E →L[ℂ] E))
    (hRight : IsCompactOperator (1 - A.comp B : E →L[ℂ] E)) : A.IsFredholm := by
  let F := e.conjContinuousAlgEquiv
  have hLeft' := isCompactOperator_conj e hLeft
  have hRight' := isCompactOperator_conj e hRight
  change IsCompactOperator (F (1 - B * A)) at hLeft'
  change IsCompactOperator (F (1 - A * B)) at hRight'
  simp only [map_sub, map_one, map_mul] at hLeft' hRight'
  have hF := isFredholm_of_compact_parametrix (F A) (F B) hLeft' hRight'
  dsimp [F] at hF
  simpa only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply,
    ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv] using hF

end HilbertTransport

section MatrixCircle

variable (ι : Type*) [Fintype ι] (T : ℝ) [Fact (0 < T)]

/-- The Hilbert norm on the same finite family of matrix entries, only used
for compact approximation. Boundary formulas keep their original norm. -/
abbrev MatrixCircleHilbert := PiLp 2 (fun _ : ι => PiLp 2 (fun _ : ι => CircleL2 T))

def matrixCircleHilbertEquiv : MatrixCircleL2 ι T ≃L[ℂ] MatrixCircleHilbert ι T :=
  (ContinuousLinearEquiv.piCongrRight fun _ : ι =>
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => CircleL2 T)).symm).trans
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => PiLp 2 (fun _ : ι => CircleL2 T))).symm

/-- Minus the clockwise interior Cauchy operator is the nonnegative-mode projection. -/
def matrixCircleInteriorProjection : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T :=
  -matrixCircleCauchyMinus ι T

theorem matrixCircleInteriorProjection_mul_self :
    matrixCircleInteriorProjection ι T * matrixCircleInteriorProjection ι T =
      matrixCircleInteriorProjection ι T := by
  unfold matrixCircleInteriorProjection
  ext1 f
  funext i j
  change (-(matrixCircleCauchyMinus ι T) (-(matrixCircleCauchyMinus ι T) f)) i j = _
  simp only [Pi.neg_apply, matrixCircleCauchyMinus_apply, map_neg, neg_neg]
  exact DFunLike.congr_fun (circleCauchyMinus_comp_self T) (f i j)

theorem isFredholm_matrixCircle_of_compact_parametrix
    (A B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)
    (hLeft : IsCompactOperator (1 - B.comp A : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T))
    (hRight : IsCompactOperator (1 - A.comp B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T)) :
    A.IsFredholm := isFredholm_of_compact_parametrix_equiv (matrixCircleHilbertEquiv ι T) A B hLeft hRight

/-- Take the entrywise `L∞` class of a continuous matrix symbol. -/
def matrixCircleSymbol (J : ι → ι → C(AddCircle T, ℂ)) : MatrixCircleLInf ι T :=
  fun i j => ContinuousMap.toLp ∞ (@AddCircle.haarAddCircle T _) ℂ (J i j)

omit [Fintype ι] in
theorem coeFn_matrixCircleSymbol (J : ι → ι → C(AddCircle T, ℂ)) (i j : ι) :
    (matrixCircleSymbol ι T J i j : AddCircle T → ℂ) =ᵐ[@AddCircle.haarAddCircle T _] J i j :=
  ContinuousMap.coeFn_toLp (@AddCircle.haarAddCircle T _) (J i j) (p := ∞) (𝕜 := ℂ)

private def matrixCircleEntry (i j : ι) : MatrixCircleL2 ι T →L[ℂ] CircleL2 T :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => CircleL2 T) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ι → CircleL2 T) i)

private def matrixCirclePlace [DecidableEq ι] (i j : ι) : CircleL2 T →L[ℂ] MatrixCircleL2 ι T :=
  (ContinuousLinearMap.single ℂ (fun _ : ι => ι → CircleL2 T) i).comp
    (ContinuousLinearMap.single ℂ (fun _ : ι => CircleL2 T) j)

private theorem matrixCircleRightJump_symbol_apply (J : ι → ι → C(AddCircle T, ℂ))
    (f : MatrixCircleL2 ι T) (i j : ι) :
    matrixCircleRightJump (matrixCircleSymbol ι T J) f i j =
      ∑ k : ι, circleContinuousMultiplier T (J k j) (f i k) := by
  change (∑ k : ι, matrixCircleSymbol ι T J k j • f i k) = _
  exact Finset.sum_congr rfl fun k _ => (circleLInfMultiplier_apply T _ _).symm

/-- A continuous matrix multiplier has compact commutator with the clockwise
Cauchy projection. Each term is a scalar commutator between two coordinates. -/
theorem isCompactOperator_matrixCircleInteriorProjection_commutator
    (J : ι → ι → C(AddCircle T, ℂ)) :
    IsCompactOperator (matrixCircleInteriorProjection ι T *
      matrixCircleRightJump (matrixCircleSymbol ι T J) -
      matrixCircleRightJump (matrixCircleSymbol ι T J) * matrixCircleInteriorProjection ι T :
        MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T) := by
  classical
  let E := MatrixCircleL2 ι T
  let K (i j k : ι) : E →L[ℂ] E :=
    (matrixCirclePlace ι T i j).comp ((-(circleCauchyPlusCommutator T (J k j))).comp
      (matrixCircleEntry ι T i k))
  have hK (i j k : ι) : IsCompactOperator (K i j k) :=
    (((isCompactOperator_circleCauchyPlusCommutator T (J k j)).neg).comp_clm
      (matrixCircleEntry ι T i k)).clm_comp (matrixCirclePlace ι T i j)
  have hsum : IsCompactOperator (∑ i : ι, ∑ j : ι, ∑ k : ι, K i j k : E →L[ℂ] E) :=
    (compactOperator (RingHom.id ℂ) E E).sum_mem fun i _ =>
      (compactOperator (RingHom.id ℂ) E E).sum_mem fun j _ =>
        (compactOperator (RingHom.id ℂ) E E).sum_mem fun k _ => hK i j k
  suffices matrixCircleInteriorProjection ι T * matrixCircleRightJump (matrixCircleSymbol ι T J) -
      matrixCircleRightJump (matrixCircleSymbol ι T J) * matrixCircleInteriorProjection ι T =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, K i j k by
    rw [this]
    exact hsum
  let P := matrixCircleInteriorProjection ι T
  let M := matrixCircleRightJump (matrixCircleSymbol ι T J)
  change P.comp M - M.comp P = _
  ext1 f
  funext i j
  have hcomm (k : ι) := DFunLike.congr_fun (circleCauchyMinus_commutator_eq_plus T (J k j)) (f i k)
  simp only [sub_apply, ContinuousLinearMap.comp_apply] at hcomm
  simp only [sub_apply, Pi.sub_apply, P, M, K, matrixCirclePlace, matrixCircleEntry,
    ContinuousLinearMap.comp_apply, sum_apply, Finset.sum_apply, matrixCircleInteriorProjection,
    neg_apply, Pi.neg_apply, matrixCircleCauchyMinus_apply, matrixCircleRightJump_symbol_apply,
    map_sum, map_neg, ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]
  trans ∑ k : ι, -circleCauchyPlusCommutator T (J k j) (f i k)
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hcomm k]
    abel
  · symm
    calc
      _ = ∑ l : ι, ∑ k : ι, -Pi.single l
          (circleCauchyPlusCommutator T (J k l) (f i k)) j := by
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same]
        · intro m _ hm
          simp only [Pi.single_eq_of_ne (Ne.symm hm), Pi.zero_apply, neg_zero, Finset.sum_const_zero]
        · simp
      _ = _ := by
        rw [Finset.sum_eq_single j]
        · simp only [Pi.single_eq_same]
        · intro l _ hl
          simp only [Pi.single_eq_of_ne (Ne.symm hl), neg_zero, Finset.sum_const_zero]
        · simp

private theorem coeFn_matrixCircleRightJump_symbol (J : ι → ι → C(AddCircle T, ℂ))
    (f : MatrixCircleL2 ι T) (i j : ι) :
    matrixCircleRightJump (matrixCircleSymbol ι T J) f i j =ᵐ[@AddCircle.haarAddCircle T _]
      fun t => ∑ k : ι, f i k t * J k j t := by
  filter_upwards [coeFn_matrixCircleRightJump (matrixCircleSymbol ι T J) f i j,
    ae_all_iff.mpr (fun k : ι => coeFn_matrixCircleSymbol ι T J k j)] with t hMul hJ
  simp only [hMul, hJ]

private theorem matrixCircleRightJump_symbol_inverse [DecidableEq ι]
    (J K : ι → ι → C(AddCircle T, ℂ))
    (hKJ : ∀ t, Matrix.of (fun i j => K i j t) * Matrix.of (fun i j => J i j t) = 1) :
    matrixCircleRightJump (matrixCircleSymbol ι T J) *
      matrixCircleRightJump (matrixCircleSymbol ι T K) = 1 := by
  ext1 f
  funext i j
  change matrixCircleRightJump (matrixCircleSymbol ι T J)
    (matrixCircleRightJump (matrixCircleSymbol ι T K) f) i j = f i j
  apply Lp.ext
  filter_upwards [coeFn_matrixCircleRightJump_symbol ι T J
      (matrixCircleRightJump (matrixCircleSymbol ι T K) f) i j,
    ae_all_iff.mpr (fun k : ι => coeFn_matrixCircleRightJump_symbol ι T K f i k)] with t hJ hK
  simp only [hJ, hK]
  let f₀ : Matrix ι ι ℂ := fun r c => f r c t
  let J₀ : Matrix ι ι ℂ := fun r c => J r c t
  let K₀ : Matrix ι ι ℂ := fun r c => K r c t
  change ((f₀ * K₀) * J₀) i j = f₀ i j
  rw [Matrix.mul_assoc, show K₀ * J₀ = 1 from hKJ t, Matrix.mul_one]

/-- The projected operator of a continuous and pointwise invertible matrix
symbol is Fredholm. The displayed inverse symbol gives its compact parametrix. -/
theorem matrixCircleProjectedMultiplier_parametrix [DecidableEq ι]
    (J K : ι → ι → C(AddCircle T, ℂ))
    (hKJ : ∀ t, Matrix.of (fun i j => K i j t) * Matrix.of (fun i j => J i j t) = 1)
    (hJK : ∀ t, Matrix.of (fun i j => J i j t) * Matrix.of (fun i j => K i j t) = 1) :
    let P := matrixCircleInteriorProjection ι T
    let M := matrixCircleRightJump (matrixCircleSymbol ι T J)
    let N := matrixCircleRightJump (matrixCircleSymbol ι T K)
    let A := 1 - P + P * M
    let B := 1 - P + P * N
    IsCompactOperator (1 - B * A : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T) ∧
    IsCompactOperator (1 - A * B : MatrixCircleL2 ι T →L[ℂ] MatrixCircleL2 ι T) ∧ A.IsFredholm := by
  dsimp only
  let P := matrixCircleInteriorProjection ι T
  let M := matrixCircleRightJump (matrixCircleSymbol ι T J)
  let N := matrixCircleRightJump (matrixCircleSymbol ι T K)
  have hP : P * P = P := matrixCircleInteriorProjection_mul_self ι T
  have hLeft := isCompactOperator_one_sub_projectedMultiplier_mul P N M hP
    (matrixCircleRightJump_symbol_inverse ι T K J hJK)
    (isCompactOperator_matrixCircleInteriorProjection_commutator ι T K)
  have hRight := isCompactOperator_one_sub_projectedMultiplier_mul P M N hP
    (matrixCircleRightJump_symbol_inverse ι T J K hKJ)
    (isCompactOperator_matrixCircleInteriorProjection_commutator ι T J)
  exact ⟨hLeft, hRight, isFredholm_matrixCircle_of_compact_parametrix ι T _ _ hLeft hRight⟩

end MatrixCircle

section RHCircle

open scoped Matrix Matrix.Norms.Operator

variable {T : ℝ} [Fact (0 < T)]

/-- Entrywise continuous representatives of a physical matrix symbol. -/
def rhCircleSymbol (D : C(AddCircle T, RHMatrix)) (i j : Fin 2) : C(AddCircle T, ℂ) :=
  ⟨fun t => D t i j, (rhEntryCLM i j).continuous.comp D.continuous⟩

private theorem matrixCircleRightJump_one_add_symbol (D : C(AddCircle T, RHMatrix)) :
    matrixCircleRightJump (matrixCircleSymbol (Fin 2) T (rhCircleSymbol (1 + D))) =
      1 + matrixCircleRightJump (matrixCircleSymbol (Fin 2) T (rhCircleSymbol D)) := by
  ext1 f
  funext i j
  change matrixCircleRightJump (matrixCircleSymbol (Fin 2) T (rhCircleSymbol (1 + D))) f i j =
    f i j + matrixCircleRightJump (matrixCircleSymbol (Fin 2) T (rhCircleSymbol D)) f i j
  apply Lp.ext
  filter_upwards [coeFn_matrixCircleRightJump_symbol (Fin 2) T (rhCircleSymbol (1 + D)) f i j,
    coeFn_matrixCircleRightJump_symbol (Fin 2) T (rhCircleSymbol D) f i j,
    Lp.coeFn_add (f i j) (matrixCircleRightJump (matrixCircleSymbol (Fin 2) T (rhCircleSymbol D)) f i j)]
    with t hOne hDefect hAdd
  rw [hOne, hAdd, Pi.add_apply, hDefect]
  let F : RHMatrix := fun k l => f k l t
  change (F * (1 + D t)) i j = F i j + (F * D t) i j
  rw [mul_add, mul_one, Matrix.add_apply]

/-- The true circle operator `1 − C₋(· Δ)` has compact errors for the
parametrix built from the inverse of the determinant-one jump `1 + Δ`. -/
theorem matrixCircleSmallNormOperator_parametrix_of_det_one
    (D : C(AddCircle T, RHMatrix)) (hD : ∀ t, (1 + D t).det = 1) :
    let Δ := matrixCircleSymbol (Fin 2) T (rhCircleSymbol D)
    let A := 1 - matrixCircleSmallNormOperator Δ
    ∃ B : MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T,
      IsCompactOperator (1 - B.comp A : MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T) ∧
      IsCompactOperator (1 - A.comp B : MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T) ∧
      A.IsFredholm := by
  let J : C(AddCircle T, RHMatrix) := 1 + D
  let K : C(AddCircle T, RHMatrix) := ⟨fun t => (J t).adjugate, J.continuous.matrix_adjugate⟩
  let P := matrixCircleInteriorProjection (Fin 2) T
  let M := matrixCircleRightJump (matrixCircleSymbol (Fin 2) T (rhCircleSymbol J))
  let N := matrixCircleRightJump (matrixCircleSymbol (Fin 2) T (rhCircleSymbol K))
  have hKJ (t : AddCircle T) : K t * J t = 1 := by
    change (1 + D t).adjugate * (1 + D t) = 1
    rw [Matrix.adjugate_mul, hD t, one_smul]
  have hJK (t : AddCircle T) : J t * K t = 1 := by
    change (1 + D t) * (1 + D t).adjugate = 1
    rw [Matrix.mul_adjugate, hD t, one_smul]
  have hA : 1 - P + P * M = 1 - matrixCircleSmallNormOperator
      (matrixCircleSymbol (Fin 2) T (rhCircleSymbol D)) := by
    rw [show M = _ from matrixCircleRightJump_one_add_symbol D, mul_add, mul_one]
    have hSign : P * matrixCircleRightJump (matrixCircleSymbol (Fin 2) T (rhCircleSymbol D)) =
        -matrixCircleSmallNormOperator (matrixCircleSymbol (Fin 2) T (rhCircleSymbol D)) := by
      change (-matrixCircleCauchyMinus (Fin 2) T).comp
        (matrixCircleRightJump (matrixCircleSymbol (Fin 2) T (rhCircleSymbol D))) = _
      rw [neg_comp, matrixCircleSmallNormOperator]
    rw [hSign]
    abel
  obtain ⟨hLeft, hRight, hFred⟩ := matrixCircleProjectedMultiplier_parametrix (Fin 2) T
    (rhCircleSymbol J) (rhCircleSymbol K) hKJ hJK
  change IsCompactOperator (1 - (1 - P + P * N) * (1 - P + P * M) :
    MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T) at hLeft
  change IsCompactOperator (1 - (1 - P + P * M) * (1 - P + P * N) :
    MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T) at hRight
  change (1 - P + P * M).IsFredholm at hFred
  rw [hA] at hLeft hRight hFred
  exact ⟨1 - P + P * N, hLeft, hRight, hFred⟩

end RHCircle

end PainleveOrthogonalSymplectic
