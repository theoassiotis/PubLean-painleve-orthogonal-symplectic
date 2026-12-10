import ExchangeableArrays.HuaPickrellCorners
import JointMoments.MatrixCorners
import ISDE.InverseWishartFiniteRowTests
import ISDE.Intertwiners.HaarFiniteCorners

/-! The coherent Hermitian corners of the inverse-Laguerre law.

The finite corners are Haar spectral mixtures of the native scale-two
inverse-Laguerre tuple laws. The generic matrix extension and the passage
from finite to infinite permutation invariance are supplied by Joint Moments
and Exchangeable Arrays, respectively.
-/

open MeasureTheory ProbabilityTheory
open OV.MatrixModel
open scoped ProbabilityTheory

noncomputable section

namespace SymplecticOrthogonal

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) (N : ℕ) : MeasurableSpace (Hermitian N) :=
  Subtype.instMeasurableSpace

/-- The beta-two Hermitian corner, in the native inverse-Laguerre scale. -/
def inverseLaguerreCorner (a : ℝ) (ha : -1 < a) (n : ℕ) :
    ProbabilityMeasure (Hermitian (n + 1)) :=
  spectralMixture (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) ⟨a, ha⟩ (n + 1))

theorem inverseLaguerreCorner_coherent (a : ℝ) (ha : -1 < a) (n : ℕ) :
    (inverseLaguerreCorner a ha (n + 1)).toMeasure.map (restrict (Nat.le_succ (n + 1))) =
      (inverseLaguerreCorner a ha n).toMeasure := by
  have hc := OV.Ensembles.inverseLaguerre_consistent 2 (by norm_num) ⟨a, ha⟩ (n + 1)
  norm_num only [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hc
  change (matrixOrbitalKernel (n + 2) ∘ₘ
    (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) ⟨a, ha⟩ (n + 2)).toMeasure).map
    (restrict (Nat.le_succ (n + 1))) = matrixOrbitalKernel (n + 1) ∘ₘ
      (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) ⟨a, ha⟩ (n + 1)).toMeasure
  rw [spectralMixture_compression, hc]

theorem inverseLaguerreCorner_invariant (a : ℝ) (ha : -1 < a) (n : ℕ) :
    UnitarilyInvariant (inverseLaguerreCorner a ha n).toMeasure :=
  spectral_mixture_invariant _

/-- The decreasing eigenvalue row has the normalized companion's density
with the factor `exp (-2/x)` in each coordinate. -/
theorem inverseLaguerreCorner_map_eigenvalues (a : ℝ) (ha : -1 < a) (n : ℕ) :
    (inverseLaguerreCorner a ha n).toMeasure.map (fun A => (eigenvalues A).x) =
      InverseWishart.inverseLaguerreEigenvalueLaw a (n + 1) := by
  change (matrixOrbitalKernel (n + 1) ∘ₘ
    (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) ⟨a, ha⟩ (n + 1)).toMeasure).map
      (OV.Tuple.x ∘ eigenvalues) = _
  rw [← Measure.map_map OV.Tuple.measurable_x (measurable_eigenvalues _),
    spectral_mixture_spectrum, ← ISDE.nativeInverseLaguerrePositiveRow_map_val]
  exact ISDE.nativeInverseLaguerrePositiveRow_map_val_eq a ha (n + 1)

private theorem inverseLaguerreCorner_map_permutation (a : ℝ) (ha : -1 < a)
    (n : ℕ) (e : Equiv.Perm (Fin (n + 1))) :
    (((inverseLaguerreCorner a ha n).toMeasure).map Subtype.val).map
      (fun A => A.submatrix e e) =
      ((inverseLaguerreCorner a ha n).toMeasure).map Subtype.val := by
  let U := CauchyMoments.permutationUnitary e
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate (n + 1)).comp (continuous_const.prodMk continuous_id)).measurable
  have heq : (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => A.submatrix e e) ∘
      (Subtype.val : Hermitian (n + 1) → _) =
      Subtype.val ∘ conjugate U := by
    funext A
    change A.val.submatrix e e =
      ((↑U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * A.val *
        star (↑U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    rw [CauchyMoments.permutationUnitary_conj_matrix]
  rw [Measure.map_map (by fun_prop) measurable_subtype_coe, heq,
    ← Measure.map_map measurable_subtype_coe hU,
    inverseLaguerreCorner_invariant a ha n U]

/-- The coherent native scale-two law, on the exact exchangeable-minor
carrier. -/
def inverseLaguerreMatrixLaw (a : ℝ) (ha : -1 < a) :
    ProbabilityMeasure ExchangeableArrays.InfiniteHermitian :=
  (JointMoments.exists_hermitian_probability_with_corners
    (inverseLaguerreCorner a ha) (inverseLaguerreCorner_coherent a ha)).choose

theorem inverseLaguerreMatrixLaw_map_hermitianCorner (a : ℝ) (ha : -1 < a) (n : ℕ) :
    (inverseLaguerreMatrixLaw a ha).toMeasure.map (ExchangeableArrays.hermitianCorner (n + 1)) =
      (inverseLaguerreCorner a ha n).toMeasure :=
  (JointMoments.exists_hermitian_probability_with_corners
    (inverseLaguerreCorner a ha) (inverseLaguerreCorner_coherent a ha)).choose_spec n

theorem inverseLaguerreMatrixLaw_map_corner (a : ℝ) (ha : -1 < a) (n : ℕ) :
    (inverseLaguerreMatrixLaw a ha).toMeasure.map (ExchangeableArrays.corner (n + 1)) =
      (inverseLaguerreCorner a ha n).toMeasure.map Subtype.val := by
  rw [← inverseLaguerreMatrixLaw_map_hermitianCorner a ha n,
    Measure.map_map measurable_subtype_coe (ExchangeableArrays.measurable_hermitianCorner _)]
  rfl

theorem inverseLaguerreMatrixLaw_invariant (a : ℝ) (ha : -1 < a) :
    ExchangeableArrays.IsPermutationInvariant (inverseLaguerreMatrixLaw a ha).toMeasure := by
  apply ExchangeableArrays.isPermutationInvariant_of_corner_permutations
  intro n e
  rw [inverseLaguerreMatrixLaw_map_corner]
  exact inverseLaguerreCorner_map_permutation a ha n e

/-- The spectral law of each positive-rank corner of the infinite matrix. -/
theorem inverseLaguerreMatrixLaw_map_cornerSpectrumRow (a : ℝ) (ha : -1 < a) (n : ℕ) :
    (inverseLaguerreMatrixLaw a ha).toMeasure.map
      (fun A => (eigenvalues (ExchangeableArrays.hermitianCorner (n + 1) A)).x) =
      InverseWishart.inverseLaguerreEigenvalueLaw a (n + 1) := by
  change (inverseLaguerreMatrixLaw a ha).toMeasure.map
    ((OV.Tuple.x ∘ eigenvalues) ∘ ExchangeableArrays.hermitianCorner (n + 1)) = _
  rw [← Measure.map_map (OV.Tuple.measurable_x.comp (measurable_eigenvalues _))
    (ExchangeableArrays.measurable_hermitianCorner _), inverseLaguerreMatrixLaw_map_hermitianCorner]
  exact inverseLaguerreCorner_map_eigenvalues a ha n

end SymplecticOrthogonal
