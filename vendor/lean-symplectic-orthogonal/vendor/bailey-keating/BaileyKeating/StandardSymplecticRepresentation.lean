import BaileyKeating.CompactAveraging
import BaileyKeating.CompactSymplectic
import Mathlib.Analysis.Matrix.Normed

/-!
# The standard compact symplectic representation

This instantiates compact Haar averaging with the actual defining action of
`Sp(2N)`. Its invariant space is zero, as follows from the central element `-I`.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

abbrev SpVector (N : ℕ) := SpIndex N → ℂ

def standardSpAction (N : ℕ) : Representation ℂ (Sp N) (SpVector N) where
  toFun g := Matrix.toLin' (spMatrix g)
  map_one' := Matrix.toLin'_one
  map_mul' g h := Matrix.toLin'_mul (spMatrix g) (spMatrix h)

/-- Matrix-to-operator conversion with the actual finite-dimensional topologies. -/
def matrixOperator (N : ℕ) : SpMatrix N →L[ℂ] (SpVector N →L[ℂ] SpVector N) :=
  ((LinearMap.toContinuousLinearMap :
    (SpVector N →ₗ[ℂ] SpVector N) ≃ₗ[ℂ] (SpVector N →L[ℂ] SpVector N)).toLinearMap.comp
      (Matrix.toLin' : SpMatrix N ≃ₗ[ℂ] (SpVector N →ₗ[ℂ] SpVector N)).toLinearMap).toContinuousLinearMap

def standardSpRepresentation (N : ℕ) : CompactRepresentation (Sp N) (SpVector N) where
  toRepresentation := standardSpAction N
  continuous := (matrixOperator N).continuous.comp (continuous_spMatrix N)

/-- The actual central matrix `-I` as an element of the compact symplectic group. -/
def spNegOne (N : ℕ) : Sp N :=
  ⟨⟨-1, by constructor <;> simp⟩, by
    change (-1 : SpMatrix N) * Matrix.J (Fin N) ℂ * (-1 : SpMatrix N).transpose = _
    simp⟩

theorem standardSpAction_negOne (N : ℕ) :
    standardSpAction N (spNegOne N) = -LinearMap.id := by
  change Matrix.toLin' (-1 : SpMatrix N) = -LinearMap.id
  rw [map_neg, Matrix.toLin'_one]

/-- No nonzero vector is fixed by every symplectic unitary matrix. -/
theorem standardSp_invariants_eq_bot (N : ℕ) : (standardSpAction N).invariants = ⊥ := by
  apply le_antisymm
  · intro v hv
    have hn := hv (spNegOne N)
    rw [standardSpAction_negOne] at hn
    change -v = v at hn
    have hz : v + v = 0 := (congrArg (fun w => w + v) hn.symm).trans (neg_add_cancel v)
    have hs : (2 : ℂ) • v = 0 := by simpa only [two_smul] using hz
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  · exact bot_le

theorem standardSp_character_eq_trace (N : ℕ) (g : Sp N) :
    (standardSpRepresentation N).character g = (spMatrix g).trace :=
  Matrix.trace_toLin'_eq (spMatrix g)

/-- An unconditional Haar-character vanishing result for the defining representation. -/
theorem integral_sp_trace (N : ℕ) :
    (∫ g : Sp N, (spMatrix g).trace ∂spHaar N) = 0 := by
  simp_rw [← standardSp_character_eq_trace]
  exact (standardSpRepresentation N).integral_character_eq_zero_of_invariants_eq_bot (spHaar N)
    (standardSp_invariants_eq_bot N)

/-- The actual one-dimensional trivial representation of `Sp(2N)`. -/
def trivialSpRepresentation (N : ℕ) : CompactRepresentation (Sp N) ℂ where
  toRepresentation := Representation.trivial ℂ (Sp N) ℂ
  continuous := by
    have he : (fun g : Sp N =>
        (Representation.trivial ℂ (Sp N) ℂ g).toContinuousLinearMap) =
        (fun _ : Sp N => ContinuousLinearMap.id ℂ ℂ) := by
      funext g
      apply ContinuousLinearMap.ext
      intro v
      exact Representation.trivial_apply ℂ g v
    rw [he]
    exact continuous_const

theorem integral_trivialSp_character (N : ℕ) :
    (∫ g : Sp N, (trivialSpRepresentation N).character g ∂spHaar N) = 1 := by
  letI : (trivialSpRepresentation N).toRepresentation.IsTrivial := ⟨by
    intro g
    apply LinearMap.ext
    intro v
    exact Representation.trivial_apply ℂ g v⟩
  simpa only [Module.finrank_self, Nat.cast_one] using
    (trivialSpRepresentation N).integral_trivial_character (spHaar N)

end BaileyKeating.Analytic
