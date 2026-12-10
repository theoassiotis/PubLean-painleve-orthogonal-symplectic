import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The compact unitary symplectic group and its normalized Haar measure

This is the group `Sp(2N)` in arXiv:1910.12576v2, not the noncompact
symplectic group over `ℂ`. Coordinates use `Fin N ⊕ Fin N`.
Mathlib's canonical skew form is the negative of the convention in Bump–Gamburd;
preserving either form is the same equation.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix MeasureTheory TopologicalSpace

abbrev SpIndex (N : ℕ) := Fin N ⊕ Fin N
abbrev SpMatrix (N : ℕ) := Matrix (SpIndex N) (SpIndex N) ℂ

theorem card_spIndex (N : ℕ) : Fintype.card (SpIndex N) = 2 * N := by
  simp only [SpIndex, Fintype.card_sum, Fintype.card_fin, two_mul]

instance (N : ℕ) : FirstCountableTopology (SpMatrix N) :=
  inferInstanceAs (FirstCountableTopology (SpIndex N → SpIndex N → ℂ))

instance (N : ℕ) : SecondCountableTopology (SpMatrix N) :=
  inferInstanceAs (SecondCountableTopology (SpIndex N → SpIndex N → ℂ))

instance (N : ℕ) : FirstCountableTopology (Matrix.unitaryGroup (SpIndex N) ℂ) :=
  Subtype.firstCountableTopology (Matrix.unitaryGroup (SpIndex N) ℂ : Set (SpMatrix N))

instance (N : ℕ) : SecondCountableTopology (Matrix.unitaryGroup (SpIndex N) ℂ) :=
  Subtype.secondCountableTopology (Matrix.unitaryGroup (SpIndex N) ℂ : Set (SpMatrix N))

theorem isClosed_unitary (N : ℕ) :
    IsClosed (Matrix.unitaryGroup (SpIndex N) ℂ : Set (SpMatrix N)) := by
  change IsClosed {A : SpMatrix N | star A * A = 1 ∧ A * star A = 1}
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)

theorem isCompact_unitary (N : ℕ) :
    IsCompact (Matrix.unitaryGroup (SpIndex N) ℂ : Set (SpMatrix N)) := by
  have hc := isCompact_pi_infinite fun _i : SpIndex N =>
    isCompact_pi_infinite fun _j : SpIndex N => isCompact_closedBall (0 : ℂ) 1
  apply hc.of_isClosed_subset (isClosed_unitary N)
  intro A hA i j
  simpa only [Metric.mem_closedBall, dist_zero_right] using entry_norm_bound_of_unitary hA i j

instance (N : ℕ) : CompactSpace (Matrix.unitaryGroup (SpIndex N) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitary N)

/-- The symplectic subgroup of the compact unitary group. -/
def compactSpSubgroup (N : ℕ) : Subgroup (Matrix.unitaryGroup (SpIndex N) ℂ) where
  carrier := {u | u.val ∈ Matrix.symplecticGroup (Fin N) ℂ}
  one_mem' := (Matrix.symplecticGroup (Fin N) ℂ).one_mem
  mul_mem' hA hB := (Matrix.symplecticGroup (Fin N) ℂ).mul_mem hA hB
  inv_mem' := by
    intro A hA
    let S : Matrix.symplecticGroup (Fin N) ℂ := ⟨A.val, hA⟩
    have he : (S⁻¹).val = star A.val := by
      rw [SymplecticGroup.coe_inv', Matrix.inv_eq_left_inv A.property.1]
    change star A.val ∈ Matrix.symplecticGroup (Fin N) ℂ
    rw [← he]
    exact (S⁻¹).property

abbrev Sp (N : ℕ) := compactSpSubgroup N

instance (N : ℕ) : FirstCountableTopology (Sp N) :=
  Subtype.firstCountableTopology (compactSpSubgroup N : Set (Matrix.unitaryGroup (SpIndex N) ℂ))

instance (N : ℕ) : SecondCountableTopology (Sp N) :=
  Subtype.secondCountableTopology (compactSpSubgroup N : Set (Matrix.unitaryGroup (SpIndex N) ℂ))

theorem isClosed_compactSpSubgroup (N : ℕ) :
    IsClosed (compactSpSubgroup N : Set (Matrix.unitaryGroup (SpIndex N) ℂ)) := by
  change IsClosed {A : Matrix.unitaryGroup (SpIndex N) ℂ |
    A.val * Matrix.J (Fin N) ℂ * A.val.transpose = Matrix.J (Fin N) ℂ}
  exact isClosed_eq (by fun_prop) continuous_const

instance (N : ℕ) : CompactSpace (Sp N) :=
  isCompact_iff_compactSpace.mp (isClosed_compactSpSubgroup N).isCompact

instance (N : ℕ) : MeasurableSpace (Sp N) := borel (Sp N)
instance (N : ℕ) : BorelSpace (Sp N) := ⟨rfl⟩

/-- Underlying `2N × 2N` complex matrix. -/
def spMatrix {N : ℕ} (g : Sp N) : SpMatrix N := g.val.val

theorem spMatrix_unitary {N : ℕ} (g : Sp N) :
    spMatrix g ∈ Matrix.unitaryGroup (SpIndex N) ℂ := g.val.property

theorem spMatrix_symplectic {N : ℕ} (g : Sp N) :
    spMatrix g * Matrix.J (Fin N) ℂ * (spMatrix g).transpose = Matrix.J (Fin N) ℂ :=
  g.property

theorem spMatrix_preserves_neg_form {N : ℕ} (g : Sp N) :
    spMatrix g * (-Matrix.J (Fin N) ℂ) * (spMatrix g).transpose = -Matrix.J (Fin N) ℂ := by
  rw [Matrix.mul_neg, Matrix.neg_mul, spMatrix_symplectic]

@[fun_prop] theorem continuous_spMatrix (N : ℕ) : Continuous (spMatrix : Sp N → SpMatrix N) :=
  continuous_subtype_val.comp continuous_subtype_val

/-- Haar measure normalized by assigning mass one to the compact whole group. -/
def spHaar (N : ℕ) : Measure (Sp N) := Measure.haarMeasure ⊤

instance (N : ℕ) : IsProbabilityMeasure (spHaar N) := by
  constructor
  have h := Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (Sp N)))
  simpa only [spHaar, PositiveCompacts.coe_top] using h

instance (N : ℕ) : Measure.IsHaarMeasure (spHaar N) :=
  inferInstanceAs (Measure.IsHaarMeasure (Measure.haarMeasure (⊤ : PositiveCompacts (Sp N))))

theorem spHaar_unique {N : ℕ} (μ : Measure (Sp N)) [IsProbabilityMeasure μ]
    [Measure.IsHaarMeasure μ] : μ = spHaar N :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (spHaar N)

end BaileyKeating.Analytic
