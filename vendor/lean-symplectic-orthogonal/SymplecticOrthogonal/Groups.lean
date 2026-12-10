module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
The compact matrix group models and probability Haar measures in Section 1.2.
The models use `BaileyKeating.CompactSymplectic` and
`BaileyKeating.CompactSpecialOrthogonal`  with local import interfaces.

-/

@[expose] public section

noncomputable section

namespace SymplecticOrthogonal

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

abbrev SOIndex (N : ℕ) := Fin (2*N)
abbrev SOMatrix (N : ℕ) := Matrix (SOIndex N) (SOIndex N) ℝ

instance soMatrix_secondCountable (N : ℕ) : SecondCountableTopology (SOMatrix N) :=
  inferInstanceAs (SecondCountableTopology (SOIndex N → SOIndex N → ℝ))

instance realOrthogonal_secondCountable (N : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (SOIndex N) ℝ) :=
  Subtype.secondCountableTopology (Matrix.unitaryGroup (SOIndex N) ℝ : Set (SOMatrix N))

theorem card_soIndex (N : ℕ) : Fintype.card (SOIndex N)=2*N := Fintype.card_fin _

theorem isClosed_realOrthogonal (N : ℕ) :
    IsClosed (Matrix.unitaryGroup (SOIndex N) ℝ : Set (SOMatrix N)) := by
  change IsClosed {A : SOMatrix N | star A*A=1 ∧ A*star A=1}
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)

theorem isCompact_realOrthogonal (N : ℕ) :
    IsCompact (Matrix.unitaryGroup (SOIndex N) ℝ : Set (SOMatrix N)) := by
  have hc := isCompact_pi_infinite fun _i : SOIndex N =>
    isCompact_pi_infinite fun _j : SOIndex N => isCompact_closedBall (0 : ℝ) 1
  apply hc.of_isClosed_subset (isClosed_realOrthogonal N)
  intro A hA i j
  simpa only [Metric.mem_closedBall,dist_zero_right] using entry_norm_bound_of_unitary hA i j

instance realOrthogonal_compactSpace (N : ℕ) : CompactSpace (Matrix.unitaryGroup (SOIndex N) ℝ) :=
  isCompact_iff_compactSpace.mp (isCompact_realOrthogonal N)

def compactSOSubgroup (N : ℕ) : Subgroup (Matrix.unitaryGroup (SOIndex N) ℝ) where
  carrier := {g | g.val.det=1}
  one_mem' := Matrix.det_one
  mul_mem' := by
    intro A B hA hB
    change (A.val*B.val).det=1
    rw [Matrix.det_mul,hA,hB,one_mul]
  inv_mem' := by
    intro A hA
    change A.val.det = 1 at hA
    change (star A.val).det=1
    simpa only [Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,star_trivial] using hA

abbrev SO (N : ℕ) := compactSOSubgroup N

theorem isClosed_compactSOSubgroup (N : ℕ) :
    IsClosed (compactSOSubgroup N : Set (Matrix.unitaryGroup (SOIndex N) ℝ)) := by
  exact isClosed_eq continuous_subtype_val.matrix_det continuous_const

instance so_compactSpace (N : ℕ) : CompactSpace (SO N) :=
  isCompact_iff_compactSpace.mp (isClosed_compactSOSubgroup N).isCompact

instance so_secondCountable (N : ℕ) : SecondCountableTopology (SO N) :=
  Subtype.secondCountableTopology (compactSOSubgroup N : Set (Matrix.unitaryGroup (SOIndex N) ℝ))

instance so_measurableSpace (N : ℕ) : MeasurableSpace (SO N) := borel (SO N)
instance so_borelSpace (N : ℕ) : BorelSpace (SO N) := ⟨rfl⟩

def soMatrix {N : ℕ} (g : SO N) : SOMatrix N := g.val.val

theorem soMatrix_orthogonal {N : ℕ} (g : SO N) :
    (soMatrix g).transpose*soMatrix g=1 ∧ soMatrix g*(soMatrix g).transpose=1 := g.val.property

@[simp] theorem soMatrix_det {N : ℕ} (g : SO N) : (soMatrix g).det=1 := g.property

theorem soMatrix_mem_specialOrthogonal {N : ℕ} (g : SO N) :
    soMatrix g ∈ Matrix.specialOrthogonalGroup (SOIndex N) ℝ := ⟨g.val.property,g.property⟩

def soSpecialOrthogonalEquiv (N : ℕ) : SO N ≃* Matrix.specialOrthogonalGroup (SOIndex N) ℝ where
  toFun g := ⟨g.val.val,g.val.property,g.property⟩
  invFun g := ⟨⟨g.val,g.property.1⟩,g.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[fun_prop] theorem continuous_soMatrix (N : ℕ) : Continuous (soMatrix : SO N → SOMatrix N) :=
  continuous_subtype_val.comp continuous_subtype_val

def soComplexMatrix {N : ℕ} (g : SO N) : Matrix (SOIndex N) (SOIndex N) ℂ :=
  (soMatrix g).map (algebraMap ℝ ℂ)

@[simp] theorem soComplexMatrix_apply {N : ℕ} (g : SO N) (i j : SOIndex N) :
    soComplexMatrix g i j=(soMatrix g i j : ℂ) := rfl

@[fun_prop] theorem continuous_soComplexMatrix (N : ℕ) :
    Continuous (soComplexMatrix : SO N → Matrix (SOIndex N) (SOIndex N) ℂ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact Complex.continuous_ofReal.comp
    ((continuous_apply j).comp ((continuous_apply i).comp (continuous_soMatrix N)))

def soHaar (N : ℕ) : Measure (SO N) := Measure.haarMeasure ⊤

instance soHaar_isProbability (N : ℕ) : IsProbabilityMeasure (soHaar N) := by
  constructor
  have h := Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (SO N)))
  simpa only [soHaar, PositiveCompacts.coe_top] using h

instance soHaar_isHaar (N : ℕ) : Measure.IsHaarMeasure (soHaar N) :=
  inferInstanceAs (Measure.IsHaarMeasure (Measure.haarMeasure (⊤ : PositiveCompacts (SO N))))

theorem soHaar_unique {N : ℕ} (μ : Measure (SO N)) [IsProbabilityMeasure μ]
    [Measure.IsHaarMeasure μ] : μ=soHaar N :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (soHaar N)

end SymplecticOrthogonal
