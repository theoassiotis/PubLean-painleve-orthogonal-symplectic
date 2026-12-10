module
public import SineBetaBKT.FangSelbergTrace
public import Mathlib.MeasureTheory.Integral.Prod

/-! Coordinate-Fubini adapters for the actual finite-dimensional product
volume, with a reusable integrable beta-product majorant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Fang
open Selberg

/-- The open cube at an arbitrary rank, used after removing one coordinate. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Ioo (0 : ℝ) 1)

lemma mem_unitCube {n : ℕ} (v : Fin n → ℝ) : v ∈ unitCube n ↔ ∀ j, v j ∈ Ioo (0 : ℝ) 1 := by
  simp [unitCube]

lemma measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) :=
  (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet

lemma integrableOn_betaProduct_rank {m : ℕ} (hm : 0 < m) (n : ℕ) :
    IntegrableOn (fun v : Fin n → ℝ => ∏ j, betaFactor m (v j)) (unitCube n) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  change Integrable (fun v : Fin n → ℝ => ∏ j, betaFactor m (v j))
    ((volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi (fun _ => Ioo (0 : ℝ) 1)))
  rw [volume_pi,Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (fun _ => integrableOn_betaFactor hm)

/-- Inserting one real coordinate is exactly the standard measure-preserving
finite-product equivalence. -/
lemma measurePreserving_insertNth {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (fun p : ℝ × (Fin n → ℝ) => (Fin.insertNth i p.1 p.2 : Fin (n+1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) volume := by
  have hh := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => (volume : Measure ℝ)) i).symm
  have he : (fun p : ℝ × (Fin n → ℝ) => (Fin.insertNth i p.1 p.2 : Fin (n+1) → ℝ)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm := by
    funext p
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  rw [he]
  simpa only [← volume_pi] using hh

/-- A precise integrability criterion for finite-coordinate sections. -/
theorem integrable_of_insertNth_sections {n : ℕ} (i : Fin (n+1))
    (F : (Fin (n+1) → ℝ) → ℂ) (hF : Measurable F)
    (hsec : ∀ v : Fin n → ℝ, Integrable (fun t : ℝ => F (Fin.insertNth i t v)))
    (hmajor : Integrable (fun v : Fin n → ℝ => ∫ t : ℝ, ‖F (Fin.insertNth i t v)‖)) :
    Integrable F := by
  have hm := measurePreserving_insertNth i
  have hpair : Integrable (fun p : ℝ × (Fin n → ℝ) => F ((Fin.insertNth i p.1 p.2 : Fin (n+1) → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    (integrable_prod_iff' (hF.comp hm.measurable).aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hsec,hmajor⟩
  have he := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm.measurableEmbedding
  have hEq : (fun p : ℝ × (Fin n → ℝ) => (Fin.insertNth i p.1 p.2 : Fin (n+1) → ℝ)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm := by
    funext p
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  have hme : MeasurableEmbedding (fun p : ℝ × (Fin n → ℝ) =>
      (Fin.insertNth i p.1 p.2 : Fin (n+1) → ℝ)) := by rw [hEq]; exact he
  exact (hm.integrable_comp_emb hme).mp hpair

/-- Fubini transfers zero coordinate-section integrals to the full finite
product integral, once the actual global integrability is established. -/
theorem integral_eq_zero_of_insertNth_sections {n : ℕ} (i : Fin (n+1))
    (F : (Fin (n+1) → ℝ) → ℂ) (hF : Integrable F)
    (hzero : ∀ v : Fin n → ℝ, (∫ t : ℝ, F (Fin.insertNth i t v))=0) :
    (∫ u, F u)=0 := by
  have hm := measurePreserving_insertNth i
  have hme : MeasurableEmbedding (fun p : ℝ × (Fin n → ℝ) =>
      (Fin.insertNth i p.1 p.2 : Fin (n+1) → ℝ)) := by
    have he : (fun p : ℝ × (Fin n → ℝ) => (Fin.insertNth i p.1 p.2 : Fin (n+1) → ℝ)) =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm := by
      funext p
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
      rfl
    rw [he]
    exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm.measurableEmbedding
  have hpair : Integrable (fun p : ℝ × (Fin n → ℝ) => F ((Fin.insertNth i p.1 p.2 : Fin (n+1) → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    (hm.integrable_comp_emb hme).mpr hF
  have hmap := hm.integral_comp hme F
  rw [← hmap,integral_prod_symm _ hpair]
  simp only [hzero,integral_zero]

end SineBetaBKT.Fang
