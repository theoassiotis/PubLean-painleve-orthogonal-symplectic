module

public import SineBetaBKT.SelbergContourKernel
public import SineBetaBKT.SelbergContourBoundsCells

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Contour

/-- A permutation acts on an unoriented pair by sorting its new labels. -/
def permuteOrderedPair {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Fin n × Fin n :=
  (min (σ p.1) (σ p.2), max (σ p.1) (σ p.2))

lemma permuteOrderedPair_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : Fin n × Fin n}
    (hp : p ∈ orderedPairs n) : permuteOrderedPair σ p ∈ orderedPairs n := by
  rw [mem_orderedPairs] at hp ⊢
  exact min_lt_max.mpr (fun h => hp.ne (σ.injective h))

lemma permuteOrderedPair_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : Fin n × Fin n}
    (hp : p ∈ orderedPairs n) : permuteOrderedPair σ.symm (permuteOrderedPair σ p) = p := by
  have hp' := (mem_orderedPairs.mp hp).le
  rcases le_total (σ p.1) (σ p.2) with h | h
  · simp [permuteOrderedPair, min_eq_left h, max_eq_right h,
      min_eq_left hp', max_eq_right hp']
  · simp [permuteOrderedPair, min_eq_right h, max_eq_left h,
      min_eq_right hp', max_eq_left hp']

/-- Products over unordered pairs are invariant under every permutation.
This argument permits zero factors. -/
lemma prod_orderedPairs_perm {n : ℕ} {M : Type*} [CommMonoid M]
    (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n → M) (hf : ∀ i j, f i j = f j i) :
    (∏ p ∈ orderedPairs n, f (σ p.1) (σ p.2)) = ∏ p ∈ orderedPairs n, f p.1 p.2 := by
  refine Finset.prod_bij' (fun p _ => permuteOrderedPair σ p)
    (fun p _ => permuteOrderedPair σ.symm p)
    (fun p hp => permuteOrderedPair_mem σ hp)
    (fun p hp => permuteOrderedPair_mem σ.symm hp)
    (fun p hp => permuteOrderedPair_symm_apply σ hp) ?_ ?_
  · intro p hp
    simpa using permuteOrderedPair_symm_apply σ.symm hp
  · intro p _
    rcases le_total (σ p.1) (σ p.2) with h | h
    · simp [permuteOrderedPair, min_eq_left h, max_eq_right h]
    · simpa [permuteOrderedPair, min_eq_right h, max_eq_left h] using hf (σ p.1) (σ p.2)

lemma gap_comm (s t u : ℝ) : gap s t u = gap s u t := by
  unfold gap
  rw [max_comm t u, min_comm t u]

lemma contourGapFactor_comm (m : ℕ) (s t u : ℝ) :
    contourGapFactor m s t u = contourGapFactor m s u t := by
  unfold contourGapFactor
  rw [gap_comm]

lemma contourGapProduct_perm (m : ℕ) (s : ℝ) (t : EvenCoordinates m)
    (σ : Equiv.Perm (Fin (2*m))) :
    (∏ p ∈ orderedPairs (2*m), contourGapFactor m s (t (σ p.1)) (t (σ p.2))) =
      ∏ p ∈ orderedPairs (2*m), contourGapFactor m s (t p.1) (t p.2) := by
  exact prod_orderedPairs_perm σ (fun i j => contourGapFactor m s (t i) (t j))
    (fun i j => contourGapFactor_comm m s (t i) (t j))

/-- The actual contour weight is symmetric in all real coordinate parameters,
including at collisions and on the terminal contour. -/
theorem contourWeight_perm (m : ℕ) (s x : ℝ) (t : EvenCoordinates m)
    (σ : Equiv.Perm (Fin (2*m))) :
    contourWeight m s x (fun i => t (σ i)) = contourWeight m s x t := by
  unfold contourWeight
  rw [Equiv.sum_comp σ (fun i => contourPoint s (t i)),
    Equiv.prod_comp σ (fun i => contourEndpointFactor m s (t i)), contourGapProduct_perm]

/-- The full contour integrand, including its tangent factors, is symmetric. -/
theorem contourIntegrand_perm (m : ℕ) (s x : ℝ) (t : EvenCoordinates m)
    (σ : Equiv.Perm (Fin (2*m))) :
    contourIntegrand m s x (fun i => t (σ i)) = contourIntegrand m s x t := by
  unfold contourIntegrand
  rw [contourWeight_perm, Equiv.prod_comp σ (fun i => contourTangent s (t i))]

/-- Relabeling the sides of any measurable coordinate box preserves its
integral of the symmetric contour integrand. -/
lemma integral_contourIntegrand_box_perm (m : ℕ) (s x : ℝ)
    (A : Fin (2*m) → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (σ : Equiv.Perm (Fin (2*m))) :
    (∫ t in Set.univ.pi (fun i => A (σ i)), contourIntegrand m s x t ∂productVolume m) =
      ∫ t in Set.univ.pi A, contourIntegrand m s x t ∂productVolume m := by
  classical
  let e : EvenCoordinates m ≃ᵐ EvenCoordinates m :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (2*m) => ℝ) σ
  have heq (t : EvenCoordinates m) : e t = fun i => t (σ.symm i) := by
    funext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hpre : e ⁻¹' Set.univ.pi A = Set.univ.pi (fun i => A (σ i)) :=
    Equiv.piCongrLeft_preimage_univ_pi σ A
  have hcomp : (fun t => (Set.univ.pi A).indicator (contourIntegrand m s x) (e t)) =
      (Set.univ.pi (fun i => A (σ i))).indicator (contourIntegrand m s x) := by
    funext t
    have hmem : e t ∈ Set.univ.pi A ↔ t ∈ Set.univ.pi (fun i => A (σ i)) :=
      Set.ext_iff.mp hpre t
    rw [Set.indicator_apply, Set.indicator_apply, hmem]
    congr 1
    rw [heq, contourIntegrand_perm]
  have hint := (measurePreserving_piCongrLeft
    (fun _ : Fin (2*m) => (volume : Measure ℝ)) σ).integral_comp'
      ((Set.univ.pi A).indicator (contourIntegrand m s x))
  change (∫ t, (Set.univ.pi A).indicator (contourIntegrand m s x) (e t) ∂productVolume m) =
    ∫ t, (Set.univ.pi A).indicator (contourIntegrand m s x) t ∂productVolume m at hint
  rw [hcomp, integral_indicator (MeasurableSet.univ_pi (fun i => hA (σ i))),
    integral_indicator (MeasurableSet.univ_pi hA)] at hint
  exact hint

lemma integral_rectangleCellBox_perm (m : ℕ) (s x : ℝ)
    (c : Fin (2*m) → Fin 3) (σ : Equiv.Perm (Fin (2*m))) :
    (∫ t in rectangleCellBox m (fun i => c (σ i)), contourIntegrand m s x t ∂productVolume m) =
      ∫ t in rectangleCellBox m c, contourIntegrand m s x t ∂productVolume m := by
  exact integral_contourIntegrand_box_perm m s x
    (fun i => Ioo (((c i : ℕ) : ℝ)/3) ((((c i : ℕ) : ℝ)+1)/3))
    (fun _ => measurableSet_Ioo) σ

lemma rectangleCellParameter_perm (m : ℕ) (c : Fin (2*m) → Fin 3)
    (v : EvenCoordinates m) (σ : Equiv.Perm (Fin (2*m))) :
    rectangleCellParameter m (fun i => c (σ i)) (fun i => v (σ i)) =
      fun i => rectangleCellParameter m c v (σ i) := rfl

/-- Equal color multiplicities give a coordinate permutation carrying one
finite assignment to the other. -/
lemma exists_perm_of_card_fibers_eq {n k : ℕ} (c d : Fin n → Fin k)
    (hc : ∀ b, Fintype.card {i // c i=b} = Fintype.card {i // d i=b}) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, d (σ i)=c i := by
  let ef (b : Fin k) : {i // c i=b} ≃ {i // d i=b} := Fintype.equivOfCardEq (hc b)
  let σ : Equiv.Perm (Fin n) := (Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight ef).trans (Equiv.sigmaFiberEquiv d))
  refine ⟨σ, ?_⟩
  intro i
  exact (ef (c i) ⟨i, rfl⟩).property

/-- A rectangle-cell integral depends only on the numbers of coordinates
assigned to its three contour segments. -/
lemma integral_rectangleCellBox_eq_of_counts (m : ℕ) (s x : ℝ)
    (c d : Fin (2*m) → Fin 3)
    (hc : ∀ b, (Finset.univ.filter (fun i => c i=b)).card =
      (Finset.univ.filter (fun i => d i=b)).card) :
    (∫ t in rectangleCellBox m c, contourIntegrand m s x t ∂productVolume m) =
      ∫ t in rectangleCellBox m d, contourIntegrand m s x t ∂productVolume m := by
  have hc' : ∀ b, Fintype.card {i // c i=b} = Fintype.card {i // d i=b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hc b
  obtain ⟨σ, hσ⟩ := exists_perm_of_card_fibers_eq c d hc'
  simpa only [show (fun i => d (σ i))=c from funext hσ] using
    integral_rectangleCellBox_perm m s x d σ

end SineBetaBKT.Selberg.Contour
