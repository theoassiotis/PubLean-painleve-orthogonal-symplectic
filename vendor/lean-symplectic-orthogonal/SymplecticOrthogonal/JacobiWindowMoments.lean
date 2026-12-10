module

public import SymplecticOrthogonal.JacobiFactorialLimit
public import SymplecticOrthogonal.OrderedPointCounts

/-! Disjoint-window factorial moments of the scaled Jacobi and Bessel configurations. -/

open Filter MeasureTheory Set InverseWishart
open scoped Topology Classical

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The finite set of all labelled slots, grouped by their assigned window. -/
def windowSlots {m : ℕ} (k : Fin m → ℕ) :
    Fin (∑ i, k i) ≃ (Σ i, Fin (k i)) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp)).symm

/-- An ordered block of (k_i) labels is assigned to the window (s_i). -/
def windowFactorialTest {m : ℕ} (s : Fin m → Set ℝ) (k : Fin m → ℕ) :
    (Fin (∑ i, k i) → Positive) → ℝ :=
  fun x => if ∀ j, (x j).val ∈ s (windowSlots k j).1 then 1 else 0

theorem measurable_windowFactorialTest {m : ℕ} {s : Fin m → Set ℝ}
    (hs : ∀ i, MeasurableSet (s i)) (k : Fin m → ℕ) :
    Measurable (windowFactorialTest s k) := by
  classical
  apply Measurable.ite _ measurable_const measurable_const
  simp_rw [show {x : Fin (∑ i, k i) → Positive | ∀ j,
      (x j).val ∈ s (windowSlots k j).1} = ⋂ j,
        (fun x : Fin (∑ i, k i) → Positive => (x j).val) ⁻¹' s (windowSlots k j).1 by
      ext x
      simp]
  exact MeasurableSet.iInter fun j =>
    (hs _).preimage (measurable_subtype_coe.comp (measurable_pi_apply j))

theorem norm_windowFactorialTest_le_one {m : ℕ} (s : Fin m → Set ℝ) (k : Fin m → ℕ)
    (x : Fin (∑ i, k i) → Positive) : ‖windowFactorialTest s k x‖ ≤ 1 := by
  simp only [windowFactorialTest]
  split <;> simp

theorem windowFactorialTest_support {m : ℕ} (s : Fin m → Set ℝ) (k : Fin m → ℕ)
    {W : Set Positive} (hs : ∀ i, Subtype.val ⁻¹' s i ⊆ W) :
    Function.support (windowFactorialTest s k) ⊆ univ.pi (fun _ => W) := by
  intro x hx
  change (if ∀ j, (x j).val ∈ s (windowSlots k j).1 then (1 : ℝ) else 0) ≠ 0 at hx
  have h : ∀ j, (x j).val ∈ s (windowSlots k j).1 := by
    by_contra hn
    simp [hn] at hx
  exact mem_univ_pi.mpr fun j => hs _ (h j)

private theorem card_windowLabels {β : Type*} {m : ℕ}
    (s : Fin m → Set ℝ) (k : Fin m → ℕ) (x : β → ℝ)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (hf : ∀ i, {j | x j ∈ s i}.Finite) :
    (∑' e : Fin (∑ i, k i) ↪ β,
      if ∀ j, x (e j) ∈ s (windowSlots k j).1 then (1 : ℝ) else 0) =
      ∏ i, ((({j | x j ∈ s i} : Set β).ncard).descFactorial (k i) : ℝ) := by
  classical
  let Q (i : Fin m) := {j : β // x j ∈ s i}
  let P := {e : Fin (∑ i, k i) ↪ β // ∀ j, x (e j) ∈ s (windowSlots k j).1}
  let E := windowSlots k
  let e : P ≃ (∀ i, Fin (k i) ↪ Q i) :=
    { toFun := fun l i =>
        ⟨fun j => ⟨l.1 (E.symm ⟨i, j⟩), by simpa [E] using l.2 (E.symm ⟨i, j⟩)⟩,
          fun _ _ h => by
            have h' := E.symm.injective (l.1.injective (congrArg Subtype.val h))
            cases h'
            rfl⟩
      invFun := fun g =>
        ⟨⟨fun j => (g (E j).1 (E j).2).1, fun j j' h => by
            apply E.injective
            change (g (E j).1 (E j).2).1 = (g (E j').1 (E j').2).1 at h
            rcases hj : E j with ⟨i, p⟩
            rcases hj' : E j' with ⟨i', p'⟩
            try rw [hj] at h
            try rw [hj'] at h
            change (g i p).1 = (g i' p').1 at h
            have hi : i = i' := by
              by_contra hne
              exact Set.disjoint_left.mp (hd hne) (g i p).2
                (h.symm ▸ (g i' p').2)
            subst i'
            have hp : p = p' := (g i).injective (Subtype.ext h)
            cases hp
            rfl⟩, fun j => (g (E j).1 (E j).2).2⟩
      left_inv := fun l => by
        apply Subtype.ext
        ext j
        change l.1 (E.symm (E j)) = l.1 j
        rw [Equiv.symm_apply_apply]
      right_inv := fun g => by
        funext i
        ext j
        change (g (E (E.symm ⟨i, j⟩)).1 (E (E.symm ⟨i, j⟩)).2).1 = (g i j).1
        rw [Equiv.apply_symm_apply] }
  let (i : Fin m) : Fintype (Q i) := (hf i).fintype
  let : Fintype P := Fintype.ofEquiv _ e.symm
  rw [← show (∑' p : P, (1 : ℝ)) =
      ∑' l : Fin (∑ i, k i) ↪ β,
        if ∀ j, x (l j) ∈ s (windowSlots k j).1 then (1 : ℝ) else 0 by
        exact (tsum_subtype _ (fun _ => (1 : ℝ))).trans
          (tsum_congr fun l => by
            unfold Set.indicator
            change (if _ then (1 : ℝ) else 0) = _
            split
            · rename_i h
              change ∀ j, x (l j) ∈ s (windowSlots k j).1 at h
              simp [h]
            · rename_i h
              change ¬ ∀ j, x (l j) ∈ s (windowSlots k j).1 at h
              simp [h]), tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_congr e, Fintype.card_pi, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  congr 2
  rw [← Nat.card_eq_fintype_card]
  rfl

theorem finiteFactorialTest_windowFactorialTest {m N : ℕ}
    {s : Fin m → Set ℝ} (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (k : Fin m → ℕ) (x : Fin N → ℝ) (hx : ∀ j, 0 < x j) :
    Draft.finiteFactorialTest (windowFactorialTest s k) x =
      ∏ i, ((jacobiWindowCount (s i) x).descFactorial (k i) : ℝ) := by
  classical
  unfold Draft.finiteFactorialTest
  trans ∑ e : Fin (∑ i, k i) ↪ Fin N,
    if ∀ j, x (e j) ∈ s (windowSlots k j).1 then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [dite_eq_left (fun j => hx (e j))]
    rfl
  · refine (tsum_fintype (L := .unconditional _) (f := fun e : Fin (∑ i, k i) ↪ Fin N =>
      if ∀ j, x (e j) ∈ s (windowSlots k j).1 then (1 : ℝ) else 0)).symm.trans ?_
    simp_rw [jacobiWindowCount_eq_ncard]
    exact card_windowLabels s k x hd (fun _ => Set.toFinite _)

theorem quarterBesselFactorialTest_windowFactorialTest {m : ℕ}
    {s : Fin m → Set ℝ} (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (k : Fin m → ℕ) (ω : Omega) (hω : ∀ j, 0 < alphaPlus ω j)
    (hf : ∀ i, {j : ℕ | besselPoint ω j ∈ s i}.Finite) :
    quarterBesselFactorialTest (windowFactorialTest s k) ω =
      ∏ i, ((({j : ℕ | besselPoint ω j ∈ s i} : Set ℕ).ncard).descFactorial (k i) : ℝ) := by
  rw [quarterBesselFactorialTest_eq_tsum_of_positive _ _ hω]
  simp only [windowFactorialTest]
  exact card_windowLabels s k (besselPoint ω) hd hf

end SymplecticOrthogonal
