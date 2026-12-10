module

public import SineBetaBKT.SelbergContourBoundsSymmetry
public import Mathlib.Data.Nat.Choose.Sum

/-! Relabeling and counting the rectangle cells with no horizontal
coordinates. A cell with k right labels occurs (2m choose k) times. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators

namespace SineBetaBKT.Selberg.Contour

/-- The labels assigned to the right vertical side. -/
def rightLabels {n : ℕ} (c : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter (fun i => c i = 2)

/-- A choice of the vertical segment for each parameter. -/
def cellOfRight {n : ℕ} (A : Finset (Fin n)) : Fin n → Fin 3 :=
  fun i => if i ∈ A then 2 else 0

/-- A cell contains only the two vertical sides. -/
def IsCornerCell {n : ℕ} (c : Fin n → Fin 3) : Prop :=
  ∀ i, c i ≠ 1

instance {n : ℕ} : DecidablePred (@IsCornerCell n) :=
  fun c => inferInstanceAs (Decidable (∀ i, c i ≠ 1))

theorem cellOfRight_isCornerCell {n : ℕ} (A : Finset (Fin n)) : IsCornerCell (cellOfRight A) := by
  intro i
  by_cases h : i ∈ A <;> simp [cellOfRight,h]

theorem rightLabels_cellOfRight {n : ℕ} (A : Finset (Fin n)) :
    rightLabels (cellOfRight A) = A := by
  ext i
  by_cases h : i ∈ A <;> simp [rightLabels,cellOfRight,h]

theorem cellOfRight_rightLabels {n : ℕ} {c : Fin n → Fin 3} (hc : IsCornerCell c) :
    cellOfRight (rightLabels c) = c := by
  ext i
  have hne := hc i
  simp only [cellOfRight, rightLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  generalize c i = a at *
  fin_cases a <;> simp_all

private theorem exists_perm_membership {n : ℕ} {A B : Finset (Fin n)} (h : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, i ∈ A ↔ σ i ∈ B := by
  classical
  let e : {i // i ∈ A} ≃ {i // i ∈ B} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using h)
  let f : {i // i ∉ A} ≃ {i // i ∉ B} :=
    Fintype.equivOfCardEq (by
      let r (s : Finset (Fin n)) : {i // i ∉ s} ≃ (sᶜ : Finset (Fin n)) :=
        Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
      rw [Fintype.card_congr (r A), Fintype.card_congr (r B)]
      simp [h])
  refine ⟨(Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e f).trans
      (Equiv.sumCompl (· ∈ B))), ?_⟩
  intro i
  constructor
  · intro hi
    rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi]
    exact (e ⟨i,hi⟩).2
  · intro hσ
    by_contra hi
    rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi] at hσ
    exact (f ⟨i,hi⟩).2 hσ

theorem integral_rectangleCellBox_eq_of_rightLabels_card (m : ℕ) (s x : ℝ)
    {c d : Fin (2*m) → Fin 3} (hc : IsCornerCell c) (hd : IsCornerCell d)
    (h : (rightLabels c).card = (rightLabels d).card) :
    (∫ t in rectangleCellBox m c, contourIntegrand m s x t ∂productVolume m) =
      ∫ t in rectangleCellBox m d, contourIntegrand m s x t ∂productVolume m := by
  obtain ⟨σ,hσ⟩ := exists_perm_membership h
  have hcd : c = fun i => d (σ i) := by
    funext i
    calc
      c i = cellOfRight (rightLabels c) i := by rw [cellOfRight_rightLabels hc]
      _ = cellOfRight (rightLabels d) (σ i) := by simp only [cellOfRight, hσ i]
      _ = d (σ i) := by rw [cellOfRight_rightLabels hd]
  rw [hcd, integral_rectangleCellBox_perm]

theorem sum_cornerCells_eq_choose_sum {n : ℕ} (f : (Fin n → Fin 3) → ℂ) (F : ℕ → ℂ)
    (hf : ∀ c, IsCornerCell c → f c = F (rightLabels c).card) :
    (∑ c ∈ Finset.univ.filter IsCornerCell, f c) =
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℂ)*F k := by
  classical
  calc
    (∑ c ∈ Finset.univ.filter IsCornerCell, f c) =
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset, F A.card := by
      refine Finset.sum_bij (fun c _ => rightLabels c) (fun c _ => ?_)
        (fun c hc d hd he => ?_) (fun A _ => ?_) (fun c hc => ?_)
      · exact Finset.mem_powerset.mpr (Finset.subset_univ _)
      · rw [← cellOfRight_rightLabels ((Finset.mem_filter.mp hc).2),
          ← cellOfRight_rightLabels ((Finset.mem_filter.mp hd).2), he]
      · exact ⟨cellOfRight A, Finset.mem_filter.mpr ⟨Finset.mem_univ _,cellOfRight_isCornerCell A⟩,
          rightLabels_cellOfRight A⟩
      · exact hf c (Finset.mem_filter.mp hc).2
    _ = _ := by
      rw [Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]

end SineBetaBKT.Selberg.Contour
