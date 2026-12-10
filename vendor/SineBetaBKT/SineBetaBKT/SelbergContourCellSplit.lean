module

public import SineBetaBKT.SelbergContourCellCounting
public import SineBetaBKT.SelbergContourConnector

/-! All cells with a horizontal coordinate give precisely the connector
integral up to the null hyperplanes at the two bends. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators

namespace SineBetaBKT.Selberg.Contour

private theorem middle_iff_segment_eq_one {m : ℕ} {c : Fin (2*m) → Fin 3}
    {t : EvenCoordinates m} (ht : t ∈ rectangleCellBox m c) (i : Fin (2*m)) :
    t i ∈ Set.Ioo (1/3:ℝ) (2/3) ↔ c i = 1 := by
  have h := (mem_rectangleCellBox m c t).mp ht i
  generalize c i = j at *
  fin_cases j <;> norm_num at *
  · intro h'
    linarith
  · exact h
  · intro _
    exact h.1.le

private theorem iUnion_connectorCells_ae_eq (m : ℕ) :
    (⋃ c ∈ (Finset.univ : Finset (Fin (2*m) → Fin 3)).filter (fun c => ¬ IsCornerCell c),
        rectangleCellBox m c) =ᵐ[productVolume m] rectangleConnector m := by
  classical
  filter_upwards [iUnion_rectangleCellBox_ae_eq_cube m] with t ht
  have ht' := iff_of_eq ht
  apply propext
  constructor
  · intro ht
    rcases Set.mem_iUnion.mp ht with ⟨c,hc⟩
    rcases Set.mem_iUnion.mp hc with ⟨hcm,hct⟩
    have hnot : ¬ IsCornerCell c := (Finset.mem_filter.mp hcm).2
    unfold IsCornerCell at hnot
    push Not at hnot
    obtain ⟨j,hj⟩ := hnot
    exact ⟨rectangleCellBox_subset_cube m c hct, j, (middle_iff_segment_eq_one hct j).mpr hj⟩
  · rintro ⟨hCube,j,hj⟩
    obtain ⟨c,hcell⟩ := Set.mem_iUnion.mp (ht'.mpr hCube)
    have hc1 := (middle_iff_segment_eq_one hcell j).mp hj
    exact Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h j hc1⟩,hcell⟩⟩

theorem connectorIntegral_eq_sum_cells {m : ℕ} (hm : 0 < m) (x : ℝ) :
    connectorIntegral m x =
      ∑ c ∈ (Finset.univ : Finset (Fin (2*m) → Fin 3)).filter (fun c => ¬ IsCornerCell c),
        ∫ t in rectangleCellBox m c, contourIntegrand m 1 x t ∂productVolume m := by
  rw [connectorIntegral, ← setIntegral_congr_set (iUnion_connectorCells_ae_eq m)]
  refine integral_biUnion_finset _ (fun c _ => measurableSet_rectangleCellBox m c)
    (fun _ _ _ _ h => pairwise_disjoint_rectangleCellBox m h) (fun c _ => ?_)
  exact (integrableOn_contourIntegrand hm (right_mem_Icc.mpr zero_le_one) x).mono_set
    (rectangleCellBox_subset_cube m c)

theorem contourIntegral_one_eq_connector_add_cornerCells {m : ℕ} (hm : 0 < m) (x : ℝ) :
    contourIntegral m 1 x = connectorIntegral m x +
      ∑ c ∈ (Finset.univ : Finset (Fin (2*m) → Fin 3)).filter IsCornerCell,
        ∫ t in rectangleCellBox m c, contourIntegrand m 1 x t ∂productVolume m := by
  rw [contourIntegral, integral_cube_eq_sum_rectangleCells m _
    (integrableOn_contourIntegrand hm (right_mem_Icc.mpr zero_le_one) x),
    connectorIntegral_eq_sum_cells hm, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ IsCornerCell _).symm

end SineBetaBKT.Selberg.Contour
