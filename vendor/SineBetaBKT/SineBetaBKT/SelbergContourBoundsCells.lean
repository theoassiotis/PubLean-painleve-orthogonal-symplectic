module

public import SineBetaBKT.SelbergContourKernel
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

/-! The exact finite decomposition of the terminal rectangle parameter cube.
Each coordinate is assigned to one of its three equal parameter intervals.
All cuts are null sets; each affine cell has Jacobian `3 ^ (-(2*m))`. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Contour

/-- An open parameter cell for a choice of the three rectangle segments. -/
def rectangleCellBox (m : ℕ) (c : Fin (2*m) → Fin 3) : Set (EvenCoordinates m) :=
  Set.univ.pi (fun j => Ioo (((c j : ℕ) : ℝ)/3) ((((c j : ℕ) : ℝ)+1)/3))

/-- The orientation-preserving affine parametrization of a rectangle cell. -/
def rectangleCellParameter (m : ℕ) (c : Fin (2*m) → Fin 3)
    (v : EvenCoordinates m) : EvenCoordinates m :=
  fun j => (((c j : ℕ) : ℝ)+v j)/3

lemma mem_rectangleCellBox (m : ℕ) (c : Fin (2*m) → Fin 3) (u : EvenCoordinates m) :
    u ∈ rectangleCellBox m c ↔
      ∀ j, ((c j : ℕ) : ℝ)/3 < u j ∧ u j < (((c j : ℕ) : ℝ)+1)/3 := by
  simp [rectangleCellBox]

lemma measurableSet_rectangleCellBox (m : ℕ) (c : Fin (2*m) → Fin 3) :
    MeasurableSet (rectangleCellBox m c) :=
  (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet

@[fun_prop] lemma continuous_rectangleCellParameter (m : ℕ) (c : Fin (2*m) → Fin 3) :
    Continuous (rectangleCellParameter m c) := by
  unfold rectangleCellParameter
  fun_prop

lemma rectangleCellParameter_mem_iff (m : ℕ) (c : Fin (2*m) → Fin 3)
    (v : EvenCoordinates m) :
    rectangleCellParameter m c v ∈ rectangleCellBox m c ↔ v ∈ openUnitCube m := by
  rw [mem_rectangleCellBox, mem_openUnitCube]
  apply forall_congr'
  intro j
  dsimp only [rectangleCellParameter]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma rectangleCellBox_subset_cube (m : ℕ) (c : Fin (2*m) → Fin 3) :
    rectangleCellBox m c ⊆ openUnitCube m := by
  intro u hu
  apply mem_openUnitCube.mpr
  intro j
  have hj := (mem_rectangleCellBox m c u).mp hu j
  have hc0 : (0 : ℝ) ≤ (c j : ℕ) := Nat.cast_nonneg _
  have hc2 : ((c j : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast (show (c j : ℕ) ≤ 2 by omega)
  constructor <;> linarith

lemma pairwise_disjoint_rectangleCellBox (m : ℕ) :
    Pairwise (fun c d => Disjoint (rectangleCellBox m c) (rectangleCellBox m d)) := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  intro u huc hud
  have hi : ∃ j, c j ≠ d j := Function.ne_iff.mp hcd
  obtain ⟨j, hj⟩ := hi
  have hc := (mem_rectangleCellBox m c u).mp huc j
  have hd := (mem_rectangleCellBox m d u).mp hud j
  have hv : (c j : ℕ) ≠ (d j : ℕ) := Fin.val_ne_of_ne hj
  rcases lt_or_gt_of_ne hv with h | h
  · have h' : ((c j : ℕ) : ℝ)+1 ≤ ((d j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_one_le_iff.mpr h)
    linarith
  · have h' : ((d j : ℕ) : ℝ)+1 ≤ ((c j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_one_le_iff.mpr h)
    linarith

private lemma exists_rectangle_segment {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h1 : t ≠ 1/3) (h2 : t ≠ 2/3) :
    ∃ c : Fin 3, ((c : ℕ) : ℝ)/3 < t ∧ t < (((c : ℕ) : ℝ)+1)/3 := by
  by_cases hL : t < 1/3
  · exact ⟨0, by norm_num; exact ⟨ht.1,hL⟩⟩
  by_cases hR : t < 2/3
  · refine ⟨1, ?_⟩
    norm_num
    exact ⟨lt_of_le_of_ne (le_of_not_gt hL) h1.symm,hR⟩
  · refine ⟨2, ?_⟩
    norm_num
    exact ⟨lt_of_le_of_ne (le_of_not_gt hR) h2.symm,ht.2⟩

/-- The finite open cells cover the cube except for coordinate cut hyperplanes. -/
theorem iUnion_rectangleCellBox_ae_eq_cube (m : ℕ) :
    (⋃ c : Fin (2*m) → Fin 3, rectangleCellBox m c) =ᵐ[productVolume m] openUnitCube m := by
  classical
  have hcuts : ∀ᵐ u ∂productVolume m, ∀ j, u j ≠ 1/3 ∧ u j ≠ 2/3 := by
    rw [ae_all_iff]
    intro j
    exact (Measure.ae_eval_ne (fun _ : Fin (2*m) => (volume : Measure ℝ)) j (1/3)).and
      (Measure.ae_eval_ne (fun _ : Fin (2*m) => (volume : Measure ℝ)) j (2/3))
  filter_upwards [hcuts] with u hu
  apply propext
  constructor
  · intro h
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp h
    exact rectangleCellBox_subset_cube m c hc
  · intro h
    have hex : ∀ j, ∃ c : Fin 3,
        ((c : ℕ) : ℝ)/3 < u j ∧ u j < (((c : ℕ) : ℝ)+1)/3 :=
      fun j => exists_rectangle_segment (mem_openUnitCube.mp h j) (hu j).1 (hu j).2
    choose c hc using hex
    exact Set.mem_iUnion.mpr ⟨c, (mem_rectangleCellBox m c u).mpr hc⟩

/-- Exact splitting over the `3^(2*m)` segment assignments. -/
theorem integral_cube_eq_sum_rectangleCells (m : ℕ) (f : EvenCoordinates m → ℂ)
    (hf : IntegrableOn f (openUnitCube m) (productVolume m)) :
    (∫ u in openUnitCube m, f u ∂productVolume m) =
      ∑ c : Fin (2*m) → Fin 3, ∫ u in rectangleCellBox m c, f u ∂productVolume m := by
  rw [← setIntegral_congr_set (iUnion_rectangleCellBox_ae_eq_cube m)]
  exact integral_iUnion_fintype (measurableSet_rectangleCellBox m)
    (pairwise_disjoint_rectangleCellBox m)
    (fun c => hf.mono_set (rectangleCellBox_subset_cube m c))

/-- The affine map pushes Lebesgue volume forward by its inverse Jacobian. -/
theorem map_rectangleCellParameter (m : ℕ) (c : Fin (2*m) → Fin 3) :
    Measure.map (rectangleCellParameter m c) (productVolume m) =
      ENNReal.ofReal ((3 : ℝ)^(2*m)) • productVolume m := by
  simp only [productVolume, ← volume_pi]
  let b : EvenCoordinates m := fun j => ((c j : ℕ) : ℝ)/3
  have he : rectangleCellParameter m c =
      (fun w : EvenCoordinates m => b+w) ∘ (fun v => (3 : ℝ)⁻¹ • v) := by
    funext v j
    simp only [rectangleCellParameter, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, b]
    ring
  have hs : Measure.map (fun v : EvenCoordinates m => (3 : ℝ)⁻¹ • v) volume =
      ENNReal.ofReal ((3 : ℝ)^(2*m)) • volume := by
    have h := Measure.map_addHaar_smul (volume : Measure (EvenCoordinates m))
      (r := (3 : ℝ)⁻¹) (by norm_num)
    simpa only [inv_pow, inv_inv, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _),
      EvenCoordinates, Module.finrank_pi, Fintype.card_fin] using h
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), hs,
    Measure.map_smul _ (by fun_prop), (measurePreserving_add_left volume b).map_eq]

/-- Restricted volume has exactly the same affine scaling on each cell. -/
theorem map_cube_rectangleCellParameter (m : ℕ) (c : Fin (2*m) → Fin 3) :
    Measure.map (rectangleCellParameter m c) ((productVolume m).restrict (openUnitCube m)) =
      ENNReal.ofReal ((3 : ℝ)^(2*m)) • (productVolume m).restrict (rectangleCellBox m c) := by
  have hp : (rectangleCellParameter m c) ⁻¹' rectangleCellBox m c = openUnitCube m :=
    Set.ext (rectangleCellParameter_mem_iff m c)
  have h := Measure.restrict_map (μ := productVolume m)
    (continuous_rectangleCellParameter m c).measurable (measurableSet_rectangleCellBox m c)
  rw [hp, map_rectangleCellParameter, Measure.restrict_smul] at h
  exact h.symm

/-- Every open cell has the exact Jacobian volume `3^(-2*m)`. -/
theorem volume_rectangleCellBox (m : ℕ) (c : Fin (2*m) → Fin 3) :
    productVolume m (rectangleCellBox m c) = ENNReal.ofReal (((3 : ℝ)^(2*m))⁻¹) := by
  rw [rectangleCellBox, productVolume, Measure.pi_pi]
  simp only [Real.volume_Ioo]
  have he (j : Fin (2*m)) : (((c j : ℕ) : ℝ)+1)/3-((c j : ℕ) : ℝ)/3 = 1/3 := by ring
  simp_rw [he]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/3)]
  congr 1
  rw [one_div, inv_pow]

/-- The global affine change of variables has inverse Jacobian `3^(2*m)`.
This identity also respects the totalized integral convention. -/
theorem integral_comp_rectangleCellParameter (m : ℕ) (c : Fin (2*m) → Fin 3)
    (f : EvenCoordinates m → ℂ) :
    (∫ v, f (rectangleCellParameter m c v) ∂productVolume m) =
      (3 : ℝ)^(2*m) • ∫ u, f u ∂productVolume m := by
  simp only [productVolume, ← volume_pi]
  let b : EvenCoordinates m := fun j => ((c j : ℕ) : ℝ)/3
  have he : rectangleCellParameter m c = fun v => b + (3 : ℝ)⁻¹ • v := by
    funext v j
    simp only [rectangleCellParameter, Pi.add_apply, Pi.smul_apply, smul_eq_mul, b]
    ring
  rw [he]
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EvenCoordinates m))
    (fun w => f (b+w)) (by norm_num : (0 : ℝ) ≤ 3)
  rw [integral_add_left_eq_self] at h
  simpa only [EvenCoordinates, Module.finrank_pi, Fintype.card_fin] using h

/-- A cell integral is exactly a unit-cube integral with Jacobian `3^(-2*m)`.
No regularity beyond that needed by the totalized Bochner integral is assumed. -/
theorem integral_rectangleCell_eq_scaled (m : ℕ) (c : Fin (2*m) → Fin 3)
    (f : EvenCoordinates m → ℂ) :
    (∫ u in rectangleCellBox m c, f u ∂productVolume m) =
      ((3 : ℝ)^(2*m))⁻¹ •
        ∫ v in openUnitCube m, f (rectangleCellParameter m c v) ∂productVolume m := by
  have hi (v : EvenCoordinates m) :
      (rectangleCellBox m c).indicator f (rectangleCellParameter m c v) =
        (openUnitCube m).indicator (fun w => f (rectangleCellParameter m c w)) v := by
    by_cases hv : v ∈ openUnitCube m
    · rw [indicator_of_mem hv, indicator_of_mem ((rectangleCellParameter_mem_iff m c v).mpr hv)]
    · rw [indicator_of_notMem hv,
        indicator_of_notMem (mt (rectangleCellParameter_mem_iff m c v).mp hv)]
  have h := integral_comp_rectangleCellParameter m c ((rectangleCellBox m c).indicator f)
  simp_rw [hi] at h
  rw [integral_indicator (isOpen_openUnitCube m).measurableSet,
    integral_indicator (measurableSet_rectangleCellBox m c)] at h
  rw [h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)), one_smul]

/-- The exact affine-cell decomposition in unit-cube coordinates. -/
theorem integral_cube_eq_scaled_sum_rectangleCells (m : ℕ) (f : EvenCoordinates m → ℂ)
    (hf : IntegrableOn f (openUnitCube m) (productVolume m)) :
    (∫ u in openUnitCube m, f u ∂productVolume m) =
      ((3 : ℝ)^(2*m))⁻¹ •
        ∑ c : Fin (2*m) → Fin 3,
          ∫ v in openUnitCube m, f (rectangleCellParameter m c v) ∂productVolume m := by
  rw [integral_cube_eq_sum_rectangleCells m f hf]
  simp_rw [integral_rectangleCell_eq_scaled]
  exact (Finset.smul_sum ..).symm

/-- The terminal-rectangle integral is the finite sum of its segment cells. -/
theorem contourIntegral_eq_sum_rectangleCells (m : ℕ) (s x : ℝ)
    (hInt : IntegrableOn (contourIntegrand m s x) (openUnitCube m) (productVolume m)) :
    contourIntegral m s x =
      ∑ c : Fin (2*m) → Fin 3,
        ∫ u in rectangleCellBox m c, contourIntegrand m s x u ∂productVolume m :=
  integral_cube_eq_sum_rectangleCells m (contourIntegrand m s x) hInt

/-- The exact contour-cell decomposition after affine unit-cube substitution. -/
theorem contourIntegral_eq_scaled_sum_rectangleCells (m : ℕ) (s x : ℝ)
    (hInt : IntegrableOn (contourIntegrand m s x) (openUnitCube m) (productVolume m)) :
    contourIntegral m s x = ((3 : ℝ)^(2*m))⁻¹ •
      ∑ c : Fin (2*m) → Fin 3,
        ∫ v in openUnitCube m,
          contourIntegrand m s x (rectangleCellParameter m c v) ∂productVolume m :=
  integral_cube_eq_scaled_sum_rectangleCells m (contourIntegrand m s x) hInt

end SineBetaBKT.Selberg.Contour
