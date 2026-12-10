module

public import SineBetaBKT.SelbergContourKernel
public import SineBetaBKT.FangSelbergFluxIntegral
public import SineBetaBKT.FangSelbergSingularBounds

/-! Integrable majorants for a selected contour gap derivative. The velocity
absorbs the beta singularity of the differentiated coordinate, leaving a
single integrable collision power and the other beta factors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Selberg.Contour
open Fang

/-- The real nonnegative majorant after selecting the gap (i,j) and absorbing
the beta factor of coordinate i with the contour velocity. -/
def pairMajorant (m : ℕ) (i j : Fin (2*m)) (u : EvenCoordinates m) : ℝ :=
  |u i-u j|^(differenceExponent m-1)*∏ k ∈ Finset.univ.erase i, betaFactor m (u k)

lemma pairMajorant_nonneg {m : ℕ} (i j : Fin (2*m)) (u : EvenCoordinates m)
    (hu : u ∈ openUnitCube m) : 0 ≤ pairMajorant m i j u := by
  unfold pairMajorant
  apply mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  apply Finset.prod_nonneg
  intro k _
  apply Real.rpow_nonneg
  exact mul_nonneg (mem_openUnitCube.mp hu k).1.le (sub_nonneg.mpr (mem_openUnitCube.mp hu k).2.le)

lemma measurable_pairMajorant (m : ℕ) (i j : Fin (2*m)) : Measurable (pairMajorant m i j) := by
  unfold pairMajorant betaFactor
  fun_prop

lemma pairMajorant_update {m : ℕ} (i j : Fin (2*m)) (hij : i ≠ j)
    (u : EvenCoordinates m) (t : ℝ) :
    pairMajorant m i j (Function.update u i t)=
      |t-u j|^(differenceExponent m-1)*∏ k ∈ Finset.univ.erase i, betaFactor m (u k) := by
  unfold pairMajorant
  rw [Function.update_self,Function.update_of_ne hij.symm]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

lemma cube_indicator_pairMajorant_update {m : ℕ} (i j : Fin (2*m)) (hij : i ≠ j)
    (u : EvenCoordinates m) (hu : ∀ k, k ≠ i → u k ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    (openUnitCube m).indicator (pairMajorant m i j) (Function.update u i t)=
      (Ioo (0 : ℝ) 1).indicator (fun t =>
        |t-u j|^(differenceExponent m-1)*∏ k ∈ Finset.univ.erase i, betaFactor m (u k)) t := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · have hc : Function.update u i t ∈ openUnitCube m := by
      apply mem_openUnitCube.mpr
      intro k
      by_cases hki : k=i
      · subst k; simpa only [Function.update_self,Set.mem_Ioo] using ht
      · simpa only [Function.update_of_ne hki,Set.mem_Ioo] using hu k hki
    rw [Set.indicator_of_mem hc,Set.indicator_of_mem ht,pairMajorant_update i j hij]
  · have hc : Function.update u i t ∉ openUnitCube m := by
      intro h
      have hh := mem_openUnitCube.mp h i
      simp only [Function.update_self] at hh
      exact ht hh
    rw [Set.indicator_of_notMem hc,Set.indicator_of_notMem ht]

lemma cube_indicator_pairMajorant_update_bad {m : ℕ} (i j : Fin (2*m))
    (u : EvenCoordinates m) (hu : ¬∀ k, k ≠ i → u k ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    (openUnitCube m).indicator (pairMajorant m i j) (Function.update u i t)=0 := by
  apply Set.indicator_of_notMem
  intro hc
  apply hu
  intro k hki
  have hh := mem_openUnitCube.mp hc k
  simpa only [Function.update_of_ne hki,Set.mem_Ioo] using hh

/-- Every selected-pair singular majorant is integrable on the actual cube.
This is a global product statement, not just integrability on fixed sections. -/
theorem integrableOn_pairMajorant {m : ℕ} (hm : 0 < m) (i j : Fin (2*m)) (hij : i ≠ j) :
    IntegrableOn (pairMajorant m i j) (openUnitCube m) (productVolume m) := by
  let F : EvenCoordinates m → ℂ := fun u => ((openUnitCube m).indicator (pairMajorant m i j) u : ℝ)
  have hF : Measurable F := Complex.measurable_ofReal.comp
    ((measurable_pairMajorant m i j).indicator (isOpen_openUnitCube m).measurableSet)
  have hsec (u : EvenCoordinates m) : Integrable (fun t : ℝ => F (Function.update u i t)) := by
    by_cases hu : ∀ k, k ≠ i → u k ∈ Ioo (0 : ℝ) 1
    · have hj : u j ∈ Icc (0 : ℝ) 1 := ⟨(hu j hij.symm).1.le,(hu j hij.symm).2.le⟩
      have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegrable_abs_sub_rpow (q := differenceExponent m) (by unfold differenceExponent; positivity) hj)
      have hc : IntegrableOn (fun t : ℝ =>
          |t-u j|^(differenceExponent m-1)*∏ k ∈ Finset.univ.erase i, betaFactor m (u k)) (Ioo 0 1) :=
        hi.mul_const _
      have hci := (integrable_indicator_iff measurableSet_Ioo).mpr hc
      convert hci.ofReal using 1
      funext t
      exact congrArg (fun a : ℝ => (a : ℂ)) (cube_indicator_pairMajorant_update i j hij u hu t)
    · have he : (fun t : ℝ => F (Function.update u i t))=fun _ => 0 := by
        funext t
        simp only [F,cube_indicator_pairMajorant_update_bad i j u hu t,Complex.ofReal_zero]
      rw [he]
      exact integrable_zero _ _ _
  have hb (u : EvenCoordinates m) (hu : ∀ k, k ≠ i → u k ∈ Ioo (0 : ℝ) 1) :
      (∫ t : ℝ, ‖F (Function.update u i t)‖) ≤
        (m : ℝ)*∏ k ∈ Finset.univ.erase i, betaFactor m (u k) := by
    let P : ℝ := ∏ k ∈ Finset.univ.erase i, betaFactor m (u k)
    have hP : 0 ≤ P := by
      apply Finset.prod_nonneg
      intro k hk
      exact Real.rpow_nonneg (mul_nonneg (hu k (Finset.mem_erase.mp hk).1).1.le
        (sub_nonneg.mpr (hu k (Finset.mem_erase.mp hk).1).2.le)) _
    have he (t : ℝ) : ‖F (Function.update u i t)‖=
        (Ioo (0 : ℝ) 1).indicator (fun t => |t-u j|^(differenceExponent m-1)*P) t := by
      dsimp only [F]
      rw [cube_indicator_pairMajorant_update i j hij u hu t,Complex.norm_real,Real.norm_eq_abs]
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hP)
      · rw [Set.indicator_of_notMem ht,abs_zero]
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioo,integral_mul_const,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact mul_le_mul_of_nonneg_right
      (integral_selberg_collision_le hm ⟨(hu j hij.symm).1.le,(hu j hij.symm).2.le⟩) hP
  have hi := integrable_of_update_sections_beta_bound hm i F hF (m : ℝ) (Nat.cast_nonneg m)
    hsec hb (fun u hu t => by simp only [F,cube_indicator_pairMajorant_update_bad i j u hu t,Complex.ofReal_zero])
  have hiC : Integrable F (productVolume m) := by
    simpa only [productVolume,← volume_pi] using hi
  have hir : Integrable (fun u => (F u).re) (productVolume m) := hiC.re
  have hi' : Integrable ((openUnitCube m).indicator (pairMajorant m i j)) (productVolume m) := by
    exact hir
  exact (integrable_indicator_iff (isOpen_openUnitCube m).measurableSet).mp hi'

end SineBetaBKT.Selberg.Contour
