module
public import SineBetaBKT.FangSelbergGeneratorAlgebra
public import SineBetaBKT.FangSelbergFluxSection

/-! The exact weighted identity joining the independently checked finite
symmetric algebra to the coordinate fluxes for the actual Selberg weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Fang
open Selberg

lemma differenceProduct_eq_zero_of_collision {m : ℕ} (hm : 0 < m) (u : EvenCoordinates m)
    (hu : ¬Function.Injective u) : differenceProduct m u=0 := by
  classical
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hu
  have hq : differenceExponent m ≠ 0 := by unfold differenceExponent; positivity
  unfold differenceProduct
  rcases lt_or_gt_of_ne hne with h | h
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (show j ∈ Finset.univ.filter (i < ·) by simp [h])
    rw [hij,sub_self,abs_zero,Real.zero_rpow hq]
  · apply Finset.prod_eq_zero (Finset.mem_univ j)
    apply Finset.prod_eq_zero (show i ∈ Finset.univ.filter (j < ·) by simp [h])
    rw [hij,sub_self,abs_zero,Real.zero_rpow hq]

lemma evenWeight_eq_zero_of_collision {m : ℕ} (hm : 0 < m) (u : EvenCoordinates m)
    (hu : ¬Function.Injective u) : evenWeight m u=0 := by
  by_cases hc : u ∈ openUnitCube m
  · rw [evenWeight,Set.indicator_of_mem hc,differenceProduct_eq_zero_of_collision hm u hu,mul_zero]
  · exact evenWeight_eq_zero_of_notMem hc

lemma sum_coordinateDivergenceKernel_eq (m r : ℕ) (x : ℝ) (u : EvenCoordinates m) :
    (∑ i, coordinateDivergenceKernel m r x i u) =
      (Complex.exp (Complex.I*(x : ℂ)*(centeredStatistic m u : ℂ))*(evenWeight m u : ℂ))*
        centeredDivergence m r x u := by
  classical
  unfold coordinateDivergenceKernel centeredDivergence centeredDivergencePolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hden (j : Fin (2*m)) : (u i-1/2)-(u j-1/2)=u i-u j := by ring
  simp_rw [hden]
  unfold differenceExponent
  push_cast
  ring

/-- The weighted divergence identity holds even on the collision set:
both sides vanish pointwise there. Thus no discarded diagonal event is
needed at the final finite-dimensional summation. -/
theorem sum_coordinateDivergenceKernel_eq_choose_generator {m r : ℕ}
    (hm : 0 < m) (hr0 : 1 ≤ r) (hr : r ≤ 2*m) (x : ℝ) (u : EvenCoordinates m) :
    (∑ i, coordinateDivergenceKernel m r x i u) =
      ((2*m).choose r : ℂ)*centeredGeneratorKernel m r x u := by
  by_cases hu : Function.Injective u
  · have hz : Function.Injective (fun i => u i-1/2) := by
      intro i j hij
      apply hu
      linarith
    rw [sum_coordinateDivergenceKernel_eq,centeredDivergence_eq_choose_mul_generator hm hr0 hr x u hz]
    unfold centeredGeneratorKernel
    ring
  · have hW := evenWeight_eq_zero_of_collision hm u hu
    simp only [coordinateDivergenceKernel,centeredGeneratorKernel,hW,Complex.ofReal_zero,
      mul_zero,zero_mul,Finset.sum_const_zero]

/-- Once actual coordinate Fubini gives integrable zero divergences, the
summed IBP assertion follows without any additional analytic input. -/
theorem hasCenteredSelbergIBP_of_coordinate_integrals {m : ℕ} (hm : 0 < m)
    (hInt : ∀ r x i, Integrable (coordinateDivergenceKernel m r x i) (productVolume m))
    (hZero : ∀ r x i, (∫ u, coordinateDivergenceKernel m r x i u ∂productVolume m)=0) :
    HasCenteredSelbergIBP m := by
  intro x _hx r hr0 hr
  have hi := integral_finsetSum Finset.univ (fun i _ => hInt r x i)
  have he : (fun u : EvenCoordinates m => ∑ i, coordinateDivergenceKernel m r x i u) =
      fun u => ((2*m).choose r : ℂ)*centeredGeneratorKernel m r x u :=
    funext (sum_coordinateDivergenceKernel_eq_choose_generator hm hr0 hr x)
  rw [he,integral_const_mul] at hi
  simp only [hZero,Finset.sum_const_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hr))

end SineBetaBKT.Fang
