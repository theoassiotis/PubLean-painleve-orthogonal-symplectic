import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyAnalytic
import PainleveOrthogonalSymplectic.JacobiExteriorCauchyBlockRepresentatives
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Entrywise physical representatives of the full finite-contour minus operator. -/
open Complex Filter MeasureTheory Set
open scoped Real Topology ENNReal
open private chartCauchy circleChart from PainleveOrthogonalSymplectic.JacobiPhysicalCauchyAnalytic
noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

local notation "μC" => (@AddCircle.haarAddCircle (2*Real.pi) rhFiniteCircle_period_pos)
local notation "μR" => (Measure.restrict (volume : Measure ℝ) (Ioi (0 : ℝ)))
variable {r : ℝ} (P : JacobiExteriorContour r)
local notation "Data" => FiniteErrorContourL2 (Fin 2) Piece P.length

private theorem circleValue_eq_physical_integral (q : Fin 2) (g : FiniteCircleL2) (z : ℂ) :
    circleValue r q g z = ∫ x : AddCircle (2*Real.pi),
      (-circleRadialPoint r x/(P.circlePoint q x-z))*g x ∂μC := by
  unfold circleValue chartCauchy
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  simp only [circleChart,circlePoint,div_eq_mul_inv]
  ring

private theorem segmentValue_eq_physical_integral (k : Piece) (g : FiniteSegmentL2 (P.length k)) (z : ℂ) :
    P.segmentValue k g z = (if P.outward k then (1:ℂ) else -1) *
      ∫ s in Ioc 0 (P.length k), (P.direction k/((2*(Real.pi:ℂ)*I)*(P.point k s-z)))*g s := by
  rw [P.segmentValue_eq_eval]
  unfold finiteSegmentCauchyIntegral
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro s
  dsimp only
  have he : P.direction k*(s:ℂ)-(z-P.attachment k)=P.point k s-z := by unfold point; ring
  simp only [he,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Circle source block in the literal physical evaluation API. -/
theorem coeFn_circleToSegment_eq_circleValue (q : Fin 2) (k : Piece) (g : FiniteCircleL2) :
    P.circleToSegment q k g =ᵐ[(μR).restrict (Iic (P.length k))]
      fun s => circleValue r q g (P.point k s) := by
  filter_upwards [P.coeFn_circleToSegment q k g] with s hs
  rw [hs,P.circleValue_eq_physical_integral]

/-- Segment source block in the literal physical evaluation API. -/
theorem coeFn_segmentToCircle_eq_segmentValue (k : Piece) (q : Fin 2)
    (g : FiniteSegmentL2 (P.length k)) :
    P.segmentToCircle k q g =ᵐ[μC] fun x => P.segmentValue k g (P.circlePoint q x) := by
  filter_upwards [P.coeFn_segmentToCircle k q g] with x hx
  rw [hx,P.segmentValue_eq_physical_integral]

/-- Distinct segment block in the literal physical evaluation API. -/
theorem coeFn_segmentInteraction_eq_segmentValue (k l : Piece) (hne : k≠l)
    (g : FiniteSegmentL2 (P.length k)) :
    P.segmentInteraction k l g =ᵐ[(μR).restrict (Iic (P.length l))]
      fun s => P.segmentValue k g (P.point l s) := by
  filter_upwards [P.coeFn_segmentInteraction k l hne g] with s hs
  rw [hs,P.segmentValue_eq_eval]
  unfold finiteSegmentCauchyIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  simp only [segmentKernel,point,div_eq_mul_inv]
  ring

/-- Exact block algebra on the finite segment component, before choosing representatives. -/
theorem cauchyMinus_segment_apply (f : Data) (k : Piece) (i j : Fin 2) :
    (P.cauchyMinus (Fin 2) f).2 k i j =
      finiteSegmentCauchyMinus (P.length k) (P.outward k) (f.2 k i j) +
      ((P.circleToSegment 0 k (f.1.1 i j)+P.circleToSegment 1 k (f.1.2 i j)) +
        ∑ q ∈ Finset.univ.erase k, P.segmentInteraction q k (f.2 q i j)) := by
  simp [cauchyMinus,finiteErrorContourCauchyMinus,finiteErrorContourDiagonalMinus,cauchyOffDiagonal,
    finiteErrorContourOffDiagonal,fromCircles,matrixCircleToSegment,toCircles,matrixSegmentToCircle,
    matrixSegmentInteraction,circleComponent,Fin.sum_univ_two,matrixFiniteSegmentCauchyMinus]

/-- Exact block algebra on the circle centered at zero. -/
theorem cauchyMinus_circle_zero_apply (f : Data) (i j : Fin 2) :
    (P.cauchyMinus (Fin 2) f).1.1 i j =
      (circleCauchyMinus (2*Real.pi) (f.1.1 i j)+
        circleOffDiagonalCauchyCLM (2*Real.pi) r r (-1) (f.1.2 i j)) +
        ∑ k, P.segmentToCircle k 0 (f.2 k i j) := by
  simp [cauchyMinus,finiteErrorContourCauchyMinus,finiteErrorContourDiagonalMinus,cauchyOffDiagonal,
    finiteErrorContourOffDiagonal,twoCircleCauchyMinus,toCircles,matrixSegmentToCircle,Prod.fst_sum,Finset.sum_apply,matrixCircleCauchyMinus_apply]

/-- Exact block algebra on the circle centered at one. -/
theorem cauchyMinus_circle_one_apply (f : Data) (i j : Fin 2) :
    (P.cauchyMinus (Fin 2) f).1.2 i j =
      (circleOffDiagonalCauchyCLM (2*Real.pi) r r 1 (f.1.1 i j)+
        circleCauchyMinus (2*Real.pi) (f.1.2 i j)) +
        ∑ k, P.segmentToCircle k 1 (f.2 k i j) := by
  simp [cauchyMinus,finiteErrorContourCauchyMinus,finiteErrorContourDiagonalMinus,cauchyOffDiagonal,
    finiteErrorContourOffDiagonal,twoCircleCauchyMinus,toCircles,matrixSegmentToCircle,Prod.snd_sum,Finset.sum_apply,matrixCircleCauchyMinus_apply]

private theorem lp_sum_representatives {X κ : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Finset κ) (A : κ → Lp ℂ 2 μ) (V : κ → X → ℂ)
    (h : ∀ q∈S, A q =ᵐ[μ] V q) :
    (∑ q∈S, A q) =ᵐ[μ] fun x => ∑ q∈S, V q x := by
  have hAll := (Filter.eventually_all_finset S).mpr h
  filter_upwards [Lp.coeFn_fun_finsetSum S A,hAll] with x hSum hAll
  rw [hSum]
  exact Finset.sum_congr rfl (fun q hq => hAll q hq)

/-- On a segment the full minus map is its self `L²` trace plus the literal
Cauchy evaluations from the two circles and all other segments. -/
theorem coeFn_cauchyMinus_segment (f : Data) (k : Piece) (i j : Fin 2) :
    (P.cauchyMinus (Fin 2) f).2 k i j =ᵐ[(μR).restrict (Iic (P.length k))]
      fun s => finiteSegmentCauchyMinus (P.length k) (P.outward k) (f.2 k i j) s +
        (circleValue r 0 (f.1.1 i j) (P.point k s)+circleValue r 1 (f.1.2 i j) (P.point k s)+
          ∑ q∈Finset.univ.erase k, P.segmentValue q (f.2 q i j) (P.point k s)) := by
  let A := P.circleToSegment 0 k (f.1.1 i j)
  let B := P.circleToSegment 1 k (f.1.2 i j)
  let S := ∑ q∈Finset.univ.erase k, P.segmentInteraction q k (f.2 q i j)
  have hAB := (Lp.coeFn_add A B).trans
    ((P.coeFn_circleToSegment_eq_circleValue 0 k _).add
      (P.coeFn_circleToSegment_eq_circleValue 1 k _))
  have hS : S =ᵐ[(μR).restrict (Iic (P.length k))] fun s =>
      ∑ q∈Finset.univ.erase k, P.segmentValue q (f.2 q i j) (P.point k s) := by
    apply lp_sum_representatives
    intro q hq
    exact P.coeFn_segmentInteraction_eq_segmentValue q k (Finset.mem_erase.mp hq).1 _
  have hTail := (Lp.coeFn_add (A+B) S).trans (hAB.add hS)
  have hFull := (Lp.coeFn_add (finiteSegmentCauchyMinus (P.length k) (P.outward k) (f.2 k i j))
    ((A+B)+S)).trans (Filter.EventuallyEq.rfl.add hTail)
  rw [P.cauchyMinus_segment_apply]
  exact hFull

private theorem coeFn_mutualCircle_zero (g : FiniteCircleL2) :
    circleOffDiagonalCauchyCLM (2*Real.pi) r r (-1) g =ᵐ[μC]
      fun x => circleValue r 1 g (P.circlePoint 0 x) := by
  have hSep : r+|r|<‖(-1:ℂ)‖ := by
    rw [abs_of_pos P.upper.radius_pos]
    norm_num
    linarith [P.upper.radius_lt_half]
  filter_upwards [coeFn_circleOffDiagonalCauchyCLM_eq_evaluation P.upper.radius_pos hSep g] with x hx
  have hNorm : ‖P.circlePoint 0 x-center 1‖≠r := by
    simpa [circlePoint,center,sub_eq_add_neg,add_comm] using
      (norm_circleInteraction_target_gt P.upper.radius_pos hSep x).ne'
  rw [circleValue_eq_eval_of_norm P.upper.radius_pos 1 hNorm g]
  simpa [circlePoint,center,sub_eq_add_neg,add_comm] using hx

private theorem coeFn_mutualCircle_one (g : FiniteCircleL2) :
    circleOffDiagonalCauchyCLM (2*Real.pi) r r 1 g =ᵐ[μC]
      fun x => circleValue r 0 g (P.circlePoint 1 x) := by
  have hSep : r+|r|<‖(1:ℂ)‖ := by
    rw [abs_of_pos P.upper.radius_pos,norm_one]
    linarith [P.upper.radius_lt_half]
  filter_upwards [coeFn_circleOffDiagonalCauchyCLM_eq_evaluation P.upper.radius_pos hSep g] with x hx
  have hNorm : ‖P.circlePoint 1 x-center 0‖≠r := by
    simpa [circlePoint,center] using (norm_circleInteraction_target_gt P.upper.radius_pos hSep x).ne'
  rw [circleValue_eq_eval_of_norm P.upper.radius_pos 0 hNorm g]
  simpa [circlePoint,center] using hx

/-- On the zero-centered circle the minus map is its interior self trace,
the literal value from the other circle, and all four segment values. -/
theorem coeFn_cauchyMinus_circle_zero (f : Data) (i j : Fin 2) :
    (P.cauchyMinus (Fin 2) f).1.1 i j =ᵐ[μC] fun x =>
      circleCauchyMinus (2*Real.pi) (f.1.1 i j) x +
        circleValue r 1 (f.1.2 i j) (P.circlePoint 0 x) +
        ∑ k, P.segmentValue k (f.2 k i j) (P.circlePoint 0 x) := by
  let A := circleCauchyMinus (2*Real.pi) (f.1.1 i j)
  let B := circleOffDiagonalCauchyCLM (2*Real.pi) r r (-1) (f.1.2 i j)
  let S := ∑ k, P.segmentToCircle k 0 (f.2 k i j)
  have hAB := (Lp.coeFn_add A B).trans
    (Filter.EventuallyEq.rfl.add (P.coeFn_mutualCircle_zero (f.1.2 i j)))
  have hS : S =ᵐ[μC] fun x => ∑ k, P.segmentValue k (f.2 k i j) (P.circlePoint 0 x) := by
    apply lp_sum_representatives
    intro k _
    exact P.coeFn_segmentToCircle_eq_segmentValue k 0 _
  rw [P.cauchyMinus_circle_zero_apply]
  exact (Lp.coeFn_add (A+B) S).trans (hAB.add hS)

/-- On the one-centered circle the minus map is its interior self trace,
the literal value from the other circle, and all four segment values. -/
theorem coeFn_cauchyMinus_circle_one (f : Data) (i j : Fin 2) :
    (P.cauchyMinus (Fin 2) f).1.2 i j =ᵐ[μC] fun x =>
      circleValue r 0 (f.1.1 i j) (P.circlePoint 1 x) +
        circleCauchyMinus (2*Real.pi) (f.1.2 i j) x +
        ∑ k, P.segmentValue k (f.2 k i j) (P.circlePoint 1 x) := by
  let A := circleOffDiagonalCauchyCLM (2*Real.pi) r r 1 (f.1.1 i j)
  let B := circleCauchyMinus (2*Real.pi) (f.1.2 i j)
  let S := ∑ k, P.segmentToCircle k 1 (f.2 k i j)
  have hAB := (Lp.coeFn_add A B).trans
    ((P.coeFn_mutualCircle_one (f.1.1 i j)).add Filter.EventuallyEq.rfl)
  have hS : S =ᵐ[μC] fun x => ∑ k, P.segmentValue k (f.2 k i j) (P.circlePoint 1 x) := by
    apply lp_sum_representatives
    intro k _
    exact P.coeFn_segmentToCircle_eq_segmentValue k 1 _
  rw [P.cauchyMinus_circle_one_apply]
  exact (Lp.coeFn_add (A+B) S).trans (hAB.add hS)

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
