module
public import SineBetaBKT.SelbergContourRayCellCoordinates
/-! Pointwise identification of the canonical all-endpoint cell. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Selberg.Contour
open Corners

@[simp] theorem cornerIndex_inl (m k : ℕ) (hk : k ≤ 2*m) (i : Fin (2*m-k)) :
    cornerIndex m k hk (Sum.inl i) = cornerLeftIndex m k hk i := rfl
@[simp] theorem cornerIndex_inr (m k : ℕ) (hk : k ≤ 2*m) (j : Fin k) :
    cornerIndex m k hk (Sum.inr j) = cornerRightIndex m k hk j := rfl

/-- Split every ordered label pair into the two internal clusters and the
left-to-right cross cluster. -/
theorem prod_orderedPairs_corner (m k : ℕ) (hk : k ≤ 2*m) (F : Fin (2*m) → Fin (2*m) → ℂ) :
    (∏ p ∈ orderedPairs (2*m), F p.1 p.2) =
      (∏ i, ∏ j ∈ Finset.univ.filter (i < ·), F (cornerLeftIndex m k hk i) (cornerLeftIndex m k hk j))*
      (∏ i, ∏ j ∈ Finset.univ.filter (i < ·), F (cornerRightIndex m k hk i) (cornerRightIndex m k hk j))*
      (∏ i, ∏ j, F (cornerLeftIndex m k hk i) (cornerRightIndex m k hk j)) := by
  simp only [orderedPairs,Finset.prod_filter]
  rw [← (Equiv.prodCongr (cornerIndex m k hk) (cornerIndex m k hk)).prod_comp
    (fun p : Fin (2*m) × Fin (2*m) => if p.1 < p.2 then F p.1 p.2 else 1)]
  rw [Fintype.prod_prod_type,Fintype.prod_sum_type]
  simp only [Fintype.prod_sum_type,Equiv.prodCongr_apply,Prod.map_apply,cornerIndex_inl,cornerIndex_inr,
    leftIndex_lt_left,rightIndex_lt_right,leftIndex_lt_right,not_rightIndex_lt_left,
    ite_true,ite_false,Finset.prod_const_one,one_mul,Finset.prod_mul_distrib]
  ring

def canonicalRayParameter (m k : ℕ) (hk : k ≤ 2*m) (v : RayCoordinates (2*m-k) k) : EvenCoordinates m :=
  rectangleCellParameter m (canonicalCornerCell m k hk) (rayToUnit m k hk v)

@[simp] theorem canonicalRayParameter_left (m k : ℕ) (hk : k ≤ 2*m) (v : RayCoordinates (2*m-k) k)
    (i : Fin (2*m-k)) : canonicalRayParameter m k hk v (cornerLeftIndex m k hk i) = v.1 i/3 := by
  simp [canonicalRayParameter,rectangleCellParameter]
@[simp] theorem canonicalRayParameter_right (m k : ℕ) (hk : k ≤ 2*m) (v : RayCoordinates (2*m-k) k)
    (j : Fin k) : canonicalRayParameter m k hk v (cornerRightIndex m k hk j) = (3-v.2 j)/3 := by
  simp only [canonicalRayParameter,rectangleCellParameter,canonicalCornerCell_right,
    Fin.val_two,rayToUnit_right,Nat.cast_ofNat]
  ring

theorem contourPoint_left_height {y : ℝ} (hy : y ≤ 1) :
    contourPoint 1 (y/3) = Rays.leftPoint y := by
  rw [contourPoint_one,rectangle_left (by linarith)]
  unfold Rays.leftPoint
  congr 1
  push_cast
  ring

theorem contourPoint_right_height {v : ℝ} (hv : v ≤ 1) :
    contourPoint 1 ((3-v)/3) = Rays.rightPoint v := by
  rw [contourPoint_one,rectangle_right (by linarith)]
  unfold Rays.rightPoint
  congr 2
  push_cast
  ring

theorem contourTangent_left_height {y : ℝ} (hy : y < 1) :
    contourTangent 1 (y/3) = 3*Complex.I := by
  rw [contourTangent_one]
  unfold rectangleSlope
  rw [ite_eq_left (by linarith : y/3 ≤ 1/3)]

theorem contourTangent_right_height {v : ℝ} (hv : v < 1) :
    contourTangent 1 ((3-v)/3) = -3*Complex.I := by
  rw [contourTangent_one]
  unfold rectangleSlope
  rw [ite_eq_right (by linarith : ¬(3-v)/3 ≤ 1/3),
    ite_eq_right (by linarith : ¬(3-v)/3 ≤ 2/3)]

theorem gap_left_height {y z : ℝ} (hy : y ≤ 1) (hz : z ≤ 1) :
    gap 1 (y/3) (z/3) = Complex.I*((|y-z|:ℝ):ℂ) := by
  unfold gap
  by_cases h : y ≤ z
  · rw [max_eq_right (by linarith : y/3 ≤ z/3),min_eq_left (by linarith : y/3 ≤ z/3),
      contourPoint_left_height hz,contourPoint_left_height hy,abs_of_nonpos (by linarith : y-z ≤ 0)]
    unfold Rays.leftPoint
    push_cast
    ring
  · rw [max_eq_left (by linarith : z/3 ≤ y/3),min_eq_right (by linarith : z/3 ≤ y/3),
      contourPoint_left_height hy,contourPoint_left_height hz,abs_of_nonneg (by linarith : 0 ≤ y-z)]
    unfold Rays.leftPoint
    push_cast
    ring

theorem gap_right_height {v w : ℝ} (hv : v ≤ 1) (hw : w ≤ 1) :
    gap 1 ((3-v)/3) ((3-w)/3) = (-Complex.I)*((|v-w|:ℝ):ℂ) := by
  unfold gap
  by_cases h : v ≤ w
  · rw [max_eq_left (by linarith : (3-w)/3 ≤ (3-v)/3),min_eq_right (by linarith : (3-w)/3 ≤ (3-v)/3),
      contourPoint_right_height hv,contourPoint_right_height hw,abs_of_nonpos (by linarith : v-w ≤ 0)]
    unfold Rays.rightPoint
    push_cast
    ring
  · rw [max_eq_right (by linarith : (3-v)/3 ≤ (3-w)/3),min_eq_left (by linarith : (3-v)/3 ≤ (3-w)/3),
      contourPoint_right_height hw,contourPoint_right_height hv,abs_of_nonneg (by linarith : 0 ≤ v-w)]
    unfold Rays.rightPoint
    push_cast
    ring

theorem gap_cross_height {y v : ℝ} (hy : y ≤ 1) (hv : v ≤ 1) :
    gap 1 (y/3) ((3-v)/3) = Rays.rightPoint v-Rays.leftPoint y := by
  unfold gap
  have h : y/3 ≤ (3-v)/3 := by linarith
  rw [max_eq_right h,min_eq_left h,contourPoint_right_height hv,contourPoint_left_height hy]

/-- The full contour integrand in canonical affine-cell coordinates. Every
Jacobian 3 from the path tangent is retained explicitly. -/
theorem canonicalRayParameter_integrand {m k : ℕ} (hk : k ≤ 2*m) (x : ℝ)
    (v : RayCoordinates (2*m-k) k) (hl : ∀ i, v.1 i ∈ Ioo (0:ℝ) 1) (hr : ∀ j, v.2 j ∈ Ioo (0:ℝ) 1) :
    contourIntegrand m 1 x (canonicalRayParameter m k hk v) =
      (3:ℂ)^(2*m)*Rays.rectangleRayPrimitive m x v := by
  let t := canonicalRayParameter m k hk v
  have hparL i : t (cornerLeftIndex m k hk i) = v.1 i/3 := canonicalRayParameter_left m k hk v i
  have hparR j : t (cornerRightIndex m k hk j) = (3-v.2 j)/3 := canonicalRayParameter_right m k hk v j
  have hPL i : contourPoint 1 (t (cornerLeftIndex m k hk i)) = Rays.leftPoint (v.1 i) := by
    rw [hparL,contourPoint_left_height (hl i).2.le]
  have hPR j : contourPoint 1 (t (cornerRightIndex m k hk j)) = Rays.rightPoint (v.2 j) := by
    rw [hparR,contourPoint_right_height (hr j).2.le]
  have hTL i : contourTangent 1 (t (cornerLeftIndex m k hk i)) = 3*Complex.I := by
    rw [hparL,contourTangent_left_height (hl i).2]
  have hTR j : contourTangent 1 (t (cornerRightIndex m k hk j)) = -3*Complex.I := by
    rw [hparR,contourTangent_right_height (hr j).2]
  have hsum : (∑ a, contourPoint 1 (t a)) =
      (∑ i, Rays.leftPoint (v.1 i))+(∑ j, Rays.rightPoint (v.2 j)) := by
    rw [sum_cornerIndex m k hk]
    simp_rw [hPL,hPR]
  have hEL i : contourEndpointFactor m 1 (t (cornerLeftIndex m k hk i))*contourTangent 1 (t (cornerLeftIndex m k hk i)) =
      3*Rays.leftEndpointFactor (1/(m:ℝ)) (v.1 i) := by
    unfold contourEndpointFactor
    rw [hPL,hTL]
    unfold Rays.leftEndpointFactor betaExponent
    ring
  have hER j : contourEndpointFactor m 1 (t (cornerRightIndex m k hk j))*contourTangent 1 (t (cornerRightIndex m k hk j)) =
      3*Rays.rightEndpointFactor (1/(m:ℝ)) (v.2 j) := by
    unfold contourEndpointFactor
    rw [hPR,hTR]
    unfold Rays.rightEndpointFactor betaExponent
    ring
  have hET : (∏ a, contourEndpointFactor m 1 (t a)*contourTangent 1 (t a)) =
      (3:ℂ)^(2*m)*((∏ i, Rays.leftEndpointFactor (1/(m:ℝ)) (v.1 i))*
        (∏ j, Rays.rightEndpointFactor (1/(m:ℝ)) (v.2 j))) := by
    rw [prod_cornerIndex m k hk]
    simp_rw [hEL,hER,Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hp : (3:ℂ)^(2*m-k)*(3:ℂ)^k = (3:ℂ)^(2*m) := by rw [← pow_add,Nat.sub_add_cancel hk]
    linear_combination ((∏ i, Rays.leftEndpointFactor (1/(m:ℝ)) (v.1 i))*
      (∏ j, Rays.rightEndpointFactor (1/(m:ℝ)) (v.2 j)))*hp
  have hGL i j : contourGapFactor m 1 (t (cornerLeftIndex m k hk i)) (t (cornerLeftIndex m k hk j)) =
      (Complex.I*((|v.1 i-v.1 j|:ℝ):ℂ))^((2/(m:ℝ):ℝ):ℂ) := by
    unfold contourGapFactor
    rw [hparL,hparL,gap_left_height (hl i).2.le (hl j).2.le]
    rfl
  have hGR i j : contourGapFactor m 1 (t (cornerRightIndex m k hk i)) (t (cornerRightIndex m k hk j)) =
      ((-Complex.I)*((|v.2 i-v.2 j|:ℝ):ℂ))^((2/(m:ℝ):ℝ):ℂ) := by
    unfold contourGapFactor
    rw [hparR,hparR,gap_right_height (hr i).2.le (hr j).2.le]
    rfl
  have hGC i j : contourGapFactor m 1 (t (cornerLeftIndex m k hk i)) (t (cornerRightIndex m k hk j)) =
      (Rays.rightPoint (v.2 j)-Rays.leftPoint (v.1 i))^((2/(m:ℝ):ℝ):ℂ) := by
    unfold contourGapFactor
    rw [hparL,hparR,gap_cross_height (hl i).2.le (hr j).2.le]
    rfl
  have hG := prod_orderedPairs_corner m k hk (fun a b => contourGapFactor m 1 (t a) (t b))
  simp_rw [hGL,hGR,hGC] at hG
  change contourIntegrand m 1 x t = _
  unfold contourIntegrand contourWeight
  rw [show Complex.exp (Complex.I*(x:ℂ)*((∑ j, contourPoint 1 (t j))-(m:ℂ))) =
      Rays.rectangleRayExponential m x v by rw [hsum];rfl]
  rw [show Rays.rectangleRayExponential m x v*(∏ j, contourEndpointFactor m 1 (t j))*
      (∏ p ∈ orderedPairs (2*m), contourGapFactor m 1 (t p.1) (t p.2))*(∏ j, contourTangent 1 (t j)) =
      Rays.rectangleRayExponential m x v*((∏ j, contourEndpointFactor m 1 (t j))*(∏ j, contourTangent 1 (t j)))*
        (∏ p ∈ orderedPairs (2*m), contourGapFactor m 1 (t p.1) (t p.2)) by ring]
  rw [← Finset.prod_mul_distrib,hET,hG]
  unfold Rays.rectangleRayPrimitive
  rw [Rays.rectangleRayFactor_expanded]
  ring

end SineBetaBKT.Selberg.Contour
