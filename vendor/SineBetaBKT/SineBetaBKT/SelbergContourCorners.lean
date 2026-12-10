module

public import SineBetaBKT.SelbergContourCellSplit
public import SineBetaBKT.SelbergContourRayCellCoordinates

/-! The exact grouping of the vertical cells and the error against the
nonoscillating power-law envelope. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Contour

open Corners

theorem canonicalCornerCell_isCornerCell (m k : ℕ) (hk : k ≤ 2*m) :
    IsCornerCell (canonicalCornerCell m k hk) := by
  intro i
  obtain ⟨j,rfl⟩ := (cornerIndex m k hk).surjective i
  cases j with
  | inl j =>
    change canonicalCornerCell m k hk (cornerLeftIndex m k hk j) ≠ 1
    simp
  | inr j =>
    change canonicalCornerCell m k hk (cornerRightIndex m k hk j) ≠ 1
    simp

theorem rightLabels_canonicalCornerCell_card (m k : ℕ) (hk : k ≤ 2*m) :
    (rightLabels (canonicalCornerCell m k hk)).card = k := by
  let e : Fin k ↪ Fin (2*m) :=
    ⟨cornerRightIndex m k hk, (cornerIndex m k hk).injective.comp Sum.inr_injective⟩
  have h : rightLabels (canonicalCornerCell m k hk) = Finset.univ.map e := by
    ext i
    obtain ⟨j,rfl⟩ := (cornerIndex m k hk).surjective i
    cases j with
    | inl j =>
      have hl : cornerLeftIndex m k hk j ∉ Finset.univ.map e := by
        intro hj
        obtain ⟨a,_,he⟩ := Finset.mem_map.mp hj
        exact Sum.inr_ne_inl ((cornerIndex m k hk).injective he)
      change cornerLeftIndex m k hk j ∈ rightLabels (canonicalCornerCell m k hk) ↔
        cornerLeftIndex m k hk j ∈ Finset.univ.map e
      rw [iff_false_intro hl]
      simp [rightLabels]
    | inr j =>
      have hr : cornerRightIndex m k hk j ∈ Finset.univ.map e :=
        Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
      change cornerRightIndex m k hk j ∈ rightLabels (canonicalCornerCell m k hk) ↔
        cornerRightIndex m k hk j ∈ Finset.univ.map e
      rw [iff_true_intro hr]
      simp [rightLabels]
  rw [h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem contourIntegral_one_eq_connector_add_rays {m : ℕ} (hm : 0 < m) (x : ℝ)
    (hcell : ∀ k (hk : k ≤ 2*m),
      (∫ t in rectangleCellBox m (canonicalCornerCell m k hk),
          contourIntegrand m 1 x t ∂productVolume m) = Rays.localRayIntegral m k x) :
    contourIntegral m 1 x = connectorIntegral m x +
      ∑ k ∈ Finset.range (2*m+1), ((2*m).choose k:ℂ)*Rays.localRayIntegral m k x := by
  rw [contourIntegral_one_eq_connector_add_cornerCells hm]
  congr 1
  apply sum_cornerCells_eq_choose_sum
  intro c hc
  let k := (rightLabels c).card
  have hk : k ≤ 2*m := by
    unfold k
    simpa only [Fintype.card_fin] using Finset.card_le_univ (rightLabels c)
  rw [← hcell k hk]
  apply integral_rectangleCellBox_eq_of_rightLabels_card m 1 x hc
    (canonicalCornerCell_isCornerCell m k hk)
  rw [rightLabels_canonicalCornerCell_card]

private theorem realPart_scaled_rays {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    x^(2*m)*(∑ k ∈ Finset.range (2*m+1),
        ((2*m).choose k:ℂ)*Rays.localRayIntegral m k x).re =
      rotatedEndpointSum m 1 x := by
  rw [rotatedEndpointSum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ 2*m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [Rays.localRayIntegral_eq hm hk' hx]
  have hre (z : ℂ) (r : ℝ) : (z*(r:ℂ)).re = z.re*r := by simp [Complex.mul_re]
  simp only [← Complex.ofReal_natCast, Complex.re_ofReal_mul, hre]
  have hp : x^(2*m) * x^(-rawExponent m k) = x^(-decayExponent m k) := by
    rw [← Real.rpow_natCast x (2*m), ← Real.rpow_add hx]
    congr 1
    simp only [decayExponent]
    push_cast
    ring
  calc
    _ = ((2*m).choose k:ℝ) *
        (cornerPhase m k x * rotatedRayIntegral (l := 2*m-k) (k := k)
          (1/(m:ℝ)) (2/(m:ℝ)) 1 x).re * (x^(2*m)*x^(-rawExponent m k)) := by ring
    _ = _ := by rw [hp, mul_assoc]

/-- The actual connector estimate turns the real/rectangular integral
identity into the published leading corner decomposition. -/
theorem hasRotatedCornerDecomposition_of_integral
    (hContour : ∀ m : ℕ, 4 ≤ m → ∀ x : ℝ, 0 < x →
      (normalization m:ℂ)*centeredFourier m x = connectorIntegral m x +
        ∑ k ∈ Finset.range (2*m+1), ((2*m).choose k:ℂ)*Rays.localRayIntegral m k x) :
    HasRotatedCornerDecomposition := by
  intro m hm
  have hm' : 0 < m := by omega
  refine ⟨1,zero_lt_one,?_⟩
  have h := (connectorIntegral_profile_re_isLittleO hm').const_mul_left
    (profileCoefficient m / normalization m)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have he := congrArg Complex.re (hContour m hm x hx)
  simp only [Complex.re_ofReal_mul, Complex.add_re] at he
  have hZ := (normalization_pos hm').ne'
  have hProfile :
      evenProfile m x = (profileCoefficient m/normalization m) *
        ((x^(2*m))*(connectorIntegral m x).re + rotatedEndpointSum m 1 x) := by
    rw [evenProfile, ← realPart_scaled_rays hm' hx, ← mul_add, ← he]
    field_simp
  rw [hProfile]
  ring

end SineBetaBKT.Selberg.Contour
