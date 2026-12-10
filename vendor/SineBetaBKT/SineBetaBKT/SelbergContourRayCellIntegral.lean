module
public import SineBetaBKT.SelbergContourRayCellFactor
/-! Canonical cell-to-ray integral transport, with all affine Jacobians and
right-coordinate reflections checked. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Selberg.Contour
open Corners

def openRayBox (l k : ℕ) : Set (RayCoordinates l k) :=
  (Set.univ.pi (fun _ => Ioo (0:ℝ) 1)) ×ˢ (Set.univ.pi (fun _ => Ioo (0:ℝ) 1))

theorem mem_openRayBox {l k : ℕ} (v : RayCoordinates l k) :
    v ∈ openRayBox l k ↔ (∀ i, v.1 i ∈ Ioo (0:ℝ) 1) ∧ (∀ j, v.2 j ∈ Ioo (0:ℝ) 1) := by
  simp [openRayBox]

theorem measurableSet_openRayBox (l k : ℕ) : MeasurableSet (openRayBox l k) :=
  (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet.prod
    (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet

theorem rayToUnit_mem_cube_iff (m k : ℕ) (hk : k ≤ 2*m) (v : RayCoordinates (2*m-k) k) :
    rayToUnit m k hk v ∈ openUnitCube m ↔ v ∈ openRayBox (2*m-k) k := by
  rw [mem_openUnitCube,mem_openRayBox]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      have hi := h (cornerLeftIndex m k hk i)
      rw [rayToUnit_left] at hi
      exact ⟨hi.1,hi.2⟩
    · intro j
      have hj := h (cornerRightIndex m k hk j)
      rw [rayToUnit_right] at hj
      exact ⟨by linarith [hj.2],by linarith [hj.1]⟩
  · rintro ⟨hl,hr⟩ j
    obtain ⟨s,rfl⟩ := (cornerIndex m k hk).surjective j
    cases s with
    | inl i =>
      rw [cornerIndex_inl,rayToUnit_left]
      exact ⟨(hl i).1,(hl i).2⟩
    | inr j =>
      rw [cornerIndex_inr,rayToUnit_right]
      exact ⟨by linarith [(hr j).2],by linarith [(hr j).1]⟩

/-- The faces at height one are Lebesgue-null even when one cluster is empty. -/
theorem openRayBox_ae_eq_positive (l k : ℕ) :
    openRayBox l k =ᵐ[Rays.rayVolume l k] Rays.positiveRayBox l k := by
  let (n : ℕ) : SigmaFinite (laguerreProductVolume n) := by unfold laguerreProductVolume;infer_instance
  have hl : ∀ᵐ y ∂laguerreProductVolume l, ∀ i, y i ≠ 1 := by
    rw [ae_all_iff]
    intro i
    exact Measure.ae_eval_ne (fun _ : Fin l => (volume : Measure ℝ)) i 1
  have hr : ∀ᵐ v ∂laguerreProductVolume k, ∀ j, v j ≠ 1 := by
    rw [ae_all_iff]
    intro j
    exact Measure.ae_eval_ne (fun _ : Fin k => (volume : Measure ℝ)) j 1
  have hboth : ∀ᵐ v ∂Rays.rayVolume l k, (∀ i, v.1 i ≠ 1) ∧ (∀ j, v.2 j ≠ 1) := by
    unfold Rays.rayVolume
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    exact hl.mono fun y hy => hr.mono fun v hv => ⟨hy,hv⟩
  filter_upwards [hboth] with v hv
  apply propext
  simp only [openRayBox,Rays.positiveRayBox,Set.mem_prod,Set.mem_univ_pi,Set.mem_Ioo,Set.mem_Ioc]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨fun i => ⟨(hl i).1,(hl i).2.le⟩,fun j => ⟨(hr j).1,(hr j).2.le⟩⟩
  · rintro ⟨hl,hr⟩
    exact ⟨fun i => ⟨(hl i).1,lt_of_le_of_ne (hl i).2 (hv.1 i)⟩,
      fun j => ⟨(hr j).1,lt_of_le_of_ne (hr j).2 (hv.2 j)⟩⟩

/-- The canonical all-endpoint cell has exactly the concrete local ray
integral, before invoking its power scaling. -/
theorem integral_canonicalCornerCell_eq (m k : ℕ) (hk : k ≤ 2*m) (x : ℝ) :
    (∫ t in rectangleCellBox m (canonicalCornerCell m k hk),
      contourIntegrand m 1 x t ∂productVolume m) = Rays.localRayIntegral m k x := by
  rw [integral_rectangleCell_eq_scaled]
  have hchange := (rayToUnit_measurePreserving m k hk).integral_comp
    (rayToUnit m k hk).measurableEmbedding
    ((openUnitCube m).indicator (fun u => contourIntegrand m 1 x
      (rectangleCellParameter m (canonicalCornerCell m k hk) u)))
  rw [integral_indicator (isOpen_openUnitCube m).measurableSet] at hchange
  have hi (v : RayCoordinates (2*m-k) k) :
      (openUnitCube m).indicator (fun u => contourIntegrand m 1 x
        (rectangleCellParameter m (canonicalCornerCell m k hk) u)) (rayToUnit m k hk v) =
      (3:ℂ)^(2*m)*(openRayBox (2*m-k) k).indicator (Rays.rectangleRayPrimitive m x) v := by
    by_cases hv : v ∈ openRayBox (2*m-k) k
    · rw [indicator_of_mem ((rayToUnit_mem_cube_iff m k hk v).2 hv),indicator_of_mem hv]
      exact canonicalRayParameter_integrand hk x v ((mem_openRayBox v).1 hv).1 ((mem_openRayBox v).1 hv).2
    · rw [indicator_of_notMem (fun h => hv ((rayToUnit_mem_cube_iff m k hk v).1 h)),indicator_of_notMem hv,mul_zero]
  simp_rw [hi] at hchange
  rw [integral_const_mul,integral_indicator (measurableSet_openRayBox _ _),
    setIntegral_congr_set (openRayBox_ae_eq_positive (2*m-k) k),← Rays.localRayIntegral_eq_box] at hchange
  rw [← hchange]
  change (((3:ℝ)^(2*m))⁻¹:ℝ) • ((3:ℂ)^(2*m)*Rays.localRayIntegral m k x) = _
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_ofNat]
  field_simp

/-- The canonical cell in the exact scaled endpoint notation. -/
theorem integral_canonicalCornerCell_rotated {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2*m) {x : ℝ} (hx : 0 < x) :
    (∫ t in rectangleCellBox m (canonicalCornerCell m k hk), contourIntegrand m 1 x t ∂productVolume m) =
      cornerPhase m k x*rotatedRayIntegral (l := 2*m-k) (k := k) (1/(m:ℝ)) (2/(m:ℝ)) 1 x*
        ((x^(-rawExponent m (k:ℤ)):ℝ):ℂ) := by
  rw [integral_canonicalCornerCell_eq,Rays.localRayIntegral_eq hm hk hx]

theorem integral_canonicalCornerCell_profile {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2*m) {x : ℝ} (hx : 0 < x) :
    ((x^(2*m):ℝ):ℂ)*(∫ t in rectangleCellBox m (canonicalCornerCell m k hk),
      contourIntegrand m 1 x t ∂productVolume m) =
      cornerPhase m k x*rotatedRayIntegral (l := 2*m-k) (k := k) (1/(m:ℝ)) (2/(m:ℝ)) 1 x*
        ((x^(-decayExponent m (k:ℤ)):ℝ):ℂ) := by
  rw [integral_canonicalCornerCell_eq,Rays.localRayIntegral_eq_box]
  exact Rays.positiveBoxIntegral_profile_eq hm hk hx

end SineBetaBKT.Selberg.Contour
