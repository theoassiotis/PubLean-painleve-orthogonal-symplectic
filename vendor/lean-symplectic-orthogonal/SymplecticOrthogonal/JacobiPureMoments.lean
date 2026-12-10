module

public import SymplecticOrthogonal.EigenangleTilt
public import SymplecticOrthogonal.JacobiProjectionLaw

/-! The exact finite pure moment as a ratio of ordered Jacobi normalizers. -/

open MeasureTheory Set Finset
open scoped ENNReal

public noncomputable section

namespace SymplecticOrthogonal

theorem jacobiRawMeasure_univ_eq_normalization (N : ℕ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    jacobiRawMeasure N a b univ = ENNReal.ofReal (jacobiNormalization N a b) := by
  rw [jacobiRawMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[volume.restrict (jacobiChamber N)] realJacobiDensity N a b :=
    (ae_restrict_mem (measurableSet_jacobiChamber N)).mono (fun _ => realJacobiDensity_nonneg_of_mem)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_realJacobiDensity N ha hb) hnn,
    integral_realJacobiDensity_eq_normalization N ha hb]

private theorem rpow_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ j, 0 ≤ f j)
    (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (h a) (Finset.prod_nonneg fun i _ => h i), ih]

private theorem realJacobiDensity_mul_characteristicPower {N : ℕ} (a b s : ℝ)
    {x : Fin N → ℝ} (hx : x ∈ jacobiChamber N) :
    realJacobiDensity N a b x * jacobiCharacteristicPower s x =
      (4 : ℝ) ^ ((N : ℝ) * s) * realJacobiDensity N (a + s) b x := by
  have hpos (i : Fin N) : 0 < x i := (hx.2 i).1
  have hterm (i : Fin N) : jacobiWeight a b (x i) * (4 * x i) ^ s =
      (4 : ℝ) ^ s * jacobiWeight (a + s) b (x i) := by
    rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) (hpos i).le, jacobiWeight, jacobiWeight]
    change x i ^ a * (1 - x i) ^ b * ((4 : ℝ) ^ s * x i ^ s) =
      (4 : ℝ) ^ s * (x i ^ (a + s) * (1 - x i) ^ b)
    rw [Real.rpow_add (hpos i)]
    ring
  unfold realJacobiDensity jacobiCharacteristicPower
  rw [rpow_prod_nonneg univ _ (fun i => mul_nonneg (by norm_num) (hpos i).le), mul_assoc,
    ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (4 : ℝ)), mul_comm s]
  ring

/-- Tilting the finite Jacobi measure by the pure characteristic moment shifts
the left endpoint parameter. The ordered normalization is a product of monic norms. -/
theorem integral_jacobiCharacteristicPower_eq_normalization (N : ℕ) {a b s : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hs : -1 < a + s) :
    (∫ x, jacobiCharacteristicPower s x ∂jacobiLaw N a b) =
      (4 : ℝ) ^ ((N : ℝ) * s) * jacobiNormalization N (a + s) b / jacobiNormalization N a b := by
  rw [integral_jacobiLaw_eq_raw, jacobiRawMeasure_univ_eq_normalization N ha hb,
    ENNReal.toReal_ofReal (jacobiNormalization_pos N ha hb).le]
  have hEq :
      (fun x => realJacobiDensity N a b x * jacobiCharacteristicPower s x)
        =ᵐ[volume.restrict (jacobiChamber N)]
      fun x => (4 : ℝ) ^ ((N : ℝ) * s) * realJacobiDensity N (a + s) b x :=
    (ae_restrict_mem (measurableSet_jacobiChamber N)).mono
      (fun _ => realJacobiDensity_mul_characteristicPower a b s)
  rw [integral_congr_ae hEq, integral_const_mul, integral_realJacobiDensity_eq_normalization N hs hb]
  ring

/-- The finite symplectic torus pure moment with the exact Jacobi normalizer. -/
theorem integral_usp_torusCharacteristicPower_eq_normalization (N : ℕ) (s : ℝ)
    (hs : -1 < s + 1 / 2) :
    (∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ)
      ∂eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))) =
      (4 : ℝ) ^ ((N : ℝ) * s) *
        jacobiNormalization N (s + 1 / 2) (1 / 2) / jacobiNormalization N (1 / 2) (1 / 2) := by
  have hmap : (eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))).map eigenangleCoordinates =
      jacobiLaw N (1 / 2) (1 / 2) := by
    simpa only [Real.rpow_zero, one_mul, zero_add] using map_usp_eigenangleLaw_eq_jacobiLaw N 0
  rw [← integral_map (measurable_eigenangleCoordinates N).aemeasurable
    (measurable_jacobiCharacteristicPower N s).aestronglyMeasurable, hmap,
    integral_jacobiCharacteristicPower_eq_normalization N (by norm_num) (by norm_num) (by linarith)]
  rw [add_comm (1 / 2 : ℝ) s]

/-- The finite even orthogonal torus pure moment with the exact Jacobi normalizer. -/
theorem integral_so_torusCharacteristicPower_eq_normalization (N : ℕ) (s : ℝ)
    (hs : -1 < s - 1 / 2) :
    (∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ)
      ∂eigenangleLaw N (fun _ => 1)) =
      (4 : ℝ) ^ ((N : ℝ) * s) *
        jacobiNormalization N (s - 1 / 2) (-1 / 2) / jacobiNormalization N (-1 / 2) (-1 / 2) := by
  have hmap : (eigenangleLaw N (fun _ => 1)).map eigenangleCoordinates =
      jacobiLaw N (-1 / 2) (-1 / 2) := by
    simpa only [Real.rpow_zero, zero_sub, neg_div] using map_so_eigenangleLaw_eq_jacobiLaw N 0
  rw [← integral_map (measurable_eigenangleCoordinates N).aemeasurable
    (measurable_jacobiCharacteristicPower N s).aestronglyMeasurable, hmap,
    integral_jacobiCharacteristicPower_eq_normalization N (by norm_num) (by norm_num) (by linarith)]
  rw [show (-1 / 2 : ℝ) + s = s - 1 / 2 by ring]

end SymplecticOrthogonal
