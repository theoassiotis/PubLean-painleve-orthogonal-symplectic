module

public import SymplecticOrthogonal.JacobiPowerSumAssembly
import InverseWishart.ReciprocalDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The eigenangle change of variables used in Proposition 3.1. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The Jacobi coordinate corresponding to an eigenangle. -/
def eigenangleToJacobi (θ : ℝ) : ℝ := (1 - Real.cos θ) / 2

theorem measurable_eigenangleToJacobi : Measurable eigenangleToJacobi :=
  (measurable_const.sub Real.continuous_cos.measurable).div_const 2

theorem strictMonoOn_eigenangleToJacobi : StrictMonoOn eigenangleToJacobi (Icc 0 Real.pi) := by
  intro θ hθ η hη hlt
  have hcos := Real.strictAntiOn_cos hθ hη hlt
  dsimp [eigenangleToJacobi]
  linarith

theorem mapsTo_eigenangleToJacobi : MapsTo eigenangleToJacobi (Ioo 0 Real.pi) (Ioo 0 1) := by
  intro θ hθ
  have h₀ := strictMonoOn_eigenangleToJacobi (left_mem_Icc.mpr Real.pi_pos.le) (Ioo_subset_Icc_self hθ) hθ.1
  have h₁ := strictMonoOn_eigenangleToJacobi (Ioo_subset_Icc_self hθ) (right_mem_Icc.mpr Real.pi_pos.le) hθ.2
  norm_num [eigenangleToJacobi, Real.cos_pi] at h₀ h₁
  change 0 < (1 - Real.cos θ) / 2 ∧ (1 - Real.cos θ) / 2 < 1
  exact ⟨by linarith only [h₀], by linarith only [h₁]⟩

theorem image_eigenangleToJacobi : eigenangleToJacobi '' Ioo 0 Real.pi = Ioo 0 1 := by
  refine Subset.antisymm mapsTo_eigenangleToJacobi.image_subset ?_
  intro x hx
  have hl : -1 < 1 - 2 * x := by linarith [hx.2]
  have hr : 1 - 2 * x < 1 := by linarith [hx.1]
  refine ⟨Real.arccos (1 - 2 * x), ⟨Real.arccos_pos.mpr hr, Real.arccos_lt_pi.mpr hl⟩, ?_⟩
  unfold eigenangleToJacobi
  rw [Real.cos_arccos hl.le hr.le]
  ring

theorem hasDerivAt_eigenangleToJacobi (θ : ℝ) :
    HasDerivAt eigenangleToJacobi (Real.sin θ / 2) θ := by
  unfold eigenangleToJacobi
  simpa using ((Real.hasDerivAt_cos θ).const_sub (1 : ℝ)).div_const (2 : ℝ)

theorem sin_sq_eq_eigenangleToJacobi (θ : ℝ) :
    Real.sin θ ^ (2 : ℕ) = 4 * eigenangleToJacobi θ * (1 - eigenangleToJacobi θ) := by
  unfold eigenangleToJacobi
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem eigenangleToJacobi_derivative_eq_rpow {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    Real.sin θ / 2 = (eigenangleToJacobi θ) ^ (1 / 2 : ℝ) *
      (1 - eigenangleToJacobi θ) ^ (1 / 2 : ℝ) := by
  let x := eigenangleToJacobi θ
  have hx : x ∈ Ioo 0 (1 : ℝ) := mapsTo_eigenangleToJacobi hθ
  have hS : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  change Real.sin θ / 2 = x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ)
  have hsq : (Real.sin θ / 2) ^ 2 = x * (1 - x) := by
    nlinarith only [sin_sq_eq_eigenangleToJacobi θ]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hx.1.le, ← hsq,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (div_nonneg hS.le (by norm_num))]

/-- Pullback of a Jacobi integral by the eigenangle coordinate, with its
positive Jacobian. -/
theorem lintegral_eigenangleToJacobi (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo 0 1, f x) = ∫⁻ θ in Ioo 0 Real.pi,
      ENNReal.ofReal (Real.sin θ / 2) * f (eigenangleToJacobi θ) := by
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ (_ : θ ∈ Ioo 0 Real.pi) => (hasDerivAt_eigenangleToJacobi θ).hasDerivWithinAt)
    (strictMonoOn_eigenangleToJacobi.mono Ioo_subset_Icc_self).injOn f
  rw [image_eigenangleToJacobi] at hjac
  rw [hjac]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  rw [abs_of_nonneg (div_nonneg (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le (by norm_num))]

/-- The tilted symplectic angular weight equals the Jacobi weight with
parameters `(s + 1/2, 1/2)` times the Jacobian and the exact constant. -/
theorem usp_eigenangle_weight_eq (s : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    (4 * eigenangleToJacobi θ) ^ s * Real.sin θ ^ (2 : ℕ) =
      (4 * (4 : ℝ) ^ s) * jacobiWeight (s + 1 / 2) (1 / 2) (eigenangleToJacobi θ) *
        (Real.sin θ / 2) := by
  let x := eigenangleToJacobi θ
  have hx : x ∈ Ioo 0 (1 : ℝ) := mapsTo_eigenangleToJacobi hθ
  have hJ := eigenangleToJacobi_derivative_eq_rpow hθ
  have hw : jacobiWeight (s + 1 / 2) (1 / 2) x = x ^ s * (Real.sin θ / 2) := by
    change x ^ (s + 1 / 2) * (1 - x) ^ (1 / 2 : ℝ) = _
    rw [Real.rpow_add hx.1, mul_assoc, ← hJ]
  change (4 * x) ^ s * Real.sin θ ^ (2 : ℕ) =
    (4 * (4 : ℝ) ^ s) * jacobiWeight (s + 1 / 2) (1 / 2) x * (Real.sin θ / 2)
  rw [Real.mul_rpow (by norm_num) hx.1.le, hw]
  ring

/-- The tilted orthogonal angular weight equals the Jacobi weight with
parameters `(s - 1/2, -1/2)` times the Jacobian and the exact constant. -/
theorem so_eigenangle_weight_eq (s : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    (4 * eigenangleToJacobi θ) ^ s =
      (4 : ℝ) ^ s * jacobiWeight (s - 1 / 2) (-1 / 2) (eigenangleToJacobi θ) *
        (Real.sin θ / 2) := by
  let x := eigenangleToJacobi θ
  have hx : x ∈ Ioo 0 (1 : ℝ) := mapsTo_eigenangleToJacobi hθ
  have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
  have hJ := eigenangleToJacobi_derivative_eq_rpow hθ
  change Real.sin θ / 2 = x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 / 2 : ℝ) at hJ
  have hw : jacobiWeight (s - 1 / 2) (-1 / 2) x =
      x ^ s * ((x ^ (1 / 2 : ℝ))⁻¹ * ((1 - x) ^ (1 / 2 : ℝ))⁻¹) := by
    change x ^ (s - 1 / 2) * (1 - x) ^ (-1 / 2 : ℝ) = _
    rw [sub_eq_add_neg, Real.rpow_add hx.1,
      show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hx.1.le, Real.rpow_neg hx₁.le, mul_assoc]
  change (4 * x) ^ s = (4 : ℝ) ^ s * jacobiWeight (s - 1 / 2) (-1 / 2) x * (Real.sin θ / 2)
  rw [Real.mul_rpow (by norm_num) hx.1.le, hw, hJ]
  have hxn := (Real.rpow_pos_of_pos hx.1 (1 / 2)).ne'
  field_simp [hxn, (Real.rpow_pos_of_pos hx₁ (1 / 2)).ne']

private theorem lintegral_eigenangle_weight_change (c a b : ℝ) (hc : 0 ≤ c)
    (w : ℝ → ℝ) (f : ℝ → ℝ≥0∞)
    (h : ∀ θ ∈ Ioo 0 Real.pi, w θ = c * jacobiWeight a b (eigenangleToJacobi θ) * (Real.sin θ / 2)) :
    (∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (w θ) * f (eigenangleToJacobi θ)) =
      ENNReal.ofReal c * ∫⁻ x in Ioo 0 1, ENNReal.ofReal (jacobiWeight a b x) * f x := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_eigenangleToJacobi]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  have hx := mapsTo_eigenangleToJacobi hθ
  have hw : 0 ≤ jacobiWeight a b (eigenangleToJacobi θ) :=
    mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  dsimp only
  rw [h θ hθ, ENNReal.ofReal_mul (mul_nonneg hc hw), ENNReal.ofReal_mul hc]
  ac_rfl

/-- Scalar change of variables for the tilted symplectic eigenangle density. -/
theorem lintegral_usp_eigenangle_change (s : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal ((4 * eigenangleToJacobi θ) ^ s * Real.sin θ ^ (2 : ℕ)) *
      f (eigenangleToJacobi θ)) = ENNReal.ofReal (4 * (4 : ℝ) ^ s) *
        ∫⁻ x in Ioo 0 1, ENNReal.ofReal (jacobiWeight (s + 1 / 2) (1 / 2) x) * f x :=
  lintegral_eigenangle_weight_change _ _ _ (by positivity) _ _ fun _ hθ => usp_eigenangle_weight_eq s hθ

/-- Scalar change of variables for the tilted orthogonal eigenangle density. -/
theorem lintegral_so_eigenangle_change (s : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal ((4 * eigenangleToJacobi θ) ^ s) * f (eigenangleToJacobi θ)) =
      ENNReal.ofReal ((4 : ℝ) ^ s) *
        ∫⁻ x in Ioo 0 1, ENNReal.ofReal (jacobiWeight (s - 1 / 2) (-1 / 2) x) * f x :=
  lintegral_eigenangle_weight_change _ _ _ (by positivity) _ _ fun _ hθ => so_eigenangle_weight_eq s hθ

/-- The ordered angular chamber, with Lebesgue-null endpoints omitted. -/
def eigenangleChamber (N : ℕ) : Set (Fin N → ℝ) :=
  {θ | Monotone θ ∧ ∀ i, θ i ∈ Ioo 0 Real.pi}

theorem measurableSet_eigenangleChamber (N : ℕ) : MeasurableSet (eigenangleChamber N) := by
  change MeasurableSet ({θ : Fin N → ℝ | Monotone θ} ∩ {θ | ∀ i, θ i ∈ Ioo 0 Real.pi})
  refine isClosed_monotone.measurableSet.inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (measurable_pi_apply i)

/-- The coordinatewise conversion of an ordered row of angles. -/
def eigenangleCoordinates {N : ℕ} (θ : Fin N → ℝ) : Fin N → ℝ :=
  fun i => eigenangleToJacobi (θ i)

theorem measurable_eigenangleCoordinates (N : ℕ) : Measurable (@eigenangleCoordinates N) := by
  exact Measurable.of_eval fun i => measurable_eigenangleToJacobi.comp (measurable_pi_apply i)

private theorem eigenangleToJacobi_le_iff {θ η : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hη : η ∈ Ioo 0 Real.pi) :
    eigenangleToJacobi θ ≤ eigenangleToJacobi η ↔ θ ≤ η :=
  strictMonoOn_eigenangleToJacobi.le_iff_le (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hη)

theorem image_eigenangleCoordinates (N : ℕ) :
    eigenangleCoordinates '' eigenangleChamber N = jacobiChamber N := by
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨fun i j hij => (eigenangleToJacobi_le_iff (hθ.2 i) (hθ.2 j)).mpr (hθ.1 hij),
      fun i => mapsTo_eigenangleToJacobi (hθ.2 i)⟩
  · intro hx
    have hpoint (i : Fin N) : x i ∈ eigenangleToJacobi '' Ioo 0 Real.pi := image_eigenangleToJacobi ▸ hx.2 i
    choose θ hθ hmap using hpoint
    refine ⟨θ, ⟨?_, hθ⟩, funext hmap⟩
    intro i j hij
    exact (eigenangleToJacobi_le_iff (hθ i) (hθ j)).mp (by rw [hmap i, hmap j]; exact hx.1 hij)

theorem injOn_eigenangleCoordinates (N : ℕ) : InjOn eigenangleCoordinates (eigenangleChamber N) := by
  intro θ hθ η hη heq
  funext i
  exact strictMonoOn_eigenangleToJacobi.injOn (Ioo_subset_Icc_self (hθ.2 i))
    (Ioo_subset_Icc_self (hη.2 i)) (congrFun heq i)

private def eigenangleCoordinatesDerivative {N : ℕ} (θ : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (Matrix.toLin' (Matrix.diagonal fun i => Real.sin (θ i) / 2)).toContinuousLinearMap

private theorem hasFDerivAt_eigenangleCoordinates {N : ℕ} (θ : Fin N → ℝ) :
    HasFDerivAt eigenangleCoordinates (eigenangleCoordinatesDerivative θ) θ := by
  let deriv (i : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ :=
    (Real.sin (θ i) / 2) • ContinuousLinearMap.proj (R := ℝ) i
  have hd : HasFDerivAt eigenangleCoordinates (ContinuousLinearMap.pi deriv) θ := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact (hasDerivAt_eigenangleToJacobi (θ i)).comp_hasFDerivAt θ (hasFDerivAt_apply i θ)
  apply hd.congr_fderiv
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.toMatrix'.injective
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp [eigenangleCoordinatesDerivative, deriv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply, Matrix.diagonal_apply, eq_comm]

private theorem abs_det_eigenangleCoordinatesDerivative {N : ℕ} {θ : Fin N → ℝ}
    (hθ : θ ∈ eigenangleChamber N) :
    |(eigenangleCoordinatesDerivative θ).det| = ∏ i, Real.sin (θ i) / 2 := by
  unfold eigenangleCoordinatesDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', Matrix.det_diagonal]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ =>
    div_nonneg (Real.sin_pos_of_pos_of_lt_pi (hθ.2 i).1 (hθ.2 i).2).le (by norm_num))

/-- The ordered eigenangle chamber transforms to the ordered Jacobi chamber
with the product of the scalar Jacobians. -/
theorem lintegral_eigenangleCoordinates (N : ℕ) (f : (Fin N → ℝ) → ℝ≥0∞) :
    (∫⁻ x in jacobiChamber N, f x) = ∫⁻ θ in eigenangleChamber N,
      ENNReal.ofReal (∏ i, Real.sin (θ i) / 2) * f (eigenangleCoordinates θ) := by
  have hderiv (θ : Fin N → ℝ) (_ : θ ∈ eigenangleChamber N) :
      HasFDerivWithinAt eigenangleCoordinates (eigenangleCoordinatesDerivative θ) (eigenangleChamber N) θ :=
    (hasFDerivAt_eigenangleCoordinates θ).hasFDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin N → ℝ))) (measurableSet_eigenangleChamber N) hderiv
    (injOn_eigenangleCoordinates N) f
  rw [image_eigenangleCoordinates] at h
  rw [h]
  apply setLIntegral_congr_fun (measurableSet_eigenangleChamber N)
  intro θ hθ
  dsimp only
  rw [abs_det_eigenangleCoordinatesDerivative hθ]

/-- Each squared cosine gap contributes a factor `4` to the angular density. -/
theorem vandermonde_cos_sq_eq {N : ℕ} (θ : Fin N → ℝ) :
    InverseWishart.vandermonde (fun i => Real.cos (θ i)) ^ 2 =
      (4 : ℝ) ^ (N.choose 2) * InverseWishart.vandermonde (eigenangleCoordinates θ) ^ 2 := by
  have hc (p : Fin N × Fin N) :
      Real.cos (θ p.1) - Real.cos (θ p.2) =
        (-2 : ℝ) * (eigenangleCoordinates θ p.1 - eigenangleCoordinates θ p.2) := by
    simp only [eigenangleCoordinates, eigenangleToJacobi]
    ring
  have hcard : (InverseWishart.indexPairs N).card = N.choose 2 := by
    simpa [InverseWishart.indexPairs] using Fintype.card_product_filter_lt (α := Fin N)
  simp only [InverseWishart.vandermonde, hc, Finset.prod_mul_distrib, Finset.prod_const,
    hcard, mul_pow]
  rw [← pow_mul, Nat.mul_comm (N.choose 2) 2, pow_mul]
  norm_num

/-- Squared cosine Vandermonde with a scalar weight for each eigenangle. -/
def realEigenangleDensity (N : ℕ) (w : ℝ → ℝ) (θ : Fin N → ℝ) : ℝ :=
  InverseWishart.vandermonde (fun i => Real.cos (θ i)) ^ 2 * ∏ i, w (θ i)

theorem measurable_realEigenangleDensity (N : ℕ) {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (realEigenangleDensity N w) := by
  have hv : Measurable (fun θ : Fin N → ℝ => InverseWishart.vandermonde (fun i => Real.cos (θ i))) := by
    unfold InverseWishart.vandermonde
    fun_prop
  exact (hv.pow_const 2).mul (Finset.measurable_prod _ fun i _ => hw.comp (measurable_pi_apply i))

private theorem eigenangleDensity_eq (N : ℕ) (c a b : ℝ) (w : ℝ → ℝ)
    (h : ∀ θ ∈ Ioo 0 Real.pi, w θ = c * jacobiWeight a b (eigenangleToJacobi θ) * (Real.sin θ / 2))
    {θ : Fin N → ℝ} (hθ : θ ∈ eigenangleChamber N) :
    realEigenangleDensity N w θ =
      ((4 : ℝ) ^ (N.choose 2) * c ^ N) * realJacobiDensity N a b (eigenangleCoordinates θ) *
        ∏ i, Real.sin (θ i) / 2 := by
  unfold realEigenangleDensity realJacobiDensity
  rw [vandermonde_cos_sq_eq]
  have hp : (∏ i, w (θ i)) = ∏ i, c * jacobiWeight a b (eigenangleCoordinates θ i) *
      (Real.sin (θ i) / 2) := Finset.prod_congr rfl fun i _ => h _ (hθ.2 i)
  rw [hp, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- Change of variables for the angular density, keeping its unnormalized
constant explicit. -/
theorem lintegral_eigenangleDensity_change (N : ℕ) (c a b : ℝ) (hc : 0 ≤ c)
    (w : ℝ → ℝ) (f : (Fin N → ℝ) → ℝ≥0∞)
    (h : ∀ θ ∈ Ioo 0 Real.pi, w θ = c * jacobiWeight a b (eigenangleToJacobi θ) * (Real.sin θ / 2)) :
    (∫⁻ θ in eigenangleChamber N, ENNReal.ofReal (realEigenangleDensity N w θ) * f (eigenangleCoordinates θ)) =
      ENNReal.ofReal ((4 : ℝ) ^ (N.choose 2) * c ^ N) *
        ∫⁻ x in jacobiChamber N, ENNReal.ofReal (realJacobiDensity N a b x) * f x := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_eigenangleCoordinates]
  apply setLIntegral_congr_fun (measurableSet_eigenangleChamber N)
  intro θ hθ
  have hx : ∀ i, eigenangleCoordinates θ i ∈ Ioo (0 : ℝ) 1 :=
    fun i => mapsTo_eigenangleToJacobi (hθ.2 i)
  have hD : 0 ≤ realJacobiDensity N a b (eigenangleCoordinates θ) := by
    unfold realJacobiDensity jacobiWeight
    apply mul_nonneg (sq_nonneg _)
    exact Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hx i).1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr (hx i).2.le) _)
  have hC : 0 ≤ (4 : ℝ) ^ (N.choose 2) * c ^ N := mul_nonneg (by positivity) (pow_nonneg hc _)
  dsimp only
  rw [eigenangleDensity_eq N c a b w h hθ, ENNReal.ofReal_mul (mul_nonneg hC hD), ENNReal.ofReal_mul hC]
  ac_rfl

/-- Normalized weighted angular law on the ordered chamber. -/
def eigenangleLaw (N : ℕ) (w : ℝ → ℝ) : Measure (Fin N → ℝ) :=
  InverseWishart.normalize ((volume.restrict (eigenangleChamber N)).withDensity fun θ =>
    ENNReal.ofReal (realEigenangleDensity N w θ))

/-- Normalization cancels the angular-to-Jacobi density factor. -/
theorem map_eigenangleLaw_eq_jacobiLaw (N : ℕ) (c a b : ℝ) (hc : 0 < c)
    (w : ℝ → ℝ) (hw : Measurable w)
    (h : ∀ θ ∈ Ioo 0 Real.pi, w θ = c * jacobiWeight a b (eigenangleToJacobi θ) * (Real.sin θ / 2)) :
    (eigenangleLaw N w).map eigenangleCoordinates = jacobiLaw N a b := by
  let μ := (volume.restrict (eigenangleChamber N)).withDensity fun θ =>
    ENNReal.ofReal (realEigenangleDensity N w θ)
  let ν := (volume.restrict (jacobiChamber N)).withDensity fun x =>
    ENNReal.ofReal (realJacobiDensity N a b x)
  let C := ENNReal.ofReal ((4 : ℝ) ^ (N.choose 2) * c ^ N)
  have hmeas := measurable_eigenangleCoordinates N
  have hmap : μ.map eigenangleCoordinates = C • ν := by
    apply Measure.ext_of_lintegral
    intro f hf
    have hfm : Measurable (fun θ => f (eigenangleCoordinates θ)) := hf.comp hmeas
    dsimp only [μ, ν, C]
    rw [lintegral_map hf hmeas,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_realEigenangleDensity N hw).ennreal_ofReal hfm,
      lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_realJacobiDensity N a b).ennreal_ofReal hf]
    simpa only [Pi.mul_apply, smul_eq_mul] using lintegral_eigenangleDensity_change N c a b hc.le w f h
  change (InverseWishart.normalize μ).map eigenangleCoordinates = InverseWishart.normalize ν
  have hC : C ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (pow_pos hc _))).ne'
  rw [InverseWishart.normalize_map _ hmeas, hmap, InverseWishart.normalize_smul _ hC ENNReal.ofReal_ne_top]

/-- Tilted symplectic angular measure becomes Jacobi with parameters
`(s + 1/2, 1/2)` after the ordered coordinate substitution. -/
theorem map_usp_eigenangleLaw_eq_jacobiLaw (N : ℕ) (s : ℝ) :
    (eigenangleLaw N (fun θ => (4 * eigenangleToJacobi θ) ^ s * Real.sin θ ^ (2 : ℕ))).map
      eigenangleCoordinates = jacobiLaw N (s + 1 / 2) (1 / 2) := by
  apply map_eigenangleLaw_eq_jacobiLaw N (4 * (4 : ℝ) ^ s) _ _ (by positivity)
  · exact ((measurable_eigenangleToJacobi.const_mul 4).pow_const s).mul
      (Real.continuous_sin.measurable.pow_const (2 : ℕ))
  · exact fun _ hθ => usp_eigenangle_weight_eq s hθ

/-- Tilted even orthogonal angular measure becomes Jacobi with parameters
`(s - 1/2, -1/2)` after the ordered coordinate substitution. -/
theorem map_so_eigenangleLaw_eq_jacobiLaw (N : ℕ) (s : ℝ) :
    (eigenangleLaw N (fun θ => (4 * eigenangleToJacobi θ) ^ s)).map eigenangleCoordinates =
      jacobiLaw N (s - 1 / 2) (-1 / 2) := by
  apply map_eigenangleLaw_eq_jacobiLaw N ((4 : ℝ) ^ s) _ _ (by positivity)
  · exact (measurable_eigenangleToJacobi.const_mul 4).pow_const s
  · exact fun _ hθ => so_eigenangle_weight_eq s hθ

end SymplecticOrthogonal
