module

public import ExchangeableArrays.CharacteristicMomentBounds
public import ExchangeableArrays.HaarCayleyDiagonal
public import ExchangeableArrays.HaarCayleyTransport
import Mathlib.Tactic.Ring

/-! The finite mixed-moment identities of Proposition 3.1. -/

@[expose] public section

noncomputable section
open CauchyMoments Finset MeasureTheory
open scoped BigOperators

namespace ExchangeableArrays

private theorem haarDerivativeFactor_eq {ι : Type*} [Fintype ι] (n : ι → ℕ) (h : ι → ℝ) :
    (∏ j, ((2 : ℝ)⁻¹ ^ n j) ^ (2 * h j)) = (2 : ℝ) ^ (-(2 * ∑ j, h j * (n j : ℝ))) := by
  rw [show -(2 * ∑ j, h j * (n j : ℝ)) = ∑ j, -((n j : ℝ) * (2 * h j)) by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring,
    Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine prod_congr rfl fun j _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem mixed_derivative_transport {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (n : ι → ℕ) (h : ι → ℝ) (hh : ∀ j, 0 ≤ h j) (hs : 0 < ∑ j, h j)
    (f : ι → (Fin N → ℝ) → ℝ) (hf : ∀ j, Measurable (f j)) (hfn : ∀ j x, 0 ≤ f j x)
    (hfB : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, f j x ≤ C * rowBracketProduct x)
    (g : ι → JointMoments.UnitaryMatrix N → ℝ) (hg : ∀ j, Measurable (g j))
    (hgn : ∀ j U, 0 ≤ g j U) (hgc : ∀ j V U, g j (V * U * star V) = g j U)
    (hdiag : ∀ j (x : Fin N → ℝ),
      g j (JointMoments.negativeTranslate (hermitianCayley (hermitianDiagonal x))) =
        (2 : ℝ)⁻¹ ^ n j * ‖Matrix.det (1 + (hermitianCayley (hermitianDiagonal x) :
          Matrix (Fin N) (Fin N) ℂ))‖ * f j (-x)) :
    let s := ∑ j, h j
    let hsc : (-1 / 2 : ℝ) < s := by linarith
    Integrable (fun U => ∏ j, g j U ^ (2 * h j)) (JointMoments.unitaryHaar N) ∧
    (∫ U, ∏ j, g j U ^ (2 * h j) ∂JointMoments.unitaryHaar N) =
      (2 : ℝ) ^ (-(2 * ∑ j, h j * (n j : ℝ))) * JointMoments.finiteGammaProduct N s *
        ∫ x, ∏ j, f j x ^ (2 * h j) ∂generalizedCauchyEigenvalueMeasure s N hsc := by
  intro s hsc
  let A := (2 : ℝ) ^ (-(2 * ∑ j, h j * (n j : ℝ)))
  let G (U : JointMoments.UnitaryMatrix N) := ∏ j, g j U ^ (2 * h j)
  let F (x : Fin N → ℝ) := ∏ j, f j x ^ (2 * h j)
  have hG : Measurable G := Finset.measurable_fun_prod _ fun j _ => (hg j).pow_const _
  have hGn (U : JointMoments.UnitaryMatrix N) : 0 ≤ G U :=
    prod_nonneg fun j _ => Real.rpow_nonneg (hgn j U) _
  have hGc (V U : JointMoments.UnitaryMatrix N) : G (V * U * star V) = G U := by
    unfold G
    simp only [hgc]
  have hFn (x : Fin N → ℝ) : 0 ≤ A * F x := by
    apply mul_nonneg (by unfold A; positivity)
    exact prod_nonneg fun j _ => Real.rpow_nonneg (hfn j x) _
  have hBudget : (∑ j, 2 * h j) < 2 * s + 1 := by rw [← mul_sum]; exact lt_add_one _
  have hInt := integrable_prod_rpow_of_bracket_bound N s hsc (fun j => 2 * h j)
    (fun j => mul_nonneg (by norm_num) (hh j)) hBudget f hf hfn hfB
  have hdiag' (x : Fin N → ℝ) :
      G (JointMoments.negativeTranslate (hermitianCayley (hermitianDiagonal x))) =
        ‖Matrix.det (1 + (hermitianCayley (hermitianDiagonal x) : Matrix (Fin N) (Fin N) ℂ))‖ ^
          (2 * s) * (A * F (-x)) := by
    let D := ‖Matrix.det (1 + (hermitianCayley (hermitianDiagonal x) : Matrix (Fin N) (Fin N) ℂ))‖
    have hD : 0 ≤ D := norm_nonneg _
    change G (JointMoments.negativeTranslate (hermitianCayley (hermitianDiagonal x))) = _
    unfold G F
    simp_rw [hdiag]
    change (∏ j, ((2 : ℝ)⁻¹ ^ n j * D * f j (-x)) ^ (2 * h j)) = _
    simp_rw [Real.mul_rpow (mul_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ n _) hD) (hfn _ _),
      Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ n _) hD, prod_mul_distrib]
    rw [← Real.rpow_sum_of_nonneg hD (fun j _ => mul_nonneg (by norm_num) (hh j)), ← mul_sum,
      haarDerivativeFactor_eq]
    change A * D ^ (2 * s) * _ = D ^ (2 * s) * (A * _)
    ac_rfl
  obtain ⟨hGI, hEq⟩ := integral_haar_eq_generalizedCauchy_of_diagonal hN (by linarith : -(1 / 2 : ℝ) < s)
    hsc G (fun x => A * F x) hG hGn hGc hFn (hInt.const_mul A) hdiag'
  refine ⟨hGI, ?_⟩
  rw [hEq, integral_const_mul]
  change JointMoments.finiteGammaProduct N s * (A * _) = A * JointMoments.finiteGammaProduct N s * _
  ring

theorem haar_real_mixed_derivative_moment {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (n : ι → ℕ) (h : ι → ℝ) (hh : ∀ j, 0 ≤ h j) (hs : 0 < ∑ j, h j) :
    let s := ∑ j, h j
    let hsc : (-1 / 2 : ℝ) < s := by linarith
    Integrable (fun U => ∏ j, |iteratedDeriv (n j) (JointMoments.unitaryModifiedCharacteristic U) 0| ^
      (2 * h j)) (JointMoments.unitaryHaar N) ∧
    (∫ U, ∏ j, |iteratedDeriv (n j) (JointMoments.unitaryModifiedCharacteristic U) 0| ^
      (2 * h j) ∂JointMoments.unitaryHaar N) =
      (2 : ℝ) ^ (-(2 * ∑ j, h j * (n j : ℝ))) * JointMoments.finiteGammaProduct N s *
        ∫ x, ∏ j, |characteristicXi N (n j) x| ^ (2 * h j) ∂generalizedCauchyEigenvalueMeasure s N hsc := by
  refine mixed_derivative_transport hN n h hh hs (fun j x => |characteristicXi N (n j) x|)
    ?_ (fun _ _ => abs_nonneg _) (fun j => abs_characteristicXi_le_bracket N (n j)) _
    (fun j => (continuous_abs_iteratedDeriv_unitaryModifiedCharacteristic_zero N (n j)).measurable)
    (fun _ _ => abs_nonneg _)
    (fun j V U => abs_iteratedDeriv_unitaryModifiedCharacteristic_conjugate V U (n j))
    (fun j x => (real_complex_derivative_diagonal_cayley x (n j)).1)
  intro j
  unfold characteristicXi
  fun_prop

theorem haar_complex_mixed_derivative_moment {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (n : ι → ℕ) (h : ι → ℝ) (hh : ∀ j, 0 ≤ h j) (hs : 0 < ∑ j, h j) :
    let s := ∑ j, h j
    let hsc : (-1 / 2 : ℝ) < s := by linarith
    Integrable (fun U => ∏ j, ‖iteratedDeriv (n j) (unitaryCharacteristic U) 0‖ ^ (2 * h j))
      (JointMoments.unitaryHaar N) ∧
    (∫ U, ∏ j, ‖iteratedDeriv (n j) (unitaryCharacteristic U) 0‖ ^ (2 * h j) ∂JointMoments.unitaryHaar N) =
      (2 : ℝ) ^ (-(2 * ∑ j, h j * (n j : ℝ))) * JointMoments.finiteGammaProduct N s *
        ∫ x, ∏ j, ‖twistedCharacteristicXi N (n j) x‖ ^ (2 * h j) ∂generalizedCauchyEigenvalueMeasure s N hsc := by
  refine mixed_derivative_transport hN n h hh hs (fun j x => ‖twistedCharacteristicXi N (n j) x‖)
    ?_ (fun _ _ => norm_nonneg _) (fun j => norm_twistedCharacteristicXi_le_bracket N (n j)) _
    (fun j => (continuous_norm_iteratedDeriv_unitaryCharacteristic_zero N (n j)).measurable)
    (fun _ _ => norm_nonneg _) (fun j V U => by rw [unitaryCharacteristic_conjugate])
    (fun j x => (real_complex_derivative_diagonal_cayley x (n j)).2)
  intro j
  unfold twistedCharacteristicXi characteristicXi
  fun_prop

/-- In rank zero both characteristic polynomials are constant one. -/
theorem integrable_haar_derivative_products_zero {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (h : ι → ℝ) :
    Integrable (fun U => ∏ j, |iteratedDeriv (n j) (JointMoments.unitaryModifiedCharacteristic U) 0| ^
      (2 * h j)) (JointMoments.unitaryHaar 0) ∧
    Integrable (fun U => ∏ j, ‖iteratedDeriv (n j) (unitaryCharacteristic U) 0‖ ^
      (2 * h j)) (JointMoments.unitaryHaar 0) := by
  have hz (U : JointMoments.UnitaryMatrix 0) :
      JointMoments.unitaryModifiedCharacteristic U = fun _ : ℝ => 1 := by
    funext t
    simp [JointMoments.unitaryModifiedCharacteristic, JointMoments.modifiedCharacteristic]
  have hv (U : JointMoments.UnitaryMatrix 0) : unitaryCharacteristic U = fun _ : ℝ => 1 := by
    funext t
    simp [unitaryCharacteristic]
  simp_rw [hz, hv]
  exact ⟨integrable_const _, integrable_const _⟩

end ExchangeableArrays
