module

public import ExchangeableArrays.CauchyLaw
public import ExchangeableArrays.HaarDerivativeIdentities

/-! The finite derivative observables are affine in each label. Their mixed
absolute moments have the same per-label strict Cauchy budget as the determinant. -/

@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped BigOperators

namespace ExchangeableArrays

def rowBracketProduct {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∏ i, (1 + x i ^ 2) ^ (1 / 2 : ℝ)

private theorem one_le_rowBracketProduct {N : ℕ} (x : Fin N → ℝ) : 1 ≤ rowBracketProduct x :=
  one_le_prod₀ fun i _ => Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg (x i))) (by norm_num)

private theorem abs_prod_subset_le_bracket {N : ℕ} (x : Fin N → ℝ) (S : Finset (Fin N)) :
    |∏ i ∈ S, x i| ≤ rowBracketProduct x := by
  rw [Finset.abs_prod]
  have h (i : Fin N) : |x i| ≤ (1 + x i ^ 2) ^ (1 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using abs_rpow_le_one_add_sq_rpow (p := 1) (by norm_num) (x i)
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h i)).trans
    (prod_le_prod_of_subset_of_one_le₀ (subset_univ S) (fun _ _ => Real.rpow_nonneg (by positivity) _)
      (fun i _ _ => Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg (x i))) (by norm_num)))

theorem abs_characteristicXi_le_bracket (N n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin N → ℝ,
      |characteristicXi N n x| ≤ C * rowBracketProduct x := by
  let C := ∑ l ∈ range (n + 1), |characteristicCoefficient N n l| * (N.choose l : ℝ)
  refine ⟨C, sum_nonneg (fun _ _ => by positivity), fun x => ?_⟩
  unfold characteristicXi
  calc
    _ ≤ ∑ l ∈ range (n + 1), |characteristicCoefficient N n l *
        ∑ S ∈ (univ : Finset (Fin N)).powersetCard l, ∏ i ∈ S, x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ range (n + 1),
        |characteristicCoefficient N n l| * ((N.choose l : ℝ) * rowBracketProduct x) := by
      refine sum_le_sum fun l _ => ?_
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ∑ S ∈ (univ : Finset (Fin N)).powersetCard l, |∏ i ∈ S, x i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _S ∈ (univ : Finset (Fin N)).powersetCard l, rowBracketProduct x :=
          sum_le_sum (fun S _ => abs_prod_subset_le_bracket x S)
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by unfold C; rw [sum_mul]; simp only [mul_assoc]

theorem norm_twistedCharacteristicXi_le_bracket (N n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin N → ℝ,
      ‖twistedCharacteristicXi N n x‖ ≤ C * rowBracketProduct x := by
  choose C hC hBound using abs_characteristicXi_le_bracket N
  let a (j : ℕ) := (-Complex.I) ^ j * (N : ℂ) ^ j * (n.choose j : ℂ)
  refine ⟨∑ j ∈ range (n + 1), ‖a j‖ * C (n - j), sum_nonneg (fun j _ =>
    mul_nonneg (norm_nonneg _) (hC _)), fun x => ?_⟩
  unfold twistedCharacteristicXi
  calc
    _ ≤ ∑ j ∈ range (n + 1), ‖a j * (characteristicXi N (n - j) x : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range (n + 1), ‖a j‖ * (C (n - j) * rowBracketProduct x) := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hBound _ _) (norm_nonneg _)
    _ = _ := by rw [sum_mul]; simp only [mul_assoc]

theorem integrable_prod_rpow_of_bracket_bound {ι : Type*} [Fintype ι]
    (N : ℕ) (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (r : ι → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hBudget : ∑ j, r j < 2 * s + 1) (f : ι → (Fin N → ℝ) → ℝ)
    (hf : ∀ j, Measurable (f j)) (hfn : ∀ j x, 0 ≤ f j x)
    (hBound : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, f j x ≤ C * rowBracketProduct x) :
    Integrable (fun x => ∏ j, f j x ^ r j) (CauchyMoments.generalizedCauchyEigenvalueMeasure s N hs) := by
  choose C hC hCbound using hBound
  rw [integrable_generalizedCauchyEigenvalueMeasure_iff]
  simp_rw [mul_comm (∏ j, f j _ ^ r j), ← smul_eq_mul]
  refine integrable_smul_cauchyDensityWeight_of_bound N hBudget _ ?_ (∏ j, C j ^ r j) ?_
  · exact (Finset.measurable_fun_prod _ fun j _ => (hf j).pow_const (r j)).aestronglyMeasurable
  · intro x
    have hB := zero_lt_one.trans_le (one_le_rowBracketProduct x)
    rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg (fun j _ => Real.rpow_nonneg (hfn j x) _))]
    calc
      _ ≤ ∏ j, (C j * rowBracketProduct x) ^ r j := prod_le_prod₀
        (fun j _ => Real.rpow_nonneg (hfn j x) _)
        (fun j _ => Real.rpow_le_rpow (hfn j x) (hCbound j x) (hr j))
      _ = (∏ j, C j ^ r j) * (rowBracketProduct x) ^ (∑ j, r j) := by
        simp_rw [Real.mul_rpow (hC _) hB.le, prod_mul_distrib, ← Real.rpow_sum_of_pos hB]
      _ = _ := by
        congr 1
        unfold rowBracketProduct
        rw [← Real.finsetProd_rpow _ _ (fun i _ => Real.rpow_nonneg (by positivity) _) _]
        refine prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        ring

end ExchangeableArrays
