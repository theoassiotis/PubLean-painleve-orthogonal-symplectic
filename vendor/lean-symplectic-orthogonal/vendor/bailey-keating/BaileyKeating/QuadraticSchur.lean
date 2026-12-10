import BaileyKeating.QuadraticAlternantDifference

/-! # The two degree-two GT sums, including singular parameters -/

noncomputable section

namespace BaileyKeating.TypeC

open Matrix Finset

def firstPowerSum {r : ℕ} (x : Fin r → ℂˣ) : ℂ := ∑ j, spectralCoordinate x j

theorem continuous_firstPowerSum (r : ℕ) : Continuous (firstPowerSum (r := r)) := by
  apply continuous_finset_sum
  intro j _
  have hv : Continuous (fun x : Fin r → ℂˣ => (x j : ℂ)) :=
    Units.continuous_val.comp (continuous_apply j)
  exact hv.add (hv.inv₀ (fun x => Units.ne_zero (x j)))

theorem continuous_secondPowerSum (r : ℕ) : Continuous (secondPowerSum (K := ℂ) (r := r)) := by
  apply continuous_finset_sum
  intro j _
  have hv : Continuous (fun x : Fin r → ℂˣ => (x j : ℂ)) :=
    Units.continuous_val.comp (continuous_apply j)
  exact (hv.pow 2).add ((hv.inv₀ (fun x => Units.ne_zero (x j))).pow 2)

theorem gtSymplecticSchur_rowTwo_succ (m : ℕ) (x : Fin (m + 2) → ℂˣ) :
    gtSymplecticSchur (rowTwoSignature (m + 1)) x =
      (firstPowerSum x ^ 2 + secondPowerSum x) / 2 := by
  have hc : Continuous (fun y : Fin (m + 2) → ℂˣ =>
      (firstPowerSum y ^ 2 + secondPowerSum y) / 2) :=
    (((continuous_firstPowerSum _).pow 2).add (continuous_secondPowerSum _)).div_const 2
  have he := weyl_regular_ext (continuous_gtSymplecticSchur (rowTwoSignature (m + 1))) hc
  apply congrFun (he ?_) x
  intro y hy
  have hs := quadratic_alternant_sum y
  have hd := quadratic_alternant_difference y
  rw [← gtSymplecticSchur_alternant (rowTwoSignature (m + 1)),
    ← gtSymplecticSchur_alternant (columnTwoSignature m)] at hs hd
  apply mul_left_cancel₀ hy
  unfold firstPowerSum
  linear_combination (1 / 2 : ℂ) * hs + (1 / 2 : ℂ) * hd

theorem gtSymplecticSchur_columnTwo (m : ℕ) (x : Fin (m + 2) → ℂˣ) :
    gtSymplecticSchur (columnTwoSignature m) x =
      (firstPowerSum x ^ 2 - secondPowerSum x) / 2 - 1 := by
  have hc : Continuous (fun y : Fin (m + 2) → ℂˣ =>
      (firstPowerSum y ^ 2 - secondPowerSum y) / 2 - 1) :=
    ((((continuous_firstPowerSum _).pow 2).sub (continuous_secondPowerSum _)).div_const 2).sub continuous_const
  have he := weyl_regular_ext (continuous_gtSymplecticSchur (columnTwoSignature m)) hc
  apply congrFun (he ?_) x
  intro y hy
  have hs := quadratic_alternant_sum y
  have hd := quadratic_alternant_difference y
  rw [← gtSymplecticSchur_alternant (rowTwoSignature (m + 1)),
    ← gtSymplecticSchur_alternant (columnTwoSignature m)] at hs hd
  apply mul_left_cancel₀ hy
  unfold firstPowerSum
  linear_combination (1 / 2 : ℂ) * hs - (1 / 2 : ℂ) * hd

theorem gtSymplecticSchur_rowTwo (m : ℕ) (x : Fin (m + 1) → ℂˣ) :
    gtSymplecticSchur (rowTwoSignature m) x =
      (firstPowerSum x ^ 2 + secondPowerSum x) / 2 := by
  cases m with
  | zero =>
    rw [gtSymplecticSchur_rank_one]
    change (∑ a : Fin 3, (x 0 : ℂ) ^ ((2 : ℤ) - 2 * (a.val : ℤ))) = _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [firstPowerSum, secondPowerSum, spectralCoordinate,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num
    field_simp
    ring
  | succ m => exact gtSymplecticSchur_rowTwo_succ m x

end BaileyKeating.TypeC
