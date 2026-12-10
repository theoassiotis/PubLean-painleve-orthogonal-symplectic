import BaileyKeating.AlternantBranching

/-!
# The symplectic Weyl determinant and the actual GT weight sum

The identity is proved for arbitrary rank and nonzero parameters, including
collisions, by matching the two branching recurrences. No representation or
character formula is assumed in the proof.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Matrix Finset

variable {K : Type*} [Field K]

theorem weylDenominator_snoc {m : ℕ} (x : Fin m → Kˣ) (z : Kˣ) :
    (weylDenominator (Fin.snoc x z)).det =
      (((z : K) - (z : K)⁻¹) *
        ∏ j, ((x j : K) + (x j : K)⁻¹ - ((z : K) + (z : K)⁻¹))) *
          (weylDenominator x).det := by
  have h := weylDenominator_append x (fun _ : Fin 1 => z)
  rw [Fin.append_right_eq_snoc] at h
  simp only [Matrix.det_fin_one, weylDenominator, Matrix.of_apply, Fin.val_zero,
    Nat.sub_zero, pow_one, spectralCoordinate, Fin.prod_univ_one] at h
  simp only [weylDenominator]
  rw [h]
  ring

/-- The source Weyl/GT identity after multiplying by its actual denominator. -/
theorem gtSymplecticSchur_alternant {m N : ℕ} (lam : RectanglePartition m N)
    (x : Fin m → Kˣ) :
    (weylDenominator x).det * gtSymplecticSchur lam x = (characterAlternant lam x).det := by
  induction m with
  | zero =>
    rw [gtSymplecticSchur_zero]
    simp only [Matrix.det_isEmpty, mul_one]
  | succ m ih =>
    let y : Fin m → Kˣ := fun i => x i.castSucc
    let z := x (Fin.last m)
    have hx : x = Fin.snoc y z := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        rfl
      · simp only [Fin.snoc_castSucc]
        rfl
    rw [hx, gtSymplecticSchur_branching, weylDenominator_snoc,
      characterAlternant_branching]
    rw [mul_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← mul_assoc, ih b.nu y]

/-- The literal determinant ratio agrees with the GT sum wherever it is defined. -/
theorem gtSymplecticSchur_eq_weyl_ratio {m N : ℕ} (lam : RectanglePartition m N)
    (x : Fin m → Kˣ) (hx : (weylDenominator x).det ≠ 0) :
    gtSymplecticSchur lam x = (characterAlternant lam x).det / (weylDenominator x).det := by
  apply (eq_div_iff hx).mpr
  rw [mul_comm, gtSymplecticSchur_alternant]

/-- The same identity with variables indexing rows, exactly as printed in §2.1. -/
theorem gtSymplecticSchur_printed_determinants {m N : ℕ}
    (lam : RectanglePartition m N) (x : Fin m → Kˣ) :
    (Matrix.of (fun i j : Fin m => (x i : K) ^ (m - j.val) -
        ((x i : K)⁻¹) ^ (m - j.val))).det * gtSymplecticSchur lam x =
      (Matrix.of (fun i j : Fin m => (x i : K) ^ ((lam.val j).val + m - j.val) -
        ((x i : K)⁻¹) ^ ((lam.val j).val + m - j.val))).det := by
  change (weylDenominator x).transpose.det * gtSymplecticSchur lam x =
    (characterAlternant lam x).transpose.det
  rw [Matrix.det_transpose, Matrix.det_transpose]
  exact gtSymplecticSchur_alternant lam x

end BaileyKeating.TypeC
