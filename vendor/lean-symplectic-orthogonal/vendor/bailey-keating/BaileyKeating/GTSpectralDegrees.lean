import BaileyKeating.GTSpectralAlternant
import BaileyKeating.SchurNormalization

/-! # The positive type-C eigenvalue and its exact shifted-degree difference -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset

/-- The source signature's type-C quadratic eigenvalue in the checked Casimir normalization. -/
def gtCasimirEigenvalue {m N : ℕ} (lam : RectanglePartition m N) : ℕ :=
  ∑ i, (lam.val i).val * ((lam.val i).val + 2 * (m-i.val))

theorem gtCasimirEigenvalue_eq_zero_iff {m N : ℕ} (lam : RectanglePartition m N) :
    gtCasimirEigenvalue lam = 0 ↔ lam = zeroSignature m N := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (lam.val i).val = 0
    have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
      Nat.zero_le ((lam.val j).val * ((lam.val j).val + 2 * (m-j.val)))) (Finset.mem_univ i)
    change _ ≤ gtCasimirEigenvalue lam at hi
    rw [h] at hi
    nlinarith [Nat.zero_le (2 * (m-i.val))]
  · intro h
    subst lam
    simp [gtCasimirEigenvalue, zeroSignature]

theorem gtCasimirEigenvalue_pos {m N : ℕ} (lam : RectanglePartition m N)
    (h : lam ≠ zeroSignature m N) : 0 < gtCasimirEigenvalue lam := by
  exact Nat.pos_of_ne_zero (fun hz => h ((gtCasimirEigenvalue_eq_zero_iff lam).mp hz))

theorem gtCasimirEigenvalue_complex_ne_zero {m N : ℕ} (lam : RectanglePartition m N)
    (h : lam ≠ zeroSignature m N) : (gtCasimirEigenvalue lam : ℂ) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (gtCasimirEigenvalue_pos lam h))

theorem gtSpectralDegree_energy_difference {m N : ℕ} (lam : RectanglePartition m N) :
    (∑ i, (((characterDegree lam i - 1 : ℕ) : ℂ) *
      (((characterDegree lam i - 1 : ℕ) : ℂ)+2))) -
      (∑ i : Fin m, (((m-i.val-1 : ℕ) : ℂ) * (((m-i.val-1 : ℕ) : ℂ)+2))) =
      (gtCasimirEigenvalue lam : ℂ) := by
  have he (i : Fin m) :
      (((characterDegree lam i - 1 : ℕ) : ℂ) * (((characterDegree lam i - 1 : ℕ) : ℂ)+2)) =
      (((m-i.val-1 : ℕ) : ℂ) * (((m-i.val-1 : ℕ) : ℂ)+2)) +
      (((lam.val i).val * ((lam.val i).val + 2 * (m-i.val)) : ℕ) : ℂ) := by
    have hd : characterDegree lam i - 1 = (lam.val i).val + (m-i.val-1) := by
      unfold characterDegree
      have := i.isLt
      omega
    have hm : m-i.val = (m-i.val-1)+1 := by have := i.isLt; omega
    rw [hd, hm]
    push_cast
    ring
  rw [← Finset.sum_sub_distrib]
  simp only [he, add_sub_cancel_left]
  simp only [gtCasimirEigenvalue, Nat.cast_sum]

end BaileyKeating.TypeC
