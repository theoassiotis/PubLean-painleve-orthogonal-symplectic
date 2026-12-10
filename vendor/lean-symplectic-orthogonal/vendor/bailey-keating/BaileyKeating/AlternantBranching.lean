import BaileyKeating.BranchIntervals

/-!
# The type-C alternant branching recurrence
-/

noncomputable section

namespace BaileyKeating.TypeC

open Finset Matrix

variable {K : Type*} [Field K] {m N : ℕ}

theorem prod_zpow_eq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (e : ι → ℤ) (z : Kˣ) :
    (∏ i ∈ s, (z : K) ^ e i) = (z : K) ^ (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty, zpow_zero]
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ (Units.ne_zero z)]

theorem choice_weight_exponent {lam : RectanglePartition (m + 1) N} (b : Branch lam) (z : Kˣ) :
    (∏ i, (z : K) ^ ((characterDegree lam i : ℤ) - 1)) *
      (∏ i, (z : K) ^ (-2 * (((choiceOfBranch b).1 i).val : ℤ))) *
      (∏ i, (z : K) ^ ((choiceOfBranch b).2 i).val) = (z : K) ^ b.exponent := by
  have hc : (∏ i, (z : K) ^ ((choiceOfBranch b).2 i).val) =
      (z : K) ^ (∑ i, (((choiceOfBranch b).2 i).val : ℤ)) := by
    simpa only [zpow_natCast] using prod_zpow_eq_sum univ
      (fun i => (((choiceOfBranch b).2 i).val : ℤ)) z
  rw [prod_zpow_eq_sum, prod_zpow_eq_sum, hc,
    ← zpow_add₀ (Units.ne_zero z), ← zpow_add₀ (Units.ne_zero z)]
  congr 1
  have ha (i : Fin (m + 1)) : (characterDegree lam i : ℤ) - 1 =
      ((lam.val i).val : ℤ) + ((m - i.val : ℕ) : ℤ) := by
    unfold characterDegree
    have := i.isLt
    omega
  have hshift : (∑ i : Fin (m + 1), ((m - i.val : ℕ) : ℤ)) =
      ∑ i : Fin m, ((m - i.val : ℕ) : ℤ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.sub_self, Nat.cast_zero, add_zero]
  change (∑ i, ((characterDegree lam i : ℤ) - 1)) +
      (∑ i, -2 * (((b.mu.val i).val + (m - i.val) : ℕ) : ℤ)) +
      (∑ i : Fin m, (((b.nu.val i).val + (m - i.val) : ℕ) : ℤ)) = b.exponent
  simp_rw [ha, Nat.cast_add, mul_add, sum_add_distrib]
  simp only [hshift]
  simp_rw [← mul_sum]
  rw [hshift]
  unfold Branch.exponent RectanglePartition.size
  simp only [Nat.cast_sum]
  ring

theorem characterAlternant_bordered (lam : RectanglePartition (m + 1) N)
    (x : Fin m → Kˣ) (z : Kˣ) :
    characterAlternant lam (Fin.snoc x z) =
      bordered (fun i j => powerDifference (characterDegree lam i) (x j))
        (fun i => powerDifference (characterDegree lam i) z) := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [characterAlternant, Matrix.of_apply, Fin.snoc_last, bordered_last,
      powerDifference, characterDegree]
  · simp only [characterAlternant, Matrix.of_apply, Fin.snoc_castSucc, bordered_castSucc,
      powerDifference, characterDegree]

theorem choice_inner_alternant {lam : RectanglePartition (m + 1) N} (b : Branch lam)
    (x : Fin m → Kˣ) :
    Matrix.of (fun i j => powerDifference (((choiceOfBranch b).2 i).val) (x j)) =
      characterAlternant b.nu x := by
  ext i j
  have he : ((b.nu.val i).val + (m - i.val)) = (b.nu.val i).val + m - i.val := by
    have := i.isLt
    omega
  change (x j : K) ^ ((b.nu.val i).val + (m - i.val)) -
      ((x j : K)⁻¹) ^ ((b.nu.val i).val + (m - i.val)) = _
  rw [he]
  rfl

/-- Matching branching for the actual alternants, without any denominator division. -/
theorem characterAlternant_branching (lam : RectanglePartition (m + 1) N)
    (x : Fin m → Kˣ) (z : Kˣ) :
    (characterAlternant lam (Fin.snoc x z)).det =
      ((z : K) - (z : K)⁻¹) *
        (∏ j, ((x j : K) + (x j : K)⁻¹ - ((z : K) + (z : K)⁻¹))) *
        ∑ b : Branch lam, (characterAlternant b.nu x).det * (z : K) ^ b.exponent := by
  let a := characterDegree lam
  let P : K := ∏ i, (z : K) ^ ((a i : ℤ) - 1)
  have hsum : P * (kernelMatrix a z x).det =
      ∑ b : Branch lam, (characterAlternant b.nu x).det * (z : K) ^ b.exponent := by
    rw [kernelMatrix_interval_det a (characterDegree_next_le lam), mul_sum]
    have hinner (b : OuterChoice a) := innerKernel_interval_det
      (fun i => (b i).val) (fun i => (outerChoice_decreasing a b i).le) z x
    simp_rw [hinner, mul_sum]
    let f (q : BranchChoice lam) : K :=
      P * ((∏ i, (z : K) ^ (-2 * ((q.1 i).val : ℤ))) *
        ((∏ i, (z : K) ^ (q.2 i).val) *
          (Matrix.of (fun i j => powerDifference (q.2 i).val (x j))).det))
    change (∑ b, ∑ c, f ⟨b, c⟩) = _
    rw [← Fintype.sum_sigma f]
    symm
    apply Fintype.sum_equiv (branchChoiceEquiv lam)
    intro b
    change (characterAlternant b.nu x).det * (z : K) ^ b.exponent =
      P * ((∏ i, (z : K) ^ (-2 * (((choiceOfBranch b).1 i).val : ℤ))) *
        ((∏ i, (z : K) ^ ((choiceOfBranch b).2 i).val) *
          (Matrix.of (fun i j => powerDifference (((choiceOfBranch b).2 i).val) (x j))).det))
    rw [choice_inner_alternant]
    dsimp [P, a]
    rw [← mul_assoc, ← mul_assoc, choice_weight_exponent]
    ring
  rw [characterAlternant_bordered, ← kernelMatrix_det]
  dsimp only [a] at hsum
  rw [mul_assoc, mul_assoc, hsum]
  ring

end BaileyKeating.TypeC
