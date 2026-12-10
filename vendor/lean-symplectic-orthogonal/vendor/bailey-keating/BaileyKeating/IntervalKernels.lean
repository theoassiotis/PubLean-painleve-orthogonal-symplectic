import BaileyKeating.BorderedDeterminants

/-!
# Independent interval sums for alternant branching
-/

noncomputable section

namespace BaileyKeating.TypeC

open Matrix Finset

variable {m : ℕ} {K : Type*} [Field K]

/-- The next degree, with the terminal degree zero. -/
def nextDegree (a : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ :=
  Fin.snoc (fun i => a i.succ) 0

@[simp] theorem nextDegree_castSucc (a : Fin (m + 1) → ℕ) (i : Fin m) :
    nextDegree a i.castSucc = a i.succ := Fin.snoc_castSucc _ _ _

@[simp] theorem nextDegree_last (a : Fin (m + 1) → ℕ) :
    nextDegree a (Fin.last m) = 0 := Fin.snoc_last _ _

/-- Independent choices for the equal-length interlacing step in degree coordinates. -/
abbrev OuterChoice (a : Fin (m + 1) → ℕ) :=
  (i : Fin (m + 1)) → ↥(Ico (nextDegree a i) (a i))

/-- Independent choices for the unequal-length interlacing step in degree coordinates. -/
abbrev InnerChoice (b : Fin (m + 1) → ℕ) :=
  (i : Fin m) → ↥(Ico (b i.succ + 1) (b i.castSucc + 1))

theorem outerChoice_decreasing (a : Fin (m + 1) → ℕ) (b : OuterChoice a) (i : Fin m) :
    (b i.succ).val < (b i.castSucc).val := by
  have hl := (mem_Ico.mp (b i.castSucc).property).1
  have hu := (mem_Ico.mp (b i.succ).property).2
  simp only [nextDegree_castSucc] at hl
  omega

theorem innerKernel_eq_range (b : ℕ) (z x : Kˣ) :
    innerKernel b z x = ∑ c ∈ range (b + 1), (z : K) ^ c * powerDifference c x := by
  rw [sum_range_succ']
  simp only [powerDifference_zero, mul_zero, add_zero]
  rfl

theorem innerKernel_interval {l u : ℕ} (h : l ≤ u) (z x : Kˣ) :
    (∑ c : ↥(Ico (l + 1) (u + 1)), (z : K) ^ c.val * powerDifference c.val x) =
      innerKernel u z x - innerKernel l z x := by
  rw [sum_coe_sort _ (fun c : ℕ => (z : K) ^ c * powerDifference c x),
    sum_Ico_eq_sub _ (Nat.succ_le_succ h),
    ← innerKernel_eq_range, ← innerKernel_eq_range]

theorem kernelMatrix_interval_det (a : Fin (m + 1) → ℕ)
    (ha : ∀ i, nextDegree a i ≤ a i) (z : Kˣ) (x : Fin m → Kˣ) :
    (kernelMatrix a z x).det =
      ∑ b : OuterChoice a,
        (∏ i, (z : K) ^ (-2 * ((b i).val : ℤ))) *
          (bordered (fun i j => innerKernel (b i).val z (x j)) (fun _ => 1)).det := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    bordered (fun i j => outerKernel (a i) z (x j) - outerKernel (nextDegree a i) z (x j))
      (fun i => geometricKernel (a i) z - geometricKernel (nextDegree a i) z)
  have hM : (kernelMatrix a z x).det = M.det := by
    apply det_eq_of_row_add_succ
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [kernelMatrix, M, bordered_last, nextDegree_last, geometricKernel,
          range_zero, sum_empty, sub_zero]
      · simp only [kernelMatrix, M, bordered_castSucc, nextDegree_last, outerKernel,
          range_zero, sum_empty, sub_zero]
    · intro i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [kernelMatrix, M, bordered_last, nextDegree_castSucc]
        ring
      · simp only [kernelMatrix, M, bordered_castSucc, nextDegree_castSucc]
        ring
  let g (i : Fin (m + 1)) (b : ↥(Ico (nextDegree a i) (a i))) : Fin (m + 1) → K :=
    fun j => (z : K) ^ (-2 * (b.val : ℤ)) *
      bordered (fun _ j => innerKernel b.val z (x j)) (fun _ => 1) i j
  have hrows : (fun i => ∑ b, g i b) = M := by
    ext i j
    rw [Finset.sum_apply]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [g, bordered_last, mul_one, M, bordered_last]
      rw [sum_coe_sort _ (fun b : ℕ => (z : K) ^ (-2 * (b : ℤ))),
        sum_Ico_eq_sub _ (ha i)]
      rfl
    · simp only [g, bordered_castSucc, M, bordered_castSucc]
      rw [sum_coe_sort _ (fun b : ℕ => (z : K) ^ (-2 * (b : ℤ)) * innerKernel b z (x j)),
        sum_Ico_eq_sub _ (ha i)]
      rfl
  have hsum := Matrix.detRowAlternating.toMultilinearMap.map_sum g
  rw [hrows] at hsum
  rw [hM]
  calc
    M.det = ∑ b : OuterChoice a, (Matrix.of (fun i => g i (b i))).det := hsum
    _ = _ := by
      apply sum_congr rfl
      intro b _
      exact Matrix.det_mul_column (fun i => (z : K) ^ (-2 * ((b i).val : ℤ)))
        (bordered (fun i j => innerKernel (b i).val z (x j)) (fun _ => 1))

theorem innerKernel_interval_det (b : Fin (m + 1) → ℕ)
    (hb : ∀ i : Fin m, b i.succ ≤ b i.castSucc) (z : Kˣ) (x : Fin m → Kˣ) :
    (bordered (fun i j => innerKernel (b i) z (x j)) (fun _ => 1)).det =
      ∑ c : InnerChoice b,
        (∏ i, (z : K) ^ (c i).val) *
          (Matrix.of (fun i j => powerDifference (c i).val (x j))).det := by
  rw [bordered_ones_det]
  let g (i : Fin m) (c : ↥(Ico (b i.succ + 1) (b i.castSucc + 1))) : Fin m → K :=
    fun j => (z : K) ^ c.val * powerDifference c.val (x j)
  have hrows : (fun i => ∑ c, g i c) =
      Matrix.of (fun i j : Fin m => innerKernel (b i.castSucc) z (x j) -
        innerKernel (b i.succ) z (x j)) := by
    ext i j
    rw [Finset.sum_apply]
    exact innerKernel_interval (hb i) z (x j)
  have hsum := Matrix.detRowAlternating.toMultilinearMap.map_sum g
  rw [hrows] at hsum
  calc
    _ = ∑ c : InnerChoice b, (Matrix.of (fun i => g i (c i))).det := hsum
    _ = _ := by
      apply sum_congr rfl
      intro c _
      exact Matrix.det_mul_column _ _

end BaileyKeating.TypeC
