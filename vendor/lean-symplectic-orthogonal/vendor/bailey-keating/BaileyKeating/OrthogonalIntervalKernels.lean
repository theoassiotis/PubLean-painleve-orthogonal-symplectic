import BaileyKeating.OrthogonalBorderedKernels
import BaileyKeating.IntervalKernels

/-! # Interval expansions of the two bordered cosine kernels -/

noncomputable section
namespace BaileyKeating.TypeD
open Matrix Finset
open TypeC (bordered bordered_last bordered_castSucc)
variable {K : Type*} [Field K] {m : ℕ}

abbrev OuterChoice (a : Fin (m+1) → ℕ) := (i : Fin m) → ↥(Ico (a i.succ) (a i.castSucc))

def innerLower (b : Fin (m+1) → ℕ) : Fin (m+1) → ℕ := Fin.snoc (fun i => b i.succ+1) 0

abbrev InnerChoice (b : Fin (m+1) → ℕ) := (i : Fin (m+1)) → ↥(Ico (innerLower b i) (b i+1))

theorem innerKernel_interval {l u : ℕ} (h : l ≤ u) (z x : Kˣ) :
    (∑ c : ↥(Ico (l+1) (u+1)),(z : K)^c.val*normalizedLaurentPower c.val x)=
      innerKernel u z x-innerKernel l z x := by
  rw [sum_coe_sort _ (fun c : ℕ => (z : K)^c*normalizedLaurentPower c x),
    sum_Ico_eq_sub _ (Nat.succ_le_succ h)]
  rfl

theorem outer_ones_interval_det (a : Fin (m+1) → ℕ) (ha : ∀ i : Fin m,a i.succ ≤ a i.castSucc)
    (z : Kˣ) (x : Fin m → Kˣ) :
    (bordered (fun i j => outerKernel (a i) z (x j)) (fun _ => 1)).det =
      ∑ b : OuterChoice a,(∏ i,(z : K)^(-2*((b i).val : ℤ)))*
        (Matrix.of fun i j => innerKernel (b i).val z (x j)).det := by
  rw [TypeC.bordered_ones_det]
  let g (i : Fin m) (b : ↥(Ico (a i.succ) (a i.castSucc))) : Fin m → K :=
    fun j => (z : K)^(-2*(b.val : ℤ))*innerKernel b.val z (x j)
  have hrows : (fun i => ∑ b,g i b)=Matrix.of (fun i j : Fin m =>
      outerKernel (a i.castSucc) z (x j)-outerKernel (a i.succ) z (x j)) := by
    ext i j
    rw [Finset.sum_apply,sum_coe_sort _ (fun b : ℕ => (z : K)^(-2*(b : ℤ))*innerKernel b z (x j)),
      sum_Ico_eq_sub _ (ha i)]
    rfl
  have hsum := Matrix.detRowAlternating.toMultilinearMap.map_sum g
  rw [hrows] at hsum
  calc
    _ = ∑ b : OuterChoice a,(Matrix.of (fun i => g i (b i))).det := hsum
    _ = _ := by
      apply sum_congr rfl
      intro b _
      exact Matrix.det_mul_column _ _

theorem inner_prefix_interval_det (b : Fin (m+1) → ℕ) (hb : ∀ i : Fin m,b i.succ ≤ b i.castSucc)
    (z : Kˣ) (x : Fin (m+1) → Kˣ) :
    (Matrix.of fun i j => innerKernel (b i) z (x j)).det =
      ∑ c : InnerChoice b,(∏ i,(z : K)^(c i).val)*
        (Matrix.of fun i j => normalizedLaurentPower (c i).val (x j)).det := by
  let M : Matrix (Fin (m+1)) (Fin (m+1)) K := fun i j =>
    Fin.lastCases (innerKernel (b (Fin.last m)) z (x j))
      (fun i => innerKernel (b i.castSucc) z (x j)-innerKernel (b i.succ) z (x j)) i
  have hM : (Matrix.of fun i j => innerKernel (b i) z (x j)).det=M.det := by
    apply TypeC.det_eq_of_row_add_succ
    · intro j
      simp only [M,of_apply,Fin.lastCases_last]
    · intro i j
      simp only [M,Fin.lastCases_castSucc,of_apply]
      ring
  let g (i : Fin (m+1)) (c : ↥(Ico (innerLower b i) (b i+1))) : Fin (m+1) → K :=
    fun j => (z : K)^c.val*normalizedLaurentPower c.val (x j)
  have hrows : (fun i => ∑ c,g i c)=M := by
    ext i j
    rw [Finset.sum_apply]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · dsimp only [g]
      rw [sum_coe_sort _ (fun c : ℕ => (z : K)^c*normalizedLaurentPower c (x j))]
      simp only [innerLower,Fin.snoc_last,M,Fin.lastCases_last,Nat.Ico_zero_eq_range]
      rfl
    · dsimp only [g]
      rw [sum_coe_sort _ (fun c : ℕ => (z : K)^c*normalizedLaurentPower c (x j))]
      simp only [innerLower,Fin.snoc_castSucc,M,Fin.lastCases_castSucc]
      rw [sum_Ico_eq_sub _ (Nat.succ_le_succ (hb i))]
      rfl
  have hsum := Matrix.detRowAlternating.toMultilinearMap.map_sum g
  rw [hrows] at hsum
  rw [hM]
  calc
    M.det = ∑ c : InnerChoice b,(Matrix.of (fun i => g i (c i))).det := hsum
    _ = _ := by
      apply sum_congr rfl
      intro c _
      exact Matrix.det_mul_column _ _

theorem outer_geometric_interval_det (a : Fin (m+1) → ℕ) (ha : ∀ i,TypeC.nextDegree a i ≤ a i)
    (z : Kˣ) (x : Fin m → Kˣ) :
    (bordered (fun i j => outerKernel (a i) z (x j)) (fun i => TypeC.geometricKernel (a i) z)).det =
      ∑ b : TypeC.OuterChoice a,(∏ i,(z : K)^(-2*((b i).val : ℤ)))*
        (bordered (fun i j => innerKernel (b i).val z (x j)) (fun _ => 1)).det := by
  let M : Matrix (Fin (m+1)) (Fin (m+1)) K := bordered
    (fun i j => outerKernel (a i) z (x j)-outerKernel (TypeC.nextDegree a i) z (x j))
    (fun i => TypeC.geometricKernel (a i) z-TypeC.geometricKernel (TypeC.nextDegree a i) z)
  have hM : (bordered (fun i j => outerKernel (a i) z (x j)) (fun i => TypeC.geometricKernel (a i) z)).det=M.det := by
    apply TypeC.det_eq_of_row_add_succ
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [M,bordered_last,TypeC.nextDegree_last,TypeC.geometricKernel,range_zero,sum_empty,sub_zero]
      · simp only [M,bordered_castSucc,TypeC.nextDegree_last,outerKernel,range_zero,sum_empty,sub_zero]
    · intro i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [M,bordered_last,TypeC.nextDegree_castSucc]; ring
      · simp only [M,bordered_castSucc,TypeC.nextDegree_castSucc]; ring
  let g (i : Fin (m+1)) (b : ↥(Ico (TypeC.nextDegree a i) (a i))) : Fin (m+1) → K := fun j =>
    (z : K)^(-2*(b.val : ℤ))*bordered (fun _ j => innerKernel b.val z (x j)) (fun _ => 1) i j
  have hrows : (fun i => ∑ b,g i b)=M := by
    ext i j
    rw [Finset.sum_apply]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [g,bordered_last,mul_one,M]
      rw [sum_coe_sort _ (fun b : ℕ => (z : K)^(-2*(b : ℤ))),sum_Ico_eq_sub _ (ha i)]
      rfl
    · simp only [g,bordered_castSucc,M]
      rw [sum_coe_sort _ (fun b : ℕ => (z : K)^(-2*(b : ℤ))*innerKernel b z (x j)),sum_Ico_eq_sub _ (ha i)]
      rfl
  have hsum := Matrix.detRowAlternating.toMultilinearMap.map_sum g
  rw [hrows] at hsum
  rw [hM]
  calc
    M.det = ∑ b : TypeC.OuterChoice a,(Matrix.of (fun i => g i (b i))).det := hsum
    _ = _ := by
      apply sum_congr rfl
      intro b _
      exact Matrix.det_mul_column _ _

theorem inner_bordered_interval_det (b : Fin (m+1) → ℕ) (hb : ∀ i : Fin m,b i.succ ≤ b i.castSucc)
    (z : Kˣ) (x : Fin m → Kˣ) :
    (bordered (fun i j => innerKernel (b i) z (x j)) (fun _ => 1)).det =
      ∑ c : TypeC.InnerChoice b,(∏ i,(z : K)^(c i).val)*
        (Matrix.of fun i j => normalizedLaurentPower (c i).val (x j)).det := by
  rw [TypeC.bordered_ones_det]
  let g (i : Fin m) (c : ↥(Ico (b i.succ+1) (b i.castSucc+1))) : Fin m → K :=
    fun j => (z : K)^c.val*normalizedLaurentPower c.val (x j)
  have hrows : (fun i => ∑ c,g i c)=Matrix.of (fun i j : Fin m =>
      innerKernel (b i.castSucc) z (x j)-innerKernel (b i.succ) z (x j)) := by
    ext i j
    rw [Finset.sum_apply]
    exact innerKernel_interval (hb i) z (x j)
  have hsum := Matrix.detRowAlternating.toMultilinearMap.map_sum g
  rw [hrows] at hsum
  calc
    _ = ∑ c : TypeC.InnerChoice b,(Matrix.of (fun i => g i (c i))).det := hsum
    _ = _ := by
      apply sum_congr rfl
      intro c _
      exact Matrix.det_mul_column _ _

end BaileyKeating.TypeD
