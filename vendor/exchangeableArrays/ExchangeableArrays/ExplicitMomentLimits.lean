module

public import ExchangeableArrays.CauchyLaw
public import ExchangeableArrays.IntegerMoments
public import ExchangeableArrays.MatrixLimits

/-! The sign and rationality in the moment formula of Section 3.2. -/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace ExchangeableArrays

noncomputable section

theorem factorial_mul_coefficientLimit (μ : Measure InfiniteHermitian) (d : ℕ)
    (H : InfiniteHermitian) :
    (d.factorial : ℝ) * coefficientLimit μ d H = (-1 : ℝ)^d * symmetricLimit μ d H := by
  unfold coefficientLimit
  have hd : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp

/-- The sign from Newton's polynomials cancels the block-size sign in
Proposition 2.12. The remaining sign in a term of rank N is (−1)^N. -/
theorem integral_product_factorial_coefficientLimit {μ : Measure InfiniteHermitian}
    [IsProbabilityMeasure μ] (hinv : IsPermutationInvariant μ)
    {k : ℕ} (n r : Fin k → ℕ) (hk : 0 < k) (hn : StrictAnti n)
    (hpos : ∀ j, 0 < n j ∧ 0 < r j)
    (hdet : ∀ j, MemLp (fun H => (corner (n j) H).det.re) (∑ j, (r j : ℝ≥0∞)) μ) :
    let L := ∑ j, r j * n j
    Integrable (fun H => ∏ j, ((n j).factorial * coefficientLimit μ (n j) H) ^ r j) μ ∧
    (∫ H, ∏ j, ((n j).factorial * coefficientLimit μ (n j) H) ^ r j ∂μ) =
      (∏ j, ((n j).factorial : ℝ) ^ r j) / (L.factorial : ℝ) *
        ∑ N ∈ range (L+1), (-1 : ℝ)^N * (L.choose N : ℝ) *
          (∫ H, ∏ j, elementaryOfCorner N (n j) H ^ r j ∂μ) := by
  intro L
  obtain ⟨_, hInt, hMoment⟩ := proposition2_12 μ hinv k n r hk hn hpos hdet
  have hSign (H : InfiniteHermitian) :
      (∏ j, ((n j).factorial * coefficientLimit μ (n j) H) ^ r j) =
        (-1 : ℝ)^L * (∏ j, symmetricLimit μ (n j) H ^ r j) := by
    simp only [factorial_mul_coefficientLimit, mul_pow, prod_mul_distrib, ← pow_mul]
    rw [← prod_pow_eq_pow_sum]
    simp [mul_comm]
  simp_rw [hSign]
  refine ⟨hInt.const_mul _, ?_⟩
  rw [integral_const_mul, hMoment]
  change (-1 : ℝ)^L * (_ * ∑ N ∈ range (L+1), _) = _
  rw [mul_left_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro N _
  have hParity : (-1 : ℝ)^L * (-1 : ℝ)^(N+L) = (-1 : ℝ)^N := by
    rw [pow_add, ← mul_assoc, mul_comm ((-1 : ℝ)^L) ((-1 : ℝ)^N), mul_assoc,
      ← pow_add, ← two_mul, pow_mul]
    norm_num
  simpa only [← mul_assoc] using congrArg
    (fun z : ℝ => z * (L.choose N : ℝ) * (∫ H, ∏ j, elementaryOfCorner N (n j) H ^ r j ∂μ))
    hParity

/-- Order zero contributes the constant 1. In a strictly decreasing
family it can occur only in the last position. -/
theorem integral_product_factorial_coefficientLimit_allow_zero {μ : Measure InfiniteHermitian}
    [IsProbabilityMeasure μ] (hinv : IsPermutationInvariant μ)
    {k : ℕ} (n r : Fin k → ℕ) (hn : StrictAnti n) (hr : ∀ j, 0 < r j)
    (hdet : ∀ j, 0 < n j →
      MemLp (fun H => (corner (n j) H).det.re) (∑ j, (r j : ℝ≥0∞)) μ) :
    let L := ∑ j, r j * n j
    Integrable (fun H => ∏ j, ((n j).factorial * coefficientLimit μ (n j) H) ^ r j) μ ∧
    (∫ H, ∏ j, ((n j).factorial * coefficientLimit μ (n j) H) ^ r j ∂μ) =
      (∏ j, ((n j).factorial : ℝ) ^ r j) / (L.factorial : ℝ) *
        ∑ N ∈ range (L+1), (-1 : ℝ)^N * (L.choose N : ℝ) *
          (∫ H, ∏ j, elementaryOfCorner N (n j) H ^ r j ∂μ) := by
  have hc0 (H : InfiniteHermitian) : coefficientLimit μ 0 H = 1 := by
    simp [coefficientLimit, symmetricLimit]
  have he0 (N : ℕ) (H : InfiniteHermitian) : elementaryOfCorner N 0 H = 1 := by
    simp [elementaryOfCorner]
  cases k with
  | zero =>
    simp
  | succ k =>
    by_cases hlast : n (Fin.last k) = 0
    · let a (j : Fin k) := n j.castSucc
      let b (j : Fin k) := r j.castSucc
      have ha (j : Fin k) : 0 < a j := hlast ▸ hn (Fin.castSucc_lt_last j)
      have hstrict : StrictAnti a := fun _ _ h => hn (Fin.castSucc_lt_castSucc_iff.mpr h)
      have hd (j : Fin k) :
          MemLp (fun H => (corner (a j) H).det.re) (∑ i, (b i : ℝ≥0∞)) μ := by
        refine (hdet j.castSucc (ha j)).mono_exponent ?_
        rw [Fin.sum_univ_castSucc]
        exact le_self_add
      cases k with
      | zero =>
        have hzero : n 0 = 0 := by simpa using hlast
        simp [hzero, he0, hc0]
      | succ k =>
        have h := integral_product_factorial_coefficientLimit hinv a b (Nat.succ_pos k)
          hstrict (fun j => ⟨ha j, hr j.castSucc⟩) hd
        simpa only [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, hlast, mul_zero, add_zero,
          Nat.factorial_zero, Nat.cast_one, hc0, he0, one_mul, one_pow, mul_one] using h
    · have hp (j : Fin (k+1)) : 0 < n j :=
        (Nat.pos_of_ne_zero hlast).trans_le (hn.antitone (Fin.le_last j))
      exact integral_product_factorial_coefficientLimit hinv n r (Nat.succ_pos k)
        hn (fun j => ⟨hp j, hr j⟩) (fun j => hdet j (hp j))

/-- Finite linear combinations of parameter-dependent rational expressions
admit a common denominator nonvanishing on the same domain. -/
theorem exists_rational_finset_weightedSum {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (f : ι → ℝ → ℝ) (D : ℝ → Prop)
    (hf : ∀ i ∈ S, ∃ P Q : Polynomial ℝ, ∀ s, D s →
      Q.eval s ≠ 0 ∧ f i s = P.eval s / Q.eval s) :
    ∃ P Q : Polynomial ℝ, ∀ s, D s →
      Q.eval s ≠ 0 ∧ (∑ i ∈ S, a i * f i s) = P.eval s / Q.eval s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨P, Q, hPQ⟩ := hf i (mem_insert_self i S)
    obtain ⟨U, V, hUV⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
    refine ⟨Polynomial.C (a i) * P * V + U * Q, Q * V, fun s hs => ?_⟩
    obtain ⟨hQ, heQ⟩ := hPQ s hs
    obtain ⟨hV, heV⟩ := hUV s hs
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, sum_insert hi]
    refine ⟨mul_ne_zero hQ hV, ?_⟩
    rw [heQ, heV]
    field_simp

end

end ExchangeableArrays
