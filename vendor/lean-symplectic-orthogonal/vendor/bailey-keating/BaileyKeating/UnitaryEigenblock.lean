import BaileyKeating.SymplecticDirectSum

/-! # Splitting a prescribed diagonal eigenblock of a unitary matrix -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

theorem unitary_row_of_column {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A ∈ Matrix.unitaryGroup ι ℂ)
    (a : ι) (z : ℂ) (hz : z ≠ 0)
    (hc : A *ᵥ Pi.single a 1 = z • Pi.single a 1) (j : ι) :
    A a j = if a = j then z else 0 := by
  have hcol (i : ι) : A i a = z * (Pi.single a 1 : ι → ℂ) i := by
    have h := congrFun hc i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul] using h
  by_cases haj : a = j
  · subst j
    simpa using hcol a
  · have ho := congrArg (fun M : Matrix ι ι ℂ => M a j) hA.1
    change (∑ k, star (A k a) * A k j) = (1 : Matrix ι ι ℂ) a j at ho
    have hs : (∑ k, star (A k a) * A k j) = star (A a a) * A a j := by
      apply Finset.sum_eq_single a
      · intro b _ hba
        rw [hcol b]
        simp [hba]
      · simp
    rw [hs, hcol a] at ho
    simp only [Pi.single_eq_same, mul_one, Matrix.one_apply, if_neg haj] at ho
    have hstar : star z ≠ 0 := star_ne_zero.mpr hz
    have he : A a j = 0 := (mul_eq_zero.mp ho).resolve_left hstar
    simpa only [if_neg haj] using he

theorem unitary_diagonal_eigenblock {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ) (d : κ → ℂ)
    (hd : ∀ a, d a ≠ 0)
    (hc : ∀ a, A *ᵥ Pi.single (Sum.inr a) 1 = d a • Pi.single (Sum.inr a) 1) :
    A = Matrix.fromBlocks A.toBlocks₁₁ 0 0 (Matrix.diagonal d) := by
  have hcol (a : κ) (i : ι ⊕ κ) : A i (Sum.inr a) = d a * (Pi.single (Sum.inr a) 1 : ι ⊕ κ → ℂ) i := by
    have h := congrFun (hc a) i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul] using h
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · simpa using hcol j (Sum.inl i)
  · simpa using unitary_row_of_column hA (Sum.inr i) (d i) (hd i) (hc i) (Sum.inl j)
  · by_cases hij : i = j
    · subst j
      simpa using hcol i (Sum.inr i)
    · simpa [Matrix.diagonal_apply, Pi.single_apply, hij, Ne.symm hij] using hcol j (Sum.inr i)

end BaileyKeating.Analytic
