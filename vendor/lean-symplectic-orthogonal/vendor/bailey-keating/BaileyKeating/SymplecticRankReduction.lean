import BaileyKeating.UnitaryEigenblock

/-! # Splitting off a symplectic eigenvalue pair -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix

theorem unitary_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℂ}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) (e : κ ≃ ι) :
    A.submatrix e e ∈ Matrix.unitaryGroup κ ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (A.submatrix e e)ᴴ * A.submatrix e e = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  change (star A * A).submatrix e e = 1
  rw [hA.1, Matrix.submatrix_one_equiv]

theorem eigenvector_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (e : κ ≃ ι)
    (a : κ) (c : ℂ) (hc : A *ᵥ Pi.single (e a) 1 = c • Pi.single (e a) 1) :
    A.submatrix e e *ᵥ Pi.single a 1 = c • Pi.single a 1 := by
  ext i
  have h := congrFun hc (e i)
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.submatrix_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, e.injective.eq_iff] using h

theorem exists_sp_rank_reduction (n : ℕ) (g : Sp (n + 1)) :
    ∃ z : Circle, ∃ h : Sp (n + 1), ∃ b : Sp n,
      h⁻¹ * g * h = spDirectSum b (spTorus (fun _ : Fin 1 => z)) := by
  obtain ⟨z, h, hL, hR⟩ := exists_sp_aligned_eigenpair_at (n + 1) g (Fin.last n)
  let a := h⁻¹ * g * h
  let e := spIndexSumEquiv n 1
  let A := (spMatrix a).submatrix e.symm e.symm
  let d : SpIndex 1 → ℂ := Sum.elim (fun _ => (z : ℂ)) (fun _ => star (z : ℂ))
  have hA : A ∈ Matrix.unitaryGroup (SpIndex n ⊕ SpIndex 1) ℂ :=
    unitary_submatrix_equiv (spMatrix_unitary a) e.symm
  have hd (i : SpIndex 1) : d i ≠ 0 := by
    rcases i with i | i
    · exact Circle.coe_ne_zero z
    · exact star_ne_zero.mpr (Circle.coe_ne_zero z)
  have hc (i : SpIndex 1) : A *ᵥ Pi.single (Sum.inr i) 1 = d i • Pi.single (Sum.inr i) 1 := by
    rcases i with i | i <;> fin_cases i
    · exact eigenvector_submatrix_equiv (spMatrix a) e.symm (Sum.inr (Sum.inl 0))
        (z : ℂ) hL
    · exact eigenvector_submatrix_equiv (spMatrix a) e.symm (Sum.inr (Sum.inr 0))
        (star (z : ℂ)) hR
  have hs := unitary_diagonal_eigenblock hA d hd hc
  have heq : spMatrix a = spSumMatrix A.toBlocks₁₁ (spTorusMatrix (fun _ : Fin 1 => z)) := by
    have hdg : Matrix.diagonal d = spTorusMatrix (fun _ : Fin 1 => z) := by
      rw [spTorusMatrix, Matrix.fromBlocks_diagonal]
    rw [hdg] at hs
    ext i j
    have hij := congrArg (fun M => M (e i) (e j)) hs
    simpa only [A, Matrix.submatrix_apply, Equiv.symm_apply_apply, spSumMatrix] using hij
  let b : Sp n := ⟨⟨A.toBlocks₁₁, spSumMatrix_unitary_left (heq ▸ spMatrix_unitary a)⟩,
    spSumMatrix_symplectic_left (heq ▸ spMatrix_symplectic a)⟩
  refine ⟨z, h, b, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact heq

end BaileyKeating.Analytic
