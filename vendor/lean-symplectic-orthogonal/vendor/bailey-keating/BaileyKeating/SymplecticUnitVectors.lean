import BaileyKeating.SymplecticVectorNormalization

/-!
# Extension of a unit vector to an actual symplectic unitary matrix

Pair rotations put a vector into the upper coordinate half. A unitary basis
extension there, embedded with its complex conjugate, completes the matrix.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix Finset

theorem sum_pairRadius_sq {N : ℕ} (v : SpVector N) :
    (∑ i : Fin N, pairRadius (v (Sum.inl i)) (v (Sum.inr i)) ^ 2) =
      ∑ i : SpIndex N, Complex.normSq (v i) := by
  simp only [pairRadius_sq, Finset.sum_add_distrib, Fintype.sum_sum_type]

theorem exists_sp_firstColumn (N : ℕ) [NeZero N] (v : SpVector N)
    (hv : (∑ i, Complex.normSq (v i)) = 1) :
    ∃ g : Sp N, spMatrix g *ᵥ Pi.single (Sum.inl (0 : Fin N)) (1 : ℂ) = v := by
  let r : Fin N → ℂ := fun i => (pairRadius (v (Sum.inl i)) (v (Sum.inr i)) : ℂ)
  let e : Fin N → ℂ := Pi.single 0 1
  let rE : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 r
  let eE : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 e
  have hr : ‖rE‖ = 1 := by
    have hs : ‖rE‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change (∑ i, ‖(pairRadius (v (Sum.inl i)) (v (Sum.inr i)) : ℂ)‖ ^ 2) = 1
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [sum_pairRadius_sq, hv]
    nlinarith [norm_nonneg rE]
  have he : ‖eE‖ = 1 := by
    change ‖EuclideanSpace.single (0 : Fin N) (1 : ℂ)‖ = 1
    rw [PiLp.norm_single]
    norm_num
  obtain ⟨U, hU⟩ := exists_unitary_mulVec_eq he hr
  have hUr : U.val *ᵥ e = r := hU
  let a : Fin N → ℂ := fun i => pairUnitA (v (Sum.inl i)) (v (Sum.inr i))
  let b : Fin N → ℂ := fun i => pairUnitB (v (Sum.inl i)) (v (Sum.inr i))
  let hnorm := fun i => pairUnit_norm (v (Sum.inl i)) (v (Sum.inr i))
  let P := spPairBlock a b hnorm
  refine ⟨P * spUnitaryBlock U, ?_⟩
  change (spMatrix P * spMatrix (spUnitaryBlock U)) *ᵥ Pi.single (Sum.inl 0) 1 = v
  rw [← Matrix.mulVec_mulVec]
  have hs : (Pi.single (Sum.inl (0 : Fin N)) (1 : ℂ) : SpVector N) = Sum.elim e 0 := by
    ext i
    rcases i with i | i <;> simp [e, Pi.single_apply]
  rw [hs, spUnitaryBlock_mulVec, hUr, Matrix.mulVec_zero]
  exact spPairBlock_reconstruct v

/-- The actual compact symplectic action is transitive on the Euclidean unit sphere. -/
theorem exists_sp_mulVec_eq (N : ℕ) [NeZero N] (v w : SpVector N)
    (hv : (∑ i, Complex.normSq (v i)) = 1)
    (hw : (∑ i, Complex.normSq (w i)) = 1) :
    ∃ g : Sp N, spMatrix g *ᵥ v = w := by
  obtain ⟨V, hV⟩ := exists_sp_firstColumn N v hv
  obtain ⟨W, hW⟩ := exists_sp_firstColumn N w hw
  refine ⟨W * V⁻¹, ?_⟩
  change (spMatrix W * spMatrix V⁻¹) *ᵥ v = w
  rw [← Matrix.mulVec_mulVec, ← hV]
  rw [Matrix.mulVec_mulVec (Pi.single (Sum.inl (0 : Fin N)) (1 : ℂ)) (spMatrix V⁻¹) (spMatrix V)]
  have hi : spMatrix V⁻¹ * spMatrix V = 1 := by
    change spMatrix (V⁻¹ * V) = 1
    rw [inv_mul_cancel]
    rfl
  rw [hi, Matrix.one_mulVec, hW]

end BaileyKeating.Analytic
