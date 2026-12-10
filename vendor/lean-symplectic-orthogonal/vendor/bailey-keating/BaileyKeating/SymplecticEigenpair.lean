import BaileyKeating.SymplecticPartner
import BaileyKeating.StandardCommutant

/-!
# A normalized conjugate eigenpair in every positive symplectic rank

An actual complex eigenvector is normalized and extended to a symplectic
unitary matrix. Its conjugate symplectic partner supplies the paired eigenvalue.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix

theorem exists_sp_unit_eigenvector (N : ℕ) [NeZero N] (g : Sp N) :
    ∃ z : Circle, ∃ v : SpVector N,
      (∑ i, Complex.normSq (v i)) = 1 ∧ spMatrix g *ᵥ v = (z : ℂ) • v := by
  let E := EuclideanSpace ℂ (SpIndex N)
  let f : Module.End ℂ E := Matrix.toEuclideanLin (spMatrix g)
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  let w : E := (‖v‖ : ℂ)⁻¹ • v
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg v)]
    exact inv_mul_cancel₀ hn
  have he : f w = z • w := by
    change f ((‖v‖ : ℂ)⁻¹ • v) = z • ((‖v‖ : ℂ)⁻¹ • v)
    rw [map_smul, hv.apply_eq_smul, smul_comm]
  have hu := (Matrix.toEuclideanCLM (n := SpIndex N) (𝕜 := ℂ) (spMatrix g)).norm_map_of_mem_unitary
    (Unitary.map_mem _ (spMatrix_unitary g)) w
  change ‖f w‖ = ‖w‖ at hu
  rw [he, norm_smul, hw, mul_one] at hu
  let c : Circle := ⟨z, by change dist z 0 = 1; simpa only [dist_zero_right] using hu⟩
  refine ⟨c, WithLp.ofLp w, ?_, ?_⟩
  · simp only [Complex.normSq_eq_norm_sq]
    change (∑ i, ‖w i‖ ^ 2) = 1
    rw [← EuclideanSpace.norm_sq_eq, hw]
    norm_num
  · have hc := congrArg WithLp.ofLp he
    exact hc

theorem exists_sp_aligned_eigenpair (N : ℕ) [NeZero N] (g : Sp N) :
    ∃ z : Circle, ∃ h : Sp N,
      spMatrix (h⁻¹ * g * h) *ᵥ Pi.single (Sum.inl (0 : Fin N)) (1 : ℂ) =
        (z : ℂ) • Pi.single (Sum.inl 0) 1 ∧
      spMatrix (h⁻¹ * g * h) *ᵥ Pi.single (Sum.inr (0 : Fin N)) (1 : ℂ) =
        star (z : ℂ) • Pi.single (Sum.inr 0) 1 := by
  obtain ⟨z, v, hv, he⟩ := exists_sp_unit_eigenvector N g
  obtain ⟨h, hh⟩ := exists_sp_firstColumn N v hv
  have hi : spMatrix h⁻¹ * spMatrix h = 1 := by
    change spMatrix (h⁻¹ * h) = 1
    rw [inv_mul_cancel]
    rfl
  have hleft : spMatrix (h⁻¹ * g * h) *ᵥ Pi.single (Sum.inl (0 : Fin N)) (1 : ℂ) =
      (z : ℂ) • Pi.single (Sum.inl 0) 1 := by
    change (spMatrix h⁻¹ * spMatrix g * spMatrix h) *ᵥ Pi.single (Sum.inl 0) 1 = _
    rw [← Matrix.mulVec_mulVec, hh, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul,
      ← hh, Matrix.mulVec_mulVec _ (spMatrix h⁻¹) (spMatrix h), hi, Matrix.one_mulVec]
  refine ⟨z, h, hleft, ?_⟩
  have hr := symplecticPartner_eigenvector (h⁻¹ * g * h)
    (Pi.single (Sum.inl (0 : Fin N)) (1 : ℂ)) (z : ℂ) hleft
  simpa only [symplecticPartner_single_left] using hr

theorem exists_sp_aligned_eigenpair_at (N : ℕ) [NeZero N] (g : Sp N) (a : Fin N) :
    ∃ z : Circle, ∃ h : Sp N,
      spMatrix (h⁻¹ * g * h) *ᵥ Pi.single (Sum.inl a) (1 : ℂ) =
        (z : ℂ) • Pi.single (Sum.inl a) 1 ∧
      spMatrix (h⁻¹ * g * h) *ᵥ Pi.single (Sum.inr a) (1 : ℂ) =
        star (z : ℂ) • Pi.single (Sum.inr a) 1 := by
  obtain ⟨z, v, hv, he⟩ := exists_sp_unit_eigenvector N g
  obtain ⟨h, hh⟩ := exists_sp_mulVec_eq N (Pi.single (Sum.inl a) 1) v
    (by simp [Pi.single_apply]) hv
  have hi : spMatrix h⁻¹ * spMatrix h = 1 := by
    change spMatrix (h⁻¹ * h) = 1
    rw [inv_mul_cancel]
    rfl
  have hleft : spMatrix (h⁻¹ * g * h) *ᵥ Pi.single (Sum.inl a) (1 : ℂ) =
      (z : ℂ) • Pi.single (Sum.inl a) 1 := by
    change (spMatrix h⁻¹ * spMatrix g * spMatrix h) *ᵥ Pi.single (Sum.inl a) 1 = _
    rw [← Matrix.mulVec_mulVec, hh, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul,
      ← hh, Matrix.mulVec_mulVec _ (spMatrix h⁻¹) (spMatrix h), hi, Matrix.one_mulVec]
  refine ⟨z, h, hleft, ?_⟩
  have hr := symplecticPartner_eigenvector (h⁻¹ * g * h)
    (Pi.single (Sum.inl a) (1 : ℂ)) (z : ℂ) hleft
  have hp : symplecticPartner (Pi.single (Sum.inl a) (1 : ℂ)) =
      Pi.single (Sum.inr a) 1 := by
    ext i
    rcases i with i | i <;> simp [Pi.single_apply, eq_comm]
  simpa only [hp] using hr

end BaileyKeating.Analytic
