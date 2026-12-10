/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in vendor/QICLean/LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unitary extension of a unit vector

Adapted from `QICLean/Probability/HaarProjection.lean`, theorem
`exists_unitary_mulVec_eq`, revision `603fc408b9f4c2a50f2475e1e44843fdc0a9c0ac`.
Only the orthonormal-basis extension argument is reused.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix

theorem exists_unitary_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x z : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ∃ V : Matrix.unitaryGroup ι ℂ, V.val *ᵥ x.ofLp = z.ofLp := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Subsingleton.elim x 0] at hx
  obtain ⟨i₀⟩ := this
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  have hon {w : EuclideanSpace ℂ ι} (hw : ‖w‖ = 1) :
      Orthonormal ℂ (({i₀} : Set ι).restrict fun _ => w) :=
    ⟨fun _ => hw, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard (hon hx)
  obtain ⟨b', hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard (hon hz)
  let f := b.repr.trans b'.repr.symm
  have hf : f x = z := by
    rw [← hb i₀ rfl, ← hb' i₀ rfl]
    simp [f]
  let u := Unitary.linearIsometryEquiv.symm f
  refine ⟨⟨(toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
    (u : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι), Unitary.map_mem _ u.2⟩, ?_⟩
  rw [← ofLp_toEuclideanCLM]
  simp only [StarAlgEquiv.apply_symm_apply]
  exact congrArg WithLp.ofLp hf

end BaileyKeating.Analytic
