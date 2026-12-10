import BaileyKeating.StandardIrreducible
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The defining symplectic commutant

A commuting operator has a complex eigenvalue. Its eigenspace is invariant,
so the proved irreducibility forces the whole space to be that eigenspace.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix

theorem standardSp_commutant_scalar (N : ℕ) [NeZero N]
    (f : Module.End ℂ (SpVector N))
    (hf : ∀ g : Sp N, Commute f (standardSpAction N g)) :
    ∃ c : ℂ, f = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  have hW : ∀ g : Sp N, ∀ v ∈ f.eigenspace c, standardSpAction N g v ∈ f.eigenspace c := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    calc
      f (standardSpAction N g v) = standardSpAction N g (f v) :=
        congrArg (fun T : SpVector N →ₗ[ℂ] SpVector N => T v) (hf g).eq
      _ = c • standardSpAction N g v := by rw [hv, map_smul]
  obtain hb | ht := standardSp_submodule_dichotomy (f.eigenspace c) hW
  · exact (hc hb).elim
  · refine ⟨c, ?_⟩
    apply LinearMap.ext
    intro v
    exact Module.End.mem_eigenspace_iff.mp (show v ∈ Module.End.eigenspace f c from ht ▸ Submodule.mem_top)

theorem spMatrix_commutant_scalar (N : ℕ) [NeZero N] (A : SpMatrix N)
    (hA : ∀ g : Sp N, Commute A (spMatrix g)) : ∃ c : ℂ, A = c • 1 := by
  have hf : ∀ g : Sp N, Commute (Matrix.toLin' A) (standardSpAction N g) := by
    intro g
    change Matrix.toLin' A * Matrix.toLin' (spMatrix g) =
      Matrix.toLin' (spMatrix g) * Matrix.toLin' A
    change Matrix.toLin' A ∘ₗ Matrix.toLin' (spMatrix g) =
      Matrix.toLin' (spMatrix g) ∘ₗ Matrix.toLin' A
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, (hA g).eq]
  obtain ⟨c, hc⟩ := standardSp_commutant_scalar N (Matrix.toLin' A) hf
  refine ⟨c, Matrix.toLin'.injective ?_⟩
  rw [map_smul, Matrix.toLin'_one]
  exact hc

end BaileyKeating.Analytic
