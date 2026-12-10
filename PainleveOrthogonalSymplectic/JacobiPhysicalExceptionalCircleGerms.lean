import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyAssembly
import PainleveOrthogonalSymplectic.JacobiMatchingExceptionalGerms
import PainleveOrthogonalSymplectic.JacobiPhysicalRealAngularGerms

/-! Assemble the two angular germs at every exceptional point of either
physical matching circle. The density is the actual unmodified jump. -/

open Metric Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

theorem exists_fixed_radius_physical_exceptional_circle_germs {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ (P : JacobiExteriorContour r)
      {t x : ℝ} (ht : 0 ≤ t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix),
      ModelRH a x Ψ C → P.HasRayAttachments (n+1) →
      HasExceptionalCircleGerms (r := r) (P.exceptionalSet (n+1))
        (jacobiMatchingCircleDensity ha hb ht n Ψ) := by
  obtain ⟨δ₀,hδ₀,h₀⟩ := exists_jacobiMatchingCircleDensity_real_entry_germs ha hb
  obtain ⟨δ₁,hδ₁,h₁⟩ := exists_matchingCircleDensity_nonreal_exceptional_entry_germs ha hb
  refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
  intro r hr P t x ht n Ψ C hModel hAttach p hp q i j hSphere
  by_cases hReal : p.im = 0
  · have hNorm : ‖p-center q‖=r := by simpa only [mem_sphere,dist_eq_norm] using hSphere
    exact h₀ r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ ht n Ψ C hModel q p hNorm hReal i j
  · exact h₁ r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ P ht n Ψ C hModel hAttach q p hSphere hReal hp i j

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
