import BaileyKeating.CompactAveraging

/-! # Restricting an actual compact representation to an invariant subspace -/

noncomputable section

namespace BaileyKeating.CompactRepresentation

open MeasureTheory

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

def restrict (ρ : CompactRepresentation G V) (W : Submodule ℂ V)
    (hW : ∀ g, ∀ v ∈ W, ρ.toRepresentation g v ∈ W) : CompactRepresentation G W where
  toRepresentation :=
    { toFun g :=
        { toFun v := ⟨ρ.toRepresentation g v, hW g v v.property⟩
          map_add' v w := Subtype.ext (map_add _ _ _)
          map_smul' c v := Subtype.ext (map_smul _ _ _) }
      map_one' := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact congrArg (fun f : Module.End ℂ V => f v) ρ.toRepresentation.map_one
      map_mul' g h := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact congrArg (fun f : Module.End ℂ V => f v) (ρ.toRepresentation.map_mul g h) }
  continuous := by
    apply continuous_clm_apply.mpr
    intro v
    apply Continuous.subtype_mk
    exact ρ.continuous.clm_apply continuous_const

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem restrict_apply (ρ : CompactRepresentation G V) (W : Submodule ℂ V)
    (hW : ∀ g, ∀ v ∈ W, ρ.toRepresentation g v ∈ W) (g : G) (v : W) :
    ((ρ.restrict W hW).toRepresentation g v : V) = ρ.toRepresentation g v := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Compute a restricted trace using any projection onto its actual carrier. -/
theorem restrict_character_eq (ρ : CompactRepresentation G V) (W : Submodule ℂ V)
    (hW : ∀ g, ∀ v ∈ W, ρ.toRepresentation g v ∈ W)
    (P : Module.End ℂ V) (hP : ∀ v, P v ∈ W) (hfix : ∀ v : W, P v = v) (g : G) :
    (ρ.restrict W hW).character g = LinearMap.trace ℂ V (P ∘ₗ ρ.toRepresentation g) := by
  let r : V →ₗ[ℂ] W := P.codRestrict W hP
  have he : (ρ.restrict W hW).toRepresentation g =
      (r ∘ₗ ρ.toRepresentation g) ∘ₗ W.subtype := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact (hfix ⟨ρ.toRepresentation g v, hW g v v.property⟩).symm
  unfold character
  rw [he, ← LinearMap.trace_comp_comm']
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem restrict_invariants_eq_bot (ρ : CompactRepresentation G V) (W : Submodule ℂ V)
    (hW : ∀ g, ∀ v ∈ W, ρ.toRepresentation g v ∈ W)
    (hz : ∀ v ∈ W, v ∈ ρ.toRepresentation.invariants → v = 0) :
    (ρ.restrict W hW).toRepresentation.invariants = ⊥ := by
  apply le_antisymm
  · intro v hv
    have hi : (v : V) ∈ ρ.toRepresentation.invariants := by
      intro g
      exact congrArg Subtype.val (hv g)
    exact Subtype.ext (hz v v.property hi)
  · exact bot_le

end BaileyKeating.CompactRepresentation
