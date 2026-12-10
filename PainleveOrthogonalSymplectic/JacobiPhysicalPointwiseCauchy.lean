import PainleveOrthogonalSymplectic.JacobiPhysicalLargeRankLimit
import PainleveOrthogonalSymplectic.JacobiPhysicalExceptionalCircleGerms
import PainleveOrthogonalSymplectic.JacobiPhysicalRightVertexGrowth
import PainleveOrthogonalSymplectic.JacobiPhysicalRealVertexGrowth

/-! The pointwise physical error representation, assembled at the exact
standard time (x=2N^2t). -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

private theorem pointwiseCauchy_of_raw_vertex_bounds
    (hVertex : ∀ (a b : ℝ) (ha : -1 < a) (hb : -1 < b), ∃ δ > (0 : ℝ),
      ∀ r ∈ Ioo 0 δ, ∀ (P : JacobiExteriorContour r)
        {t x : ℝ} (ht : 0 < t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix),
        ModelRH a x Ψ C → P.HasRayAttachments (n+1) →
        ∀ p ∈ P.exceptionalSet (n+1),
          IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain (n+1)] p)
            (fun z => ‖P.rawError ha hb ht.le n Ψ z‖)) :
    JacobiPhysicalPointwiseCauchyRepresentation := by
  intro a b ha hb
  obtain ⟨δA,hδA,hA⟩ := JacobiExteriorContour.exists_fixed_radius_global_error ha hb
  obtain ⟨δD,hδD,hD⟩ := JacobiExteriorContour.exists_radius_dense_branchDomain
  obtain ⟨δG,hδG,hG⟩ := JacobiExteriorContour.exists_fixed_radius_physical_exceptional_circle_germs ha hb
  obtain ⟨δC,hδC,hC⟩ := JacobiExteriorContour.exists_fixed_radius_physical_cauchy_assembly ha hb
  obtain ⟨δV,hδV,hV⟩ := hVertex a b ha hb
  let δ := min δA (min δD (min δG (min δC δV)))
  refine ⟨δ,lt_min hδA (lt_min hδD (lt_min hδG (lt_min hδC hδV))),?_⟩
  intro r hr P t x ht n Ψ C hModel hTime hAttach D hSymbol
  obtain ⟨hrA,hrD,hrG,hrC,hrV⟩ : r < δA ∧ r < δD ∧ r < δG ∧ r < δC ∧ r < δV := by
    simpa only [δ,lt_min_iff] using hr.2
  have hModelTime : ModelRH a (2 * ((n+1:ℕ):ℝ)^2*t) (Ψ x) C := hTime ▸ hModel
  obtain ⟨R,hAnalytic,hEq,hInfinity⟩ := hA r ⟨hr.1,hrA⟩ P n ht hModelTime
  have hDense := hD r ⟨hr.1,hrD⟩ P (n+1) (Nat.succ_pos n)
  have hGerms := hG r ⟨hr.1,hrG⟩ P ht.le n (Ψ x) C hModel hAttach
  have hSubpole (p : ℂ) (hp : p ∈ P.exceptionalSet (n+1)) :
      Tendsto (fun z => (z-p) • R z) (𝓝[P.errorContourᶜ] p) (𝓝 0) :=
    tendsto_sub_smul_zero_of_dense_bounded_branches hDense
      P.isCompact_errorContour.isClosed.isOpen_compl hAnalytic.continuousOn
      (fun _ hz => hEq hz.2) (hV r ⟨hr.1,hrV⟩ P ht n (Ψ x) C hModel hAttach p hp)
  obtain ⟨f,hRep,hDensity⟩ := hC r ⟨hr.1,hrC⟩ P ht.le n Ψ C hModel hAttach D hSymbol
    hAnalytic hEq hInfinity hGerms hSubpole
  exact ⟨R,f,hRep,hDensity,hEq⟩

private theorem pointwiseCauchy_of_real_vertex_bounds
    (hReal : ∀ (a b : ℝ) (ha : -1 < a) (hb : -1 < b), ∃ δ > (0 : ℝ),
      ∀ r ∈ Ioo 0 δ, ∀ (P : JacobiExteriorContour r)
        {t x : ℝ} (ht : 0 < t) (n : ℕ) (Ψ : ℂ → RHMatrix) (C : RHMatrix),
        ModelRH a x Ψ C → P.HasRayAttachments (n+1) →
        ∀ p ∈ P.exceptionalSet (n+1), p.im = 0 →
          IsBoundedUnder (· ≤ ·) (𝓝[P.branchDomain (n+1)] p)
            (fun z => ‖P.rawError ha hb ht.le n Ψ z‖)) :
    JacobiPhysicalPointwiseCauchyRepresentation := by
  apply pointwiseCauchy_of_raw_vertex_bounds
  intro a b ha hb
  obtain ⟨δR,hδR,hR⟩ := hReal a b ha hb
  obtain ⟨δN,hδN,hN⟩ := JacobiExteriorContour.exists_fixed_radius_rawError_bound_nonreal_of_right ha hb
  obtain ⟨δP,hδP,hP⟩ := exists_fixed_radius_right_inverse_bound_nonreal a hb
  let δ := min δR (min δN δP)
  refine ⟨δ,lt_min hδR (lt_min hδN hδP),?_⟩
  intro r hr P t x ht n Ψ C hM hAttach p hp
  obtain ⟨hrR,hrN,hrP⟩ : r < δR ∧ r < δN ∧ r < δP := by
    simpa only [δ,lt_min_iff] using hr.2
  by_cases hpReal : p.im = 0
  · exact hR r ⟨hr.1,hrR⟩ P ht n Ψ C hM hAttach p hp hpReal
  · exact hN r ⟨hr.1,hrN⟩ P ht.le n Ψ C hM p hpReal
      (hP r ⟨hr.1,hrP⟩ (n+1) (Nat.succ_pos n) p hpReal)

/-- The actual error equals one plus its literal six-piece Cauchy
transform. Its jump density solves the checked small-norm equation. -/
theorem jacobiPhysicalPointwiseCauchyRepresentation : JacobiPhysicalPointwiseCauchyRepresentation :=
  pointwiseCauchy_of_real_vertex_bounds
    (fun _ _ ha hb => JacobiExteriorContour.exists_fixed_radius_rawError_real_vertex_bound ha hb)

end PainleveOrthogonalSymplectic
