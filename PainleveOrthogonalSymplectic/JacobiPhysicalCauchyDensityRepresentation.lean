import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyRepresentation
import PainleveOrthogonalSymplectic.JacobiPhysicalCircleCauchyTraces
import PainleveOrthogonalSymplectic.JacobiPhysicalSegmentCauchyTraces
import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyVertexGrowth

/-! Reconstruction from the actual error jumps and analytic density
representatives. This applies the literal Plemelj formulas on all six
pieces before the matched-jump Liouville argument. -/

open Complex Filter MeasureTheory Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

local notation "Data" => FiniteErrorContourL2 (Fin 2) Piece P.length
local notation "Chart" => AddCircle (2*Real.pi)
local notation "μC" => (@AddCircle.haarAddCircle (2*Real.pi) _)

/-- If the actual error's additive jumps give the represented density, the
piecewise analytic density supplies its own ordinary Cauchy traces and
sub-pole growth. This reconstruction only uses actual error traces,
analyticity and vertex growth on the physical contour. -/
theorem eqOn_one_add_literalCauchy_of_analytic_density
    (f : Data) {R : ℂ → RHMatrix} {V : Set ℂ}
    (hV : V.Finite) (hVC : V ⊆ P.errorContour) (hVV : P.errorVertices ⊆ V)
    (hAnalytic : AnalyticOnNhd ℂ R P.errorContourᶜ)
    (G : Fin 2 → ℂ → RHMatrix) (S : Piece → ℂ → RHMatrix)
    (hCircleRep : ∀ q i j : Fin 2,
      ((if q = 0 then f.1.1 else f.1.2) i j : Chart → ℂ) =ᵐ[μC]
        fun t => G q (center q + circleRadialPoint r t) i j)
    (hSegmentRep : ∀ k i j, (f.2 k i j : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (P.length k))]
      fun s => S k (P.point k s) i j)
    (hCircleAnalytic : ∀ q p, p ∈ Metric.sphere (center q) r → p ∉ V →
      ∃ H : ℂ → RHMatrix, AnalyticAt ℂ H p ∧ G q =ᶠ[𝓝[Metric.sphere (center q) r] p] H)
    (hSegmentAnalytic : ∀ k i j, ∀ s ∈ Icc 0 (P.length k),
      AnalyticAt ℂ (fun z => S k z i j) (P.point k s))
    (hCircleJump : ∀ (q : Fin 2) (p : ℂ), p ∈ Metric.sphere (center q) r → p ∉ V →
      ∃ A B : RHMatrix,
        Tendsto R (𝓝[{z | r < ‖z-center q‖}] p) (𝓝 A) ∧
        Tendsto R (𝓝[{z | ‖z-center q‖ < r}] p) (𝓝 B) ∧ A-B = G q p)
    (hSegmentJump : ∀ k, ∀ s ∈ Ioo 0 (P.length k), P.point k s ∉ V →
      ∃ A B : RHMatrix,
        Tendsto R (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (P.outward k)]
          (P.point k s)) (𝓝 A) ∧
        Tendsto R (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (!P.outward k)]
          (P.point k s)) (𝓝 B) ∧ A-B = S k (P.point k s))
    (hCircleVertex : ∀ p ∈ V, ∀ q i j : Fin 2, p ∈ Metric.sphere (center q) r →
      ∃ θ e : ℝ, ∃ H₁ H₂ : ℂ → ℂ,
        p - center q = circleMap 0 r θ ∧ 0 < e ∧
        AnalyticAt ℂ H₁ (p-center q) ∧ AnalyticAt ℂ H₂ (p-center q) ∧
        (∀ s ∈ Ioo (θ-e) θ, G q (center q + circleMap 0 r s) i j = H₁ (circleMap 0 r s)) ∧
        (∀ s ∈ Ioo θ (θ+e), G q (center q + circleMap 0 r s) i j = H₂ (circleMap 0 r s)))
    (hRvertex : ∀ p ∈ V, Tendsto (fun z => (z-p) • R z) (𝓝[P.errorContourᶜ] p) (𝓝 0))
    (hInfinity : Tendsto R (cocompact ℂ) (𝓝 1)) :
    EqOn R (fun z => 1 + P.literalCauchy f z) P.errorContourᶜ := by
  apply P.eqOn_one_add_literalCauchy_of_traces f hV hVC hVV hAnalytic ?_ ?_ hRvertex ?_ hInfinity
  · intro q p hp hV'
    have hpS : p ∈ Metric.sphere (center q) r := by
      simpa only [Metric.mem_sphere,dist_eq_norm] using hp
    obtain ⟨H,hH,hEq⟩ := hCircleAnalytic q p hpS hV'
    obtain ⟨C₁,C₂,hC₁,hC₂,hC⟩ := P.literalCauchy_circleTraces_of_local_analytic
      f q hp (fun h => hV' (hVV h)) (hCircleRep q) hH hEq
    obtain ⟨R₁,R₂,hR₁,hR₂,hR⟩ := hCircleJump q p hpS hV'
    exact ⟨R₁,R₂,C₁,C₂,hR₁,hR₂,hC₁,hC₂,hR.trans hC.symm⟩
  · rintro k p ⟨s,hs,rfl⟩ hV'
    have hs' := P.strict_parameter_of_point_notMem_errorVertices k hs (fun h => hV' (hVV h))
    obtain ⟨C₁,C₂,hC₁,hC₂,hC⟩ := P.literalCauchy_segment_matrix_oriented_traces
      f k hs' (hSegmentRep k) (hSegmentAnalytic k)
    obtain ⟨R₁,R₂,hR₁,hR₂,hR⟩ := hSegmentJump k s hs' hV'
    generalize hSide : P.outward k = outward at hC₁ hC₂ hR₁ hR₂
    cases outward
    · refine ⟨R₂,R₁,C₂,C₁,hR₂,hR₁,hC₂,hC₁,?_⟩
      simpa only [neg_sub] using congrArg Neg.neg (hR.trans hC.symm)
    · exact ⟨R₁,R₂,C₁,C₂,hR₁,hR₂,hC₁,hC₂,hR.trans hC.symm⟩
  · intro p hp
    apply P.tendsto_sub_smul_literalCauchy_of_component_germs f p
    · intro q i j hpS
      obtain ⟨θ,e,H₁,H₂,hθ,he,h₁,h₂,hSide₁,hSide₂⟩ := hCircleVertex p hp q i j hpS
      exact ⟨θ,e,(fun w => G q (center q+w) i j),H₁,H₂,hθ,he,hCircleRep q i j,
        h₁,h₂,hSide₁,hSide₂⟩
    · intro k i j hpK
      exact ⟨(fun z => S k z i j), hSegmentRep k i j, hSegmentAnalytic k i j⟩

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
