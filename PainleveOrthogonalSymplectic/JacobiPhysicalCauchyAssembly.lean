import PainleveOrthogonalSymplectic.JacobiPhysicalErrorSideTraces
import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyDensityRepresentation
import PainleveOrthogonalSymplectic.RHCircleDensityRepresentatives

/-! Instantiate the literal finite Cauchy reconstruction and the L²
small-norm density equation with the actual physical boundary values. -/

open Filter MeasureTheory Metric Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

variable {r : ℝ}
local notation "Chart" => AddCircle (2 * Real.pi)
local notation "μC" => (@AddCircle.haarAddCircle (2 * Real.pi) _)

/-- The exact angular representatives required at the finite exceptional
set of the matching circles. -/
def HasExceptionalCircleGerms (V : Set ℂ) (G : Fin 2 → ℂ → RHMatrix) : Prop :=
  ∀ p ∈ V, ∀ q i j : Fin 2, p ∈ sphere (center q) r →
    ∃ θ e : ℝ, ∃ H₁ H₂ : ℂ → ℂ,
      p - center q = circleMap 0 r θ ∧ 0 < e ∧
      AnalyticAt ℂ H₁ (p-center q) ∧ AnalyticAt ℂ H₂ (p-center q) ∧
      (∀ s ∈ Ioo (θ-e) θ, G q (center q + circleMap 0 r s) i j = H₁ (circleMap 0 r s)) ∧
      (∀ s ∈ Ioo θ (θ+e), G q (center q + circleMap 0 r s) i j = H₂ (circleMap 0 r s))

set_option maxHeartbeats 450000 in
theorem exists_fixed_radius_physical_cauchy_assembly {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ (P : JacobiExteriorContour r)
      {t x : ℝ} (ht : 0 ≤ t) (n : ℕ) (Ψ : ℝ → ℂ → RHMatrix) (C : RHMatrix),
      ModelRH a x (Ψ x) C → P.HasRayAttachments (n+1) →
      ∀ D : FiniteErrorContourLInf P.length, P.RepresentsSymbol (n+1) a b Ψ x D →
      ∀ {R : ℂ → RHMatrix}, AnalyticOnNhd ℂ R P.errorContourᶜ →
        EqOn R (P.rawError ha hb ht n (Ψ x)) (P.branchDomain (n+1)) →
        Tendsto R (cocompact ℂ) (𝓝 1) →
        HasExceptionalCircleGerms (r := r) (P.exceptionalSet (n+1))
          (jacobiMatchingCircleDensity ha hb ht n (Ψ x)) →
        (∀ p ∈ P.exceptionalSet (n+1),
          Tendsto (fun z => (z-p) • R z) (𝓝[P.errorContourᶜ] p) (𝓝 0)) →
        ∃ f : FiniteErrorContourL2 (Fin 2) Piece P.length,
          EqOn R (fun z => 1 + P.literalCauchy f z) P.errorContourᶜ ∧
            f = finiteErrorContourRealRightJumpCLM P.length D
              (P.contourIdentity + P.cauchyMinus (Fin 2) f) := by
  classical
  obtain ⟨δ,hδ,h⟩ := exists_fixed_radius_continued_circle_values ha hb
  obtain ⟨η,hη,hFiniteAt⟩ := exists_radius_finite_exceptionalSet
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro r hr P t x ht n Ψ C hModel hAttach D hD R hAnalytic hEq hInfinity hVertex hRvertex
  let N := n+1
  let V := P.exceptionalSet N
  let G := jacobiMatchingCircleDensity ha hb ht n (Ψ x)
  let S (k : Piece) := jacobiExteriorDensity ha hb ht n k.1
  let Mc := jacobiMatchingCircleMinus ha hb ht n (Ψ x)
  let Ac := jacobiMatchingCirclePlus ha hb ht n
  let Ms (k : Piece) := jacobiExteriorMinus ha hb ht n k.1
  let As (k : Piece) := jacobiExteriorPlus ha hb ht n k.1
  have hCircle (q : Fin 2) (z : ℂ) (hz : z ∈ sphere (center q) r) (hv : z ∉ V) :=
    h r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ P ht n (Ψ x) C hModel hAttach hEq q z hz hv
  have hSegment (k : Piece) {s : ℝ} (hs : s ∈ Ioo 0 (P.length k)) :=
    P.continued_arm_values ha hb ht n (Ψ x) hEq k hs
  have hFinite : V.Finite := hFiniteAt r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ P N (Nat.succ_pos n)
  have hCircleAnalytic (q : Fin 2) (p : ℂ) (hp : p ∈ sphere (center q) r) (hv : p ∉ V) :
      ∃ H : ℂ → RHMatrix, AnalyticAt ℂ H p ∧ G q =ᶠ[𝓝[sphere (center q) r] p] H := by
    obtain ⟨H,hA,hE⟩ := (hCircle q p hp hv).2.2.2.2
    exact ⟨H,hA,hE.filter_mono nhdsWithin_le_nhds⟩
  obtain ⟨fc₀,hfc₀⟩ := exists_matrixCircleL2_representative_of_analytic_germs
    P.upper.radius_pos (center 0) hFinite (hCircleAnalytic 0)
    (fun p hp i j => hVertex p hp 0 i j)
  obtain ⟨fc₁,hfc₁⟩ := exists_matrixCircleL2_representative_of_analytic_germs
    P.upper.radius_pos (center 1) hFinite (hCircleAnalytic 1)
    (fun p hp i j => hVertex p hp 1 i j)
  obtain ⟨fs,hfs⟩ := P.exists_exteriorDensityL2 ha hb ht n
  let f : FiniteErrorContourL2 (Fin 2) Piece P.length := ((fc₀,fc₁),fs)
  have hCircleRep (q i j : Fin 2) :
      ((if q = 0 then f.1.1 else f.1.2) i j : Chart → ℂ) =ᵐ[μC]
        fun t => G q (center q + circleRadialPoint r t) i j := by
    fin_cases q
    · exact hfc₀ i j
    · simpa only [Fin.isValue,Fin.mk_one,one_ne_zero,ite_false,f] using hfc₁ i j
  have hSegmentRep (k : Piece) (i j : Fin 2) :
      (f.2 k i j : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (P.length k))]
        fun s => S k (P.point k s) i j := by
    rw [← show finiteSegmentJumpMeasure (P.length k) = volume.restrict (Ioc 0 (P.length k))
      from finiteSegmentMeasure_eq _]
    exact hfs k i j
  have hRepresentation := P.eqOn_one_add_literalCauchy_of_analytic_density f hFinite
    (P.exceptionalSet_subset_errorContour N) (P.errorVertices_subset_exceptionalSet N)
    hAnalytic G S hCircleRep hSegmentRep hCircleAnalytic
    (fun k i j s hs => ((rhEntryCLM i j).analyticAt _).comp
      (P.analyticAt_exteriorDensity_closed_arm ha hb ht n k hs))
    (fun q p hp hv => by
      have hc := hCircle q p hp hv
      exact ⟨Ac q p,Mc q p,hc.2.1,hc.1,hc.2.2.2.1.symm⟩)
    (fun k s hs _ => by
      have hc := hSegment k hs
      exact ⟨As k (P.point k s),Ms k (P.point k s),hc.2.1,hc.1,hc.2.2.2.symm⟩)
    hVertex hRvertex hInfinity
  have hSphere (q : Fin 2) (θ : Chart) : P.circlePoint q θ ∈ sphere (center q) r := by
    simp [circlePoint,norm_circleRadialPoint,abs_of_pos P.upper.radius_pos]
  have hChart (q : Fin 2) : ∀ᵐ θ ∂μC, P.circlePoint q θ ∉ V :=
    P.ae_circlePoint_notMem_finite q hFinite
  have hOnSegment (k : Piece) : ∀ᵐ s ∂finiteSegmentJumpMeasure (P.length k),
      s ∈ Ioc 0 (P.length k) := by
    rw [show finiteSegmentJumpMeasure (P.length k) = volume.restrict (Ioc 0 (P.length k))
      from finiteSegmentMeasure_eq _]
    exact ae_restrict_mem measurableSet_Ioc
  have hRepValues : P.RepresentsValues f
      (fun θ => Ac 0 (P.circlePoint 0 θ) - Mc 0 (P.circlePoint 0 θ))
      (fun θ => Ac 1 (P.circlePoint 1 θ) - Mc 1 (P.circlePoint 1 θ))
      (fun k s => As k (P.point k s) - Ms k (P.point k s)) := by
    refine ⟨?_,?_,?_⟩
    · intro i j
      filter_upwards [hfc₀ i j,hChart 0] with θ hf hv
      exact hf.trans (congrArg (fun M : RHMatrix => M i j) (hCircle 0 _ (hSphere 0 θ) hv).2.2.2.1)
    · intro i j
      filter_upwards [hfc₁ i j,hChart 1] with θ hf hv
      exact hf.trans (congrArg (fun M : RHMatrix => M i j) (hCircle 1 _ (hSphere 1 θ) hv).2.2.2.1)
    · intro k i j
      filter_upwards [hfs k i j,hOnSegment k] with s hf hs
      exact hf.trans (congrArg (fun M : RHMatrix => M i j)
        (jacobiExteriorDensity_eq_trace_difference ha hb ht n k.1
          (P.point_mem_outerDomain k (Ioc_subset_Icc_self hs))))
  have hCancel (W : RHMatrix) : 1 + (W-1) = W := by abel
  refine ⟨f,hRepresentation,P.density_equation_of_ordinary_error_jumps hD f
    hRepresentation hRepValues ?_ ?_ ?_ ?_ ?_ ?_⟩
  · filter_upwards [hChart 0] with θ hv
    exact (hCircle 0 _ (hSphere 0 θ) hv).1
  · filter_upwards [hChart 1] with θ hv
    exact (hCircle 1 _ (hSphere 1 θ) hv).1
  · intro k s hs
    exact (hSegment k hs).1
  · filter_upwards [hChart 0] with θ hv
    rw [leftSymbolMatrix,hCancel]
    have hj := (hCircle 0 _ (hSphere 0 θ) hv).2.2.1
    simpa only [circlePoint,center_zero,zero_add,jacobiMatchingCircleLocal,
      ite_eq_left (rfl : (0 : Fin 2) = 0),ite_true,Ac,Mc] using hj
  · filter_upwards [hChart 1] with θ hv
    rw [rightSymbolMatrix,hCancel]
    have hj := (hCircle 1 _ (hSphere 1 θ) hv).2.2.1
    simpa only [circlePoint,center_one,jacobiRightCirclePoint,jacobiMatchingCircleLocal,
      ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0),Ac,Mc] using hj
  · intro k
    filter_upwards [hOnSegment k] with s hs
    rw [lensDefect,hCancel]
    exact jacobiExteriorPlus_eq_minus_mul_jump ha hb ht n k.1
      (P.point_mem_outerDomain k (Ioc_subset_Icc_self hs))

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
