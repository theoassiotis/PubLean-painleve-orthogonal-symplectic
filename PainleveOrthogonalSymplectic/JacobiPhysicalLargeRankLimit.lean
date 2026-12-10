import PainleveOrthogonalSymplectic.JacobiPhysicalFiniteCorrection
import PainleveOrthogonalSymplectic.JacobiPhysicalContourChoice
import PainleveOrthogonalSymplectic.JacobiPhysicalContourSymbol
import PainleveOrthogonalSymplectic.JacobiPhysicalGlobalError

/-! The high-level Proposition 1.8 receiver for the literal
physical Cauchy representation. All rank and small-time choices are explicit. -/
open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The single pointwise contour theorem required by the high-level receiver. -/
def JacobiPhysicalPointwiseCauchyRepresentation : Prop :=
  ∀ (a b : ℝ) (ha : -1<a) (hb : -1<b), ∃ η>(0:ℝ),
    ∀ r∈Ioo (0:ℝ) η, ∀ (P : JacobiExteriorContour r) {t x : ℝ} (ht : 0<t)
      (n : ℕ) (Ψ : ℝ → ℂ → RHMatrix) (C : RHMatrix),
      ModelRH a x (Ψ x) C → 2*((n+1:ℕ):ℝ)^2*t=x → P.HasRayAttachments (n+1) →
      ∀ D : FiniteErrorContourLInf P.length, P.RepresentsSymbol (n+1) a b Ψ x D →
      ∃ (R : ℂ → RHMatrix)
        (f : FiniteErrorContourL2 (Fin 2) JacobiExteriorContour.Piece P.length),
        EqOn R (fun z => 1+P.literalCauchy f z) P.errorContourᶜ ∧
        f=finiteErrorContourRealRightJumpCLM P.length D
          (P.contourIdentity+P.cauchyMinus (Fin 2) f) ∧
        EqOn R (P.rawError ha hb ht.le n (Ψ x)) (P.branchDomain (n+1))

/-- Exact finite-correction derivatives depend only on the positive-time
values of the sigma function. -/
private theorem finiteCorrection_jets_congr {σ τ : ℝ → ℝ}
    (h : EqOn σ τ (Ioi (0:ℝ))) (N : ℕ) (a b : ℝ) {x : ℝ} (hx : 0<x) (j : ℕ) :
    iteratedDeriv j (finiteJacobiRHSigmaCorrection σ N a b) x =
      iteratedDeriv j (finiteJacobiRHSigmaCorrection τ N a b) x := by
  have he : (fun y => σ y+y) =ᶠ[𝓝 x] (fun y => τ y+y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [h hy]
  have hc : finiteJacobiRHSigmaCorrection σ N a b =ᶠ[𝓝 x]
      finiteJacobiRHSigmaCorrection τ N a b := by
    filter_upwards [he.deriv] with y hy
    exact congrArg (fun v : ℝ => deriv (laplaceLogSigma (jacobiLaplaceAtHalf N a b)) y-v) hy
  exact hc.iteratedDeriv_eq j


 
theorem proposition1_8_of_physical_pointwise_cauchy
    (hCauchy : JacobiPhysicalPointwiseCauchyRepresentation)
    {σ : ℝ → ℝ → ℝ} (hModel : ∀ a>(-1:ℝ), IsModelSigma a (σ a)) :
    Proposition1_8 σ := by
  classical
  apply proposition1_8_of_large_rank_finiteCorrection_bounds hModel
  intro a ha
  let Ψ (x : ℝ) : ℂ → RHMatrix := if hx : 0<x then (hModel a ha x hx).choose else 0
  let C (x : ℝ) : RHMatrix := if hx : 0<x then (hModel a ha x hx).choose_spec.choose else 0
  have hRH (x : ℝ) (hx : 0<x) : ModelRH a x (Ψ x) (C x) := by
    simpa only [Ψ,C,dite_eq_left hx] using (hModel a ha x hx).choose_spec.choose_spec.1
  have hσ : EqOn (σ a) (fun x => rhModelSigmaValue a x (C x)) (Ioi (0:ℝ)) := by
    intro x hx
    apply Complex.ofReal_injective
    have he := (hModel a ha x hx).choose_spec.choose_spec.2
    have he' : (σ a x:ℂ) = -(Complex.I/2)*(C x) 0 1+(1-4*(a:ℂ)^2)/16-x := by
      simpa only [C,dite_eq_left (show 0<x from hx)] using! he
    exact he'.trans (hRH x hx).sigmaValue_eq.symm
  obtain ⟨εF,hεF,hεF₁,hFinite⟩ :=
    modelRH_finiteCorrection_of_physical_cauchy_data_on_smaller_interval ha hRH
  obtain ⟨εS,hεS,_hεS₁,hSymbol⟩ := JacobiExteriorContour.exists_physicalContourSymbol_jets ha hRH
  let ε := min εF εS
  have hε : 0<ε := lt_min hεF hεS
  have hεF' : ε≤εF := min_le_left _ _
  have hεS' : ε≤εS := min_le_right _ _
  have hε₁ : ε≤1 := hεF'.trans hεF₁
  refine ⟨fun _ => ε/2,fun _ => ⟨by positivity,by linarith⟩,?_⟩
  intro b hb
  obtain ⟨ηF,hηF,hF⟩ := hFinite ε hε hεF' b hb
  obtain ⟨ηS,hηS,hS⟩ := hSymbol b hb
  obtain ⟨ηC,hηC,hC⟩ := hCauchy a b ha hb
  obtain ⟨ηA,hηA,hA⟩ := JacobiExteriorContour.exists_fixed_contour_with_ray_attachments
  let η := min ηF (min ηS (min ηC ηA))
  have hη : 0<η := lt_min hηF (lt_min hηS (lt_min hηC hηA))
  let r := η/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrη : r<η := by dsimp [r]; linarith
  have hrF : r<ηF := hrη.trans_le (min_le_left _ _)
  have hrS : r<ηS := hrη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrC : r<ηC := hrη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrA : r<ηA := hrη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨P,hAttach⟩ := hA r ⟨hr,hrA⟩
  obtain ⟨N₀,hN₀,D,hSmooth,hDRep,hJet⟩ := hS r hr hrS P
  have hTime {x : ℝ} (hx : x∈Ioo 0 ε) : x∈Ioo 0 εS := ⟨hx.1,hx.2.trans_le hεS'⟩
  have hDs : ∀ N≥N₀, ∀ x∈Ioo 0 ε, ContDiffAt ℝ ∞ (D N) x :=
    fun N hN x hx => hSmooth N hN x (hTime hx)
  have hDj : ∀ m : ℕ, ∃ B>0, ∀ N≥N₀, ∀ x∈Ioo 0 ε,
      ‖iteratedDeriv m (D N) x‖≤B*rho a m x/(N:ℝ) := by
    intro m
    obtain ⟨B,hB,hBB⟩ := hJet m
    exact ⟨B,hB,fun N hN x hx => hBB N hN x (hTime hx)⟩
  have hData (N : ℕ) (hN : N≥N₀) (x : ℝ) (hx : x∈Ioo 0 ε) :
      ∃ (R : ℂ → RHMatrix)
        (f : FiniteErrorContourL2 (Fin 2) JacobiExteriorContour.Piece P.length),
        EqOn R (fun z => 1+P.literalCauchy f z) P.errorContourᶜ ∧
        f=finiteErrorContourRealRightJumpCLM P.length (D N x)
          (P.contourIdentity+P.cauchyMinus (Fin 2) f) ∧
        let t : ℝ := x/(2*(N:ℝ)^2)
        let ht : (0:ℝ)≤t := div_nonneg hx.1.le (by positivity)
        EqOn R (jacobiFiniteErrorMatrix ha hb ht (N-1) r (Ψ x)
          (P.upperLens N) (P.lowerLens N)) (P.branchDomain N) := by
    have hp : 0<N := hN₀.trans_le hN
    have hn : N-1+1=N := Nat.sub_add_cancel (Nat.succ_le_of_lt hp)
    have hNr : (N:ℝ)≠0 := (Nat.cast_pos.mpr hp).ne'
    let t : ℝ := x/(2*(N:ℝ)^2)
    have ht : 0<t := div_pos hx.1 (by positivity)
    have hs : 2*((N-1+1:ℕ):ℝ)^2*t=x := by
      rw [hn]
      dsimp [t]
      field_simp [hNr]
    have hAttach' : P.HasRayAttachments (N-1+1) := by simpa only [hn] using hAttach N hp
    have hRep' : P.RepresentsSymbol (N-1+1) a b Ψ x (D N x) := by
      simpa only [hn] using hDRep N hN x (hTime hx)
    obtain ⟨R,f,hRep,hDen,hRaw⟩ := hC r ⟨hr,hrC⟩ P ht (N-1) Ψ (C x)
      (hRH x hx.1) hs hAttach' (D N x) hRep'
    refine ⟨R,f,hRep,hDen,?_⟩
    simpa only [JacobiExteriorContour.rawError,hn] using hRaw
  let R (N : ℕ) (x : ℝ) : ℂ → RHMatrix :=
    if h : N≥N₀ ∧ x∈Ioo 0 ε then (hData N h.1 x h.2).choose else 0
  let f (N : ℕ) (x : ℝ) : FiniteErrorContourL2 (Fin 2) JacobiExteriorContour.Piece P.length :=
    if h : N≥N₀ ∧ x∈Ioo 0 ε then (hData N h.1 x h.2).choose_spec.choose else 0
  have hAll (N : ℕ) (hN : N≥N₀) (x : ℝ) (hx : x∈Ioo 0 ε) :=
    (hData N hN x hx).choose_spec.choose_spec
  have hRep : ∀ N≥N₀, ∀ x∈Ioo 0 ε,
      EqOn (R N x) (fun z => 1+P.literalCauchy (f N x) z) P.errorContourᶜ := by
    intro N hN x hx
    simpa only [R,f,dite_eq_left (And.intro hN hx)] using (hAll N hN x hx).1
  have hDen : ∀ N≥N₀, ∀ x∈Ioo 0 ε, f N x =
      finiteErrorContourRealRightJumpCLM P.length (D N x)
        (P.contourIdentity+P.cauchyMinus (Fin 2) (f N x)) := by
    intro N hN x hx
    simpa only [R,f,dite_eq_left (And.intro hN hx)] using (hAll N hN x hx).2.1
  have hActual : ∀ N≥N₀, ∀ (x : ℝ) (hx : x∈Ioo 0 ε),
      let t : ℝ := x/(2*(N:ℝ)^2)
      let ht : (0:ℝ)≤t := div_nonneg hx.1.le (by positivity)
      ∀ z∈Metric.ball (0:ℂ) r, jacobiLocalCoordinate N z∈rhDomain →
        R N x z=jacobiFiniteErrorMatrix ha hb ht (N-1) r (Ψ x)
          (P.upperLens N) (P.lowerLens N) z := by
    intro N hN x hx
    dsimp only
    intro z hz hd
    have hh := (hAll N hN x hx).2.2 (Or.inl (Or.inl ⟨hz,hd⟩))
    simpa only [R,f,dite_eq_left (And.intro hN hx)] using hh
  obtain ⟨N₁,hN₁,hBound⟩ := hF r ⟨hr,hrF⟩ P D hDs hDj R f hRep hDen hActual
  intro j
  obtain ⟨B,hB,hBB⟩ := hBound j
  refine ⟨N₁,B,hB,fun N hN x hx => ?_⟩
  rw [finiteCorrection_jets_congr hσ N a b hx.1 j]
  exact hBB N hN x ⟨hx.1,by linarith [hx.2]⟩

end PainleveOrthogonalSymplectic
end
