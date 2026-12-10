import PainleveOrthogonalSymplectic.JacobiPhysicalEndpointFactorization
import PainleveOrthogonalSymplectic.JacobiPhysicalCauchySolutionIdentification
import PainleveOrthogonalSymplectic.JacobiFiniteCorrectionJets

/-! The final differentiated finite-rank calculation once the actual
physical Cauchy representation and the density equation have been proved. -/

open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Operator

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The differentiated finite-correction estimates from the physical
contour reduction. The time window precedes the right endpoint shape.
The input is the contour representation of the error, the density
equation and its agreement with the actual error on the left model
domain. -/
theorem modelRH_finiteCorrection_of_physical_cauchy_data_on_smaller_interval
    {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε → ∀ b : ℝ, ∀ hb : -1 < b, ∃ η > (0 : ℝ),
      ∀ r ∈ Ioo 0 η, ∀ (P : JacobiExteriorContour r) {N₀ : ℕ},
      ∀ D : ℕ → ℝ → FiniteErrorContourLInf P.length,
      (∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε', ContDiffAt ℝ ∞ (D N) x) →
      (∀ m : ℕ, ∃ B > 0, ∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε',
        ‖iteratedDeriv m (D N) x‖ ≤ B * rho a m x / (N : ℝ)) →
      ∀ (R : ℕ → ℝ → ℂ → RHMatrix)
        (f : ℕ → ℝ → FiniteErrorContourL2 (Fin 2) JacobiExteriorContour.Piece P.length),
      (∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε',
        EqOn (R N x) (fun z => 1 + P.literalCauchy (f N x) z) P.errorContourᶜ) →
      (∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε', f N x =
        finiteErrorContourRealRightJumpCLM P.length (D N x)
          (P.contourIdentity + P.cauchyMinus (Fin 2) (f N x))) →
      (∀ N ≥ N₀, ∀ (x : ℝ) (hx : x ∈ Ioo 0 ε'),
        let t : ℝ := x / (2 * (N : ℝ)^2)
        let ht : (0 : ℝ) ≤ t := div_nonneg hx.1.le (by positivity)
        ∀ z ∈ Metric.ball (0 : ℂ) r, jacobiLocalCoordinate N z ∈ rhDomain →
          R N x z = jacobiFiniteErrorMatrix ha hb ht (N-1) r (Ψ x)
            (P.upperLens N) (P.lowerLens N) z) →
      ∃ N₁ > N₀, ∀ m : ℕ, ∃ B > 0, ∀ N ≥ N₁, ∀ x ∈ Ioo 0 ε',
        |iteratedDeriv m (finiteJacobiRHSigmaCorrection
          (fun y => rhModelSigmaValue a y (C y)) N a b) x| ≤ B * rho a (m+1) x / (N : ℝ) := by
  obtain ⟨ε,hε,hε₁,hFinite⟩ := modelRH_finiteCorrection_jets_of_endpoint_factorization
    (ι := ℕ) ha hModel
  refine ⟨ε,hε,hε₁,?_⟩
  intro ε' hε' hle b hb
  obtain ⟨η,hη,hEndpoint⟩ := JacobiExteriorContour.exists_fixed_radius_standardTime_endpoint_factorization
    ha hb hModel
  refine ⟨η,hη,?_⟩
  intro r hr P N₀ D hSmooth hJet R f hRep hD hActual
  obtain ⟨N₁,hN₁,hRdiff,hRjet⟩ :=
    P.exists_rank_error_zero_jets_of_density_equation ha (hle.trans hε₁) D hSmooth hJet R f hRep hD
  let s := Ioo 0 ε'
  let rank' (i : ℕ) := max N₁ i
  have hLoad (i : ℕ) : N₁ ≤ rank' i := le_max_left _ _
  have hLoadId (i : ℕ) (hi : N₁ ≤ i) : rank' i = i := max_eq_right hi
  let n' (i : ℕ) := rank' i - 1
  have hRank' (i : ℕ) : n' i + 1 = rank' i :=
    Nat.sub_add_cancel ((Nat.succ_le_of_lt ((Nat.zero_le N₀).trans_lt hN₁)).trans (hLoad i))
  let τ (i : ℕ) (x : ℝ) : ℝ := x / (2 * ((n' i + 1 : ℕ) : ℝ)^2)
  have hτ (i : ℕ) (x : ℝ) (hx : 0 < x) : 0 ≤ τ i x := by dsimp [τ]; positivity
  let g (i : ℕ) (x : ℝ) := jacobiEndpointGaugeAtZero (n' i + 1) a (τ i x)
  let Y (i : ℕ) (x : ℝ) : RHMatrix :=
    if hx : 0 < x then jacobiFIKMatrix ha hb (hτ i x hx) (n' i) 0 else 0
  let U (i : ℕ) (x : ℝ) := R (rank' i) x 0
  have hFactor (i : ℕ) (x : ℝ) (hx : x ∈ s) :
      ∃ Q : RHMatrix, HasDerivAt C (rhSigma3Conjugate Q) x ∧
        Y i x = rhDiagonal ((4:ℂ)^(n' i+1))⁻¹ ((4:ℂ)^(n' i+1)) * U i x *
          jacobiEndpointPrefactorAtZero (n' i+1) a b * Q * rhDiagonal (g i x) (g i x)⁻¹ := by
    obtain ⟨F,hF,hFE,Q,_,hQ,hFact⟩ := hEndpoint r hr P (n' i) x hx.1
    have hN := hN₁.le.trans (hLoad i)
    have hRcont : ContinuousAt (R (rank' i) x) 0 := by
      have hC := (P.analyticOnNhd_literalCauchy (f (rank' i) x) 0
        P.zero_notMem_errorContour).continuousAt
      apply (continuousAt_const.add hC).congr
      filter_upwards [P.isCompact_errorContour.isClosed.isOpen_compl.mem_nhds
        P.zero_notMem_errorContour] with z hz
      exact (hRep _ hN x hx hz).symm
    have hZero : F 0 = U i x := by
      apply JacobiExteriorContour.eq_at_zero_of_agree_on_left_model_domain
        (Nat.succ_pos (n' i)) hr.1 (hF 0 (Metric.mem_ball_self hr.1)).continuousAt hRcont
      intro z hz hzD
      change jacobiLocalCoordinate (n' i + 1) z ∈ rhDomain at hzD
      rw [hFE z hz hzD]
      have hRk : jacobiLocalCoordinate (rank' i) z ∈ rhDomain := (hRank' i) ▸ hzD
      have h := hActual (rank' i) hN x hx z hz hRk
      change jacobiFiniteErrorMatrix ha hb (hτ i x hx.1) (n' i) r (Ψ x)
        (P.upperLens (n' i + 1)) (P.lowerLens (n' i + 1)) z = R (rank' i) x z
      rw [show P.upperLens (n' i + 1) = P.upperLens (rank' i) from congrArg P.upperLens (hRank' i),
        show P.lowerLens (n' i + 1) = P.lowerLens (rank' i) from congrArg P.lowerLens (hRank' i)]
      let time : ℝ := x / (2 * (rank' i : ℝ)^2)
      have hTime : 0 ≤ time := div_nonneg hx.1.le (by positivity)
      have hTimeEq : τ i x = time := by simp only [τ,time,hRank' i]
      let eval (t : ℝ) : RHMatrix := if ht : 0 ≤ t then
        jacobiFiniteErrorMatrix ha hb ht (n' i) r (Ψ x) (P.upperLens (rank' i)) (P.lowerLens (rank' i)) z
        else 0
      calc
        _ = eval (τ i x) := (dite_eq_left (hτ i x hx.1)).symm
        _ = eval time := congrArg eval hTimeEq
        _ = R (rank' i) x z := (dite_eq_left hTime).trans h.symm
    refine ⟨Q,hQ,?_⟩
    simpa only [Y,dite_eq_left hx.1,g,τ,hZero] using hFact
  classical
  let Q (i : ℕ) (x : ℝ) := if hx : x ∈ s then (hFactor i x hx).choose else 0
  have hQ (i : ℕ) (x : ℝ) (hx : x ∈ s) :
      deriv C x = rhSigma3Conjugate (Q i x) :=
    ((hFactor i x hx).choose_spec.1.deriv).trans (by simp only [Q,dite_eq_left hx])
  have hY (i : ℕ) (x : ℝ) (hx : 0 < x) :
      Y i x = jacobiFIKMatrix ha hb (hτ i x hx) (n' i) 0 := by
    simp only [Y,dite_eq_left hx]
  have hFac (i : ℕ) (x : ℝ) (hx : x ∈ s) :
      Y i x = rhDiagonal ((4:ℂ)^(n' i+1))⁻¹ ((4:ℂ)^(n' i+1)) * U i x *
          jacobiEndpointPrefactorAtZero (n' i+1) a b * Q i x * rhDiagonal (g i x) (g i x)⁻¹ := by
    simpa only [Q,dite_eq_left hx] using (hFactor i x hx).choose_spec.2
  have hDiff (i : ℕ) (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (U i) x :=
    (hRdiff _ (hLoad i)).contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hJets (m : ℕ) : ∃ K > 0, ∀ (i : ℕ), ∀ x ∈ s,
      ‖iteratedDeriv m (fun y => U i y-1) x‖ ≤ K * rho a m x / ((n' i+1:ℕ):ℝ) := by
    obtain ⟨K,hK,hKB⟩ := hRjet m
    exact ⟨K,hK,fun i x hx => by simpa only [hRank' i] using hKB (rank' i) (hLoad i) x hx⟩
  have hB := hFinite b hb n' s isOpen_Ioo (fun _ hx => ⟨hx.1,hx.2.trans_le hle⟩) Y U Q g hY
    (fun i x _ => jacobiEndpointGaugeAtZero_ne_zero (Nat.succ_pos (n' i)) a _)
    hQ hFac hDiff hJets
  refine ⟨N₁,hN₁,fun m => ?_⟩
  obtain ⟨K,hK,hKB⟩ := hB m
  refine ⟨K,hK,fun N hN x hx => ?_⟩
  simpa only [hRank' N,hLoadId N hN] using hKB N x hx


/-- The original receiver, obtained by taking the full permitted window. -/
theorem modelRH_finiteCorrection_of_physical_cauchy_data
    {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∀ b : ℝ, ∀ hb : -1 < b, ∃ η > (0 : ℝ),
      ∀ r ∈ Ioo 0 η, ∀ (P : JacobiExteriorContour r) {N₀ : ℕ},
      ∀ D : ℕ → ℝ → FiniteErrorContourLInf P.length,
      (∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε, ContDiffAt ℝ ∞ (D N) x) →
      (∀ m : ℕ, ∃ B > 0, ∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε,
        ‖iteratedDeriv m (D N) x‖ ≤ B * rho a m x / (N : ℝ)) →
      ∀ (R : ℕ → ℝ → ℂ → RHMatrix)
        (f : ℕ → ℝ → FiniteErrorContourL2 (Fin 2) JacobiExteriorContour.Piece P.length),
      (∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε,
        EqOn (R N x) (fun z => 1 + P.literalCauchy (f N x) z) P.errorContourᶜ) →
      (∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε, f N x =
        finiteErrorContourRealRightJumpCLM P.length (D N x)
          (P.contourIdentity + P.cauchyMinus (Fin 2) (f N x))) →
      (∀ N ≥ N₀, ∀ (x : ℝ) (hx : x ∈ Ioo 0 ε),
        let t : ℝ := x / (2 * (N : ℝ)^2)
        let ht : (0 : ℝ) ≤ t := div_nonneg hx.1.le (by positivity)
        ∀ z ∈ Metric.ball (0 : ℂ) r, jacobiLocalCoordinate N z ∈ rhDomain →
          R N x z = jacobiFiniteErrorMatrix ha hb ht (N-1) r (Ψ x)
            (P.upperLens N) (P.lowerLens N) z) →
      ∃ N₁ > N₀, ∀ m : ℕ, ∃ B > 0, ∀ N ≥ N₁, ∀ x ∈ Ioo 0 ε,
        |iteratedDeriv m (finiteJacobiRHSigmaCorrection
          (fun y => rhModelSigmaValue a y (C y)) N a b) x| ≤ B * rho a (m+1) x / (N : ℝ) := by
  obtain ⟨ε,hε,hε₁,h⟩ :=
    modelRH_finiteCorrection_of_physical_cauchy_data_on_smaller_interval ha hModel
  exact ⟨ε,hε,hε₁,h ε hε le_rfl⟩

end PainleveOrthogonalSymplectic
