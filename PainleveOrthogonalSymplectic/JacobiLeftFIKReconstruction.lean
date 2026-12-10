import PainleveOrthogonalSymplectic.JacobiLocalParametrix
import PainleveOrthogonalSymplectic.JacobiLensOpening
import PainleveOrthogonalSymplectic.JacobiFIKHardEdgeIdentity
import PainleveOrthogonalSymplectic.JacobiEndpointEntryProduct
import PainleveOrthogonalSymplectic.RHModelLaxTime
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The actual finite FIK hard-edge reconstruction from a local factorization
of the opened matrix. Endpoint removability and finite-error estimates are
separate premises, not conclusions of this transport module. -/

open Filter Set SymplecticOrthogonal
open scoped Topology Matrix Matrix.Norms.Operator
open private tendsto_jacobiLensGauge tendsto_jacobiLensDecay continuous_rhLower from
  PainleveOrthogonalSymplectic.JacobiLensOpening
open private upperHalfPlane_nhdsWithin_neBot from PainleveOrthogonalSymplectic.JacobiFIKUpperTrace
set_option backward.isDefEq.respectTransparency false

namespace PainleveOrthogonalSymplectic
noncomputable section

private theorem jacobi_upper_undo_cancel {p e : ℂ} (hp : p≠0) (he : e≠0) (d : ℂ) :
    (rhDiagonal (e⁻¹*p⁻¹) (e*p)*rhLower (-d)) *
      (rhLower d*rhDiagonal p p⁻¹*rhDiagonal e e⁻¹) = (1:RHMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhDiagonal,rhLower,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp
  all_goals ring

/-- Any two continuous origin prefactors of the same actual model have the
same value at zero. Cancellation uses the determinant-one explicit factor. -/
theorem rhOrigin_prefactor_zero_unique {a x : ℝ} {A B : ℂ → RHMatrix}
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0)
    (hEq : ∀ᶠ z in 𝓝[rhDomain] (0:ℂ), A z*rhOriginFactor a x z = B z*rhOriginFactor a x z) :
    A 0=B 0 := by
  have hNe : NeBot (𝓝[rhDomain] (0:ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (dense_rhDomain 0)
  have _ := hNe
  have hEq' : A =ᶠ[𝓝[rhDomain] (0:ℂ)] B := by
    filter_upwards [hEq,self_mem_nhdsWithin] with z hz hzd
    have hdet : IsUnit (rhOriginFactor a x z).det := by rw [det_rhOriginFactor a x hzd.1]; exact isUnit_one
    have hh := congrArg (fun M:RHMatrix => M*(rhOriginFactor a x z)⁻¹) hz
    simpa only [mul_assoc,Matrix.mul_nonsing_inv _ hdet,mul_one] using hh
  exact tendsto_nhds_unique (hA.tendsto.mono_left nhdsWithin_le_nhds)
    ((hB.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq'.symm)

/-- The actual time-Lax residue agrees with the residue of any supplied
smooth origin family. This exposes the origin normalization hidden by the
existential formulation of the global time-Lax theorem. -/
theorem ModelRH.hasDerivAt_coefficient_of_origin_family
    {a x R : ℝ} (ha : -1<a) (hx : 0<x) (hR : 0<R)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ y>(0:ℝ), ModelRH a y (Ψ y) (C y))
    {B : ℝ → ℂ → RHMatrix} {Bx : ℂ → RHMatrix}
    (hfac : ∀ z∈rhDomain ∩ Metric.ball 0 R,
      (fun y => Ψ y z) =ᶠ[𝓝 x] (fun y => B y z*rhOriginFactor a y z))
    (hB : ∀ z∈rhDomain ∩ Metric.ball 0 R, HasDerivAt (fun y => B y z) (Bx z) x)
    (hB0 : AnalyticAt ℂ (B x) 0) (hBx0 : AnalyticAt ℂ Bx 0) :
    HasDerivAt C (rhSigma3Conjugate (B x 0*rhUpper (rhOriginCauchy a x 0))) x := by
  obtain ⟨Q,hQ,hC,hTime⟩ := ModelRH.time_lax_of_family ha hx hModel
  let D := rhSigma3Conjugate Q
  let Ψx (z:ℂ) := z⁻¹ • (D*Ψ x z)
  have hLim := tendsto_scaled_rhQuotient_at_origin hx hR hfac hB
    (fun z hz => hTime z hz.1) hB0 hBx0
  have hConst : (fun z => z • rhQuotient (Ψx z) (Ψ x z)) =ᶠ[𝓝[rhDomain] (0:ℂ)]
      (fun _ => D) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hdet := (hModel x hx).det_eq_one hz
    simp only [Ψx,rhQuotient,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ hz.1,one_smul,
      mul_assoc,Matrix.mul_adjugate,hdet,one_smul,mul_one]
  have hNe : NeBot (𝓝[rhDomain] (0:ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (dense_rhDomain 0)
  have _ := hNe
  have hD : D = rhSigma3Conjugate (B x 0*rhUpper (rhOriginCauchy a x 0)) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hConst.symm) hLim
  rwa [← hD]

/-- The coefficient derivative is the conjugated residue of every actual
origin prefactor, independently of the choice in `ModelRH.origin`. -/
theorem ModelRH.hasDerivAt_coefficient_of_origin_prefactor
    {a x δ : ℝ} (ha : -1<a) (hx : 0<x) (hδ : 0<δ)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ y>(0:ℝ), ModelRH a y (Ψ y) (C y))
    {A : ℂ → RHMatrix} (hA : AnalyticOnNhd ℂ A (Metric.ball 0 δ))
    (hfacA : ∀ z∈rhDomain ∩ Metric.ball 0 δ, Ψ x z=A z*rhOriginFactor a x z) :
    HasDerivAt C (rhSigma3Conjugate (A 0*rhUpper (rhOriginCauchy a x 0))) x := by
  let : Fact (0<(2*Real.pi:ℝ)) := ⟨Real.two_pi_pos⟩
  obtain ⟨A₀,hA₀,hA₀det,hMatch⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  have hR : (0:ℝ)<1/2 := by norm_num
  have hR1 : (1/2:ℝ)<1 := by norm_num
  obtain ⟨Δ,hRep⟩ := exists_matrixCircleMatchingDefectFamily
    (T := 2*Real.pi) ha hR hR1 hA₀
  let e (y:ℝ) := matrixCircleTimeDensity (Δ y)
  have hD := contDiffOn_matrixCircleLInf_actualMatchingDefect ha hR hR1 hA₀ hRep
  have hBij := matchingCircleEquationOperator_bijective ha hR hR1 hA₀ hA₀det hMatch Δ hRep
  have he : HasDerivAt e (deriv e x) x :=
    ((contDiffAt_matrixCircleTimeDensity_of_bijective
      (hD.contDiffAt (Ioi_mem_nhds hx)) (hBij x hx)).differentiableAt (by simp)).hasDerivAt
  let B (y:ℝ) (z:ℂ) : RHMatrix :=
    (1+rhCircleCauchyEvaluationCLM (2*Real.pi) (1/2) z (e y))*A₀ z
  let Bx (z:ℂ) : RHMatrix :=
    rhCircleCauchyEvaluationCLM (2*Real.pi) (1/2) z (deriv e x)*A₀ z
  have hOrigin (y:ℝ) (hy:0<y) (z:ℂ) (hz:z∈rhDomain) (hzR:‖z‖<1/2) :
      Ψ y z=B y z*rhOriginFactor a y z := by
    obtain ⟨Φ,hΦ,hi,_⟩ := exists_modelRH_of_matching_defect_with_evaluation
      ha hR hR1 hA₀ hA₀det hMatch Δ hRep y hy
    rw [(hModel y hy).function_unique hΦ,hi z hz hzR]
    simp only [B,e,mul_assoc]
  have hBd (z:ℂ) : HasDerivAt (fun y => B y z) (Bx z) x :=
    ((((rhCircleCauchyEvaluationCLM (2*Real.pi) (1/2) z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x he).const_add 1).mul_const (A₀ z)
  have h0sphere : (0:ℂ)∈(Metric.sphere (0:ℂ) (1/2:ℝ))ᶜ := by simp
  have hA₀0 := hA₀ 0 (by simp : (0:ℂ)∈Metric.ball 0 (1:ℝ))
  have hB0 : AnalyticAt ℂ (B x) 0 :=
    (analyticAt_const.add (analyticOnNhd_rhCircleCauchyEvaluationCLM hR (e x) 0 h0sphere)).mul hA₀0
  have hBx0 : AnalyticAt ℂ Bx 0 :=
    (analyticOnNhd_rhCircleCauchyEvaluationCLM hR (deriv e x) 0 h0sphere).mul hA₀0
  have hCoeff := ModelRH.hasDerivAt_coefficient_of_origin_family ha hx hR hModel
    (B := B) (Bx := Bx) (fun z hz => eventually_of_mem (Ioi_mem_nhds hx)
      (fun y hy => hOrigin y hy z hz.1 (by simpa only [Metric.mem_ball,dist_zero_right] using hz.2)))
    (fun z hz => hBd z) hB0 hBx0
  have hAB : A 0=B x 0 := by
    apply rhOrigin_prefactor_zero_unique (hA 0 (Metric.mem_ball_self hδ)).continuousAt hB0.continuousAt
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) hδ),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) hR)] with z hz hzδ hzR
    exact (hfacA z ⟨hz,hzδ⟩).symm.trans (hOrigin x hx z hz
      (by simpa only [Metric.mem_ball,dist_zero_right] using hzR))
  rwa [← hAB] at hCoeff

/-- Undoing the actual upper lens recovers the actual FIK trace from any
verified upper local product trace. Only the local product, rather than a
particular inverse definition of the error, is needed. -/
theorem jacobiFIKUpperTrace_eq_of_local_product_trace
    {a b t w : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    (hw : w∈Ioo (0:ℝ) 1) (upper lower : Set ℂ) {R P : ℂ → RHMatrix}
    {Ru Pu : RHMatrix}
    (hUpper : ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ), z∈upper)
    (hR : Tendsto R (𝓝[{z:ℂ | 0<z.im}] (w:ℂ)) (𝓝 Ru))
    (hP : Tendsto P (𝓝[{z:ℂ | 0<z.im}] (w:ℂ)) (𝓝 Pu))
    (hProduct : ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ),
      jacobiLensS ha hb ht n upper lower z = R z*P z) :
    jacobiFIKUpperTrace ha hb ht n w =
      rhDiagonal ((4:ℂ)^(n+1))⁻¹ ((4:ℂ)^(n+1)) * Ru * Pu *
        jacobiLocalUpperUndoValue (n+1) a b t w := by
  let N : ℕ := n+1
  let p : ℂ := jacobiPhiCut w true
  let e : ℂ := Real.exp (t/(2*w))
  let d : ℂ := (p^(2*N))⁻¹/(jacobiWeight a b w:ℂ)
  let B : RHMatrix := rhDiagonal ((4:ℂ)^N) ((4:ℂ)^N)⁻¹
  let L : RHMatrix := rhDiagonal ((4:ℂ)^N)⁻¹ ((4:ℂ)^N)
  let Y := jacobiFIKUpperTrace ha hb ht n w
  have hp : p≠0 := by
    intro h
    have hh := jacobiPhiCut_product hw
    rw [show jacobiPhiCut w true=p from rfl,h,zero_mul] at hh
    exact zero_ne_one hh
  have he : e≠0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hPhase : Tendsto jacobiLensPhase (𝓝[{z:ℂ | 0<z.im}] (w:ℂ)) (𝓝 p) := by
    apply (jacobiPhi_boundary hw).1.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (jacobiLensPhase_eq_jacobiPhi (Or.inl (ne_of_gt hz))).symm
  have hGauge := tendsto_jacobiLensGauge (N := N) (t := t)
    (tendsto_id.mono_left nhdsWithin_le_nhds) hPhase
    (Complex.ofReal_ne_zero.mpr hw.1.ne') hp
  have hDecay := tendsto_jacobiLensDecay (a := a) (b := b) hw N nhdsWithin_le_nhds hPhase hp
  have hLower := continuous_rhLower.continuousAt.tendsto.comp hDecay.neg
  have hY := tendsto_jacobiFIKMatrix_upperTrace ha hb ht n hw
  have hS : Tendsto (jacobiLensS ha hb ht n upper lower)
      (𝓝[{z:ℂ | 0<z.im}] (w:ℂ))
      (𝓝 (B*Y*jacobiLensGauge N t (w:ℂ) p*rhLower (-d))) := by
    apply (((hY.const_mul B).mul hGauge).mul hLower).congr'
    filter_upwards [hUpper] with z hz
    simp only [jacobiLensS,ite_eq_left hz,jacobiLensT,B,N,Function.comp_apply,id_eq]
  have hRP : Tendsto (jacobiLensS ha hb ht n upper lower)
      (𝓝[{z:ℂ | 0<z.im}] (w:ℂ)) (𝓝 (Ru*Pu)) :=
    (hR.mul hP).congr' (hProduct.mono (fun z hz => hz.symm))
  have _ := upperHalfPlane_nhdsWithin_neBot w
  have hEq := tendsto_nhds_unique hS hRP
  have hExp : Complex.exp ((t:ℂ)/(2*(w:ℂ))) = e := by
    rw [show (t:ℂ)/(2*(w:ℂ)) = ((t/(2*w):ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
  have hG : jacobiLensGauge N t (w:ℂ) p = rhDiagonal (e⁻¹*(p^N)⁻¹) (e*p^N) := by
    simp only [jacobiLensGauge,neg_div,Complex.exp_neg,hExp]
  have hd : (((w^a*(1-w)^b:ℝ):ℂ)*(p^N)^2)⁻¹ = d := by
    dsimp [d,jacobiWeight]
    rw [mul_inv,div_eq_mul_inv,
      show (p^N)^2=p^(2*N) by rw [← pow_mul,Nat.mul_comm]]
    ring
  have hUndo : jacobiLocalUpperUndoValue N a b t w =
      rhLower d*rhDiagonal (p^N) (p^N)⁻¹*rhDiagonal e e⁻¹ := by
    rw [jacobiLocalUpperUndoValue,show jacobiPhiCut w true=p from rfl,hd]
  have hCancel : (jacobiLensGauge N t (w:ℂ) p*rhLower (-d))*
      jacobiLocalUpperUndoValue N a b t w = 1 := by
    rw [hG,hUndo]
    exact jacobi_upper_undo_cancel (pow_ne_zero N hp) he d
  have hLB : L*B=1 := by
    have hn : (4:ℂ)^N≠0 := pow_ne_zero N (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L,B,rhDiagonal,Matrix.mul_apply,Fin.sum_univ_two,hn]
  have hh := congrArg (fun A:RHMatrix => L*A*jacobiLocalUpperUndoValue N a b t w) hEq
  have hLeft : L*(B*Y*jacobiLensGauge N t (w:ℂ) p*rhLower (-d))*
      jacobiLocalUpperUndoValue N a b t w = Y := by
    calc
      _ = (L*B)*Y*((jacobiLensGauge N t (w:ℂ) p*rhLower (-d))*jacobiLocalUpperUndoValue N a b t w) := by noncomm_ring
      _ = Y := by rw [hLB,hCancel,one_mul,mul_one]
  rw [hLeft] at hh
  simpa only [L,N,mul_assoc] using hh

/-- Equation (162) for the actual FIK upper trace, obtained from the checked
local model and the supplied actual opened-matrix product near the upper cut. -/
theorem jacobiFIK_upper162_of_local_product
    {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (hModel : ModelRH a (2*((n+1:ℕ):ℝ)^2*t) Ψ C)
    (upper lower : Set ℂ) {R : ℂ → RHMatrix} {Rcut : ℝ → RHMatrix}
    (hUpper : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ), z∈upper)
    (hRtrace : ∀ᶠ w : ℝ in 𝓝[>] 0,
      Tendsto R (𝓝[{z:ℂ | 0<z.im}] (w:ℂ)) (𝓝 (Rcut w)))
    (hProduct : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ),
        jacobiLensS ha hb ht n upper lower z = R z*jacobiLocalParametrix (n+1) a b Ψ z) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ M : RHMatrix,
      rhTrace Ψ 1 (-(jacobiHardEdgeRadius (n+1) w:ℂ)) false M ∧
      let p := rhPhase ((a-1)/2)
      let W := ((inverseJacobiWeight a b t w ^ (-1/2:ℝ):ℝ):ℂ)
      jacobiFIKUpperTrace ha hb ht n w =
        rhDiagonal ((4:ℂ)^(n+1))⁻¹ ((4:ℂ)^(n+1)) * Rcut w *
          jacobiLocalAnalyticPrefactor (n+1) a b (w:ℂ) * M *
          rhDiagonal p p⁻¹ * rhLower 1 * rhDiagonal W W⁻¹ := by
  have hLocal := jacobiLocalParametrix_upper_reconstruction (Nat.succ_pos n) b t hModel
  have hsmall : ∀ᶠ w : ℝ in 𝓝[>] 0, w∈Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with w hw hw1
    exact ⟨hw,hw1⟩
  filter_upwards [hLocal,hUpper,hRtrace,hProduct,hsmall] with w hLocal hUpper hRtrace hProduct hw
  obtain ⟨M,U,hM,hU,hUndo⟩ := hLocal
  refine ⟨M,hM,?_⟩
  dsimp only
  have hY := jacobiFIKUpperTrace_eq_of_local_product_trace ha hb ht n hw upper lower hUpper hRtrace hU hProduct
  calc
    _ = rhDiagonal ((4:ℂ)^(n+1))⁻¹ ((4:ℂ)^(n+1)) * Rcut w *
        (U*jacobiLocalUpperUndoValue (n+1) a b t w) := by simpa only [mul_assoc] using hY
    _ = _ := by rw [hUndo,jacobiHardEdgeWeightInverseHalf_eq_weight hw]; simp only [mul_assoc]

/-- The actual analytic left prefactor at zero agrees with the corrected
endpoint block used by the quantitative correction receiver. -/
theorem jacobiLocalAnalyticPrefactor_zero_eq_endpoint (N : ℕ) (a b : ℝ) :
    jacobiLocalAnalyticPrefactor N a b 0 = jacobiEndpointPrefactorAtZero N a b := by
  rw [jacobiLocalAnalyticPrefactor_zero, jacobiEndpointPrefactorAtZero,
    jacobiEndpointPrefactor_eq_original_order]
  have hS : (jacobiInverseSzegoInfinity a b)⁻¹ = (((2:ℝ)^(-(a+b)):ℝ):ℂ) := by
    rw [jacobiInverseSzegoInfinity_eq, Real.rpow_neg (by norm_num : (0:ℝ)≤2), Complex.ofReal_inv]
  rw [hS]
  have hSi : jacobiInverseSzegoInfinity a b = (((2:ℝ)^(-(a+b)):ℝ):ℂ)⁻¹ := by rw [← hS,inv_inv]
  rw [hSi]
  have hMix : jacobiLocalMixMinus=jacobiEndpointRotation := by
    simp only [jacobiLocalMixMinus,jacobiEndpointRotation,Complex.ofReal_inv]
  rw [hMix]
  have hInner :
      (!![0, (Real.sqrt (2*(N:ℝ)):ℂ)⁻¹;
        -(Real.sqrt (2*(N:ℝ)):ℂ), Complex.I*((a+b:ℝ):ℂ)*(Real.sqrt (2*(N:ℝ)):ℂ)⁻¹] : RHMatrix) =
      jacobiEndpointInnerBlock (Complex.I*(a+b))*
        rhDiagonal (Real.sqrt (2*(N:ℝ)):ℂ) (Real.sqrt (2*(N:ℝ)):ℂ)⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jacobiEndpointInnerBlock,rhDiagonal,Matrix.mul_apply,Fin.sum_univ_two]
  rw [hInner]
  have hParity : rhDiagonal ((-1:ℂ)^N) ((-1:ℂ)^N) = ((-1:ℂ)^N) • (1:RHMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  rw [hParity]
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,mul_assoc]

/-- Equations (162) and (167) for the actual finite FIK endpoint, conditional
only on the supplied local error traces/product and its continuous extension.
The limiting right scalar and endpoint prefactor are exactly the ones consumed
by the finite-correction jet theorem. -/
theorem jacobiFIK_zero_factorization_of_local_product
    {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0<t) (n : ℕ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (hModel : ModelRH a (2*((n+1:ℕ):ℝ)^2*t) Ψ C)
    (upper lower : Set ℂ) {R : ℂ → RHMatrix} {Rcut : ℝ → RHMatrix}
    (hRzero : ContinuousAt Rcut 0)
    (hUpper : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ), z∈upper)
    (hRtrace : ∀ᶠ w : ℝ in 𝓝[>] 0,
      Tendsto R (𝓝[{z:ℂ | 0<z.im}] (w:ℂ)) (𝓝 (Rcut w)))
    (hProduct : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ),
        jacobiLensS ha hb ht.le n upper lower z = R z*jacobiLocalParametrix (n+1) a b Ψ z) :
    ∃ Q : RHMatrix, Q.det=1 ∧
      jacobiFIKMatrix ha hb ht.le n 0 =
        rhDiagonal ((4:ℂ)^(n+1))⁻¹ ((4:ℂ)^(n+1)) * Rcut 0 *
          jacobiEndpointPrefactorAtZero (n+1) a b * Q *
          rhDiagonal (jacobiEndpointGaugeAtZero (n+1) a t) (jacobiEndpointGaugeAtZero (n+1) a t)⁻¹ := by
  have h162 := jacobiFIK_upper162_of_local_product ha hb ht.le n hModel upper lower hUpper hRtrace hProduct
  have hE : ContinuousAt (fun w:ℝ => jacobiLocalAnalyticPrefactor (n+1) a b (w:ℂ)) 0 :=
    (analyticAt_jacobiLocalAnalyticPrefactor_zero (n+1) a b).continuousAt.comp_of_eq
      (Complex.continuous_ofReal.continuousAt : ContinuousAt Complex.ofReal (0:ℝ)) (by rfl)
  obtain ⟨Q,hQ,hFactor⟩ := jacobiFIK_zero_factorization_of_upperTrace ha hb ht n hModel hRzero hE h162
  refine ⟨Q,hQ,?_⟩
  simpa only [Complex.ofReal_zero,jacobiLocalAnalyticPrefactor_zero_eq_endpoint,jacobiEndpointGaugeAtZero] using hFactor

/-- The (167) factor uses the very same origin `Q` whose conjugation is the
actual coefficient derivative; arbitrary origin choices have been eliminated. -/
theorem jacobiFIK_zero_factorization_with_derivative_of_upperTrace
    {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0<t) (n : ℕ)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    {R E : ℝ → RHMatrix} (hModel : ∀ y>(0:ℝ), ModelRH a y (Ψ y) (C y))
    (hR : ContinuousAt R 0) (hE : ContinuousAt E 0)
    (h162 : ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ M : RHMatrix,
      rhTrace (Ψ (2*((n+1:ℕ):ℝ)^2*t)) 1 (-(jacobiHardEdgeRadius (n+1) w:ℂ)) false M ∧
      let p := rhPhase ((a-1)/2)
      let W := ((inverseJacobiWeight a b t w ^ (-1/2:ℝ):ℝ):ℂ)
      jacobiFIKUpperTrace ha hb ht.le n w =
        rhDiagonal ((4:ℂ)^(n+1))⁻¹ ((4:ℂ)^(n+1)) * R w * E w * M *
          rhDiagonal p p⁻¹ * rhLower 1 * rhDiagonal W W⁻¹) :
    ∃ Q : RHMatrix, Q.det=1 ∧
      HasDerivAt C (rhSigma3Conjugate Q) (2*((n+1:ℕ):ℝ)^2*t) ∧
      jacobiFIKMatrix ha hb ht.le n 0 =
        rhDiagonal ((4:ℂ)^(n+1))⁻¹ ((4:ℂ)^(n+1)) * R 0 * E 0 * Q *
          rhDiagonal (jacobiEndpointGaugeAtZero (n+1) a t) (jacobiEndpointGaugeAtZero (n+1) a t)⁻¹ := by
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  let x : ℝ := 2 * (N : ℝ) ^ 2 * t
  have hx : 0 < x := by dsimp [x]; positivity
  let p := rhPhase ((a - 1) / 2)
  let L := rhDiagonal ((4 : ℂ) ^ N)⁻¹ (4 ^ N)
  let r := jacobiHardEdgeRadius N
  let d := -Complex.I * (((2 * (N : ℝ)) ^ a * Real.exp (t / 6) : ℝ) : ℂ)
  obtain ⟨δ, A, hδ, hA, hdet, hΨ0⟩ := (hModel x hx).origin
  have hA0 : 0 ∈ Metric.ball (0 : ℂ) δ := Metric.mem_ball_self hδ
  let Q := A 0 * rhUpper (rhOriginCauchy a x 0)
  refine ⟨Q, ?_, ?_, ?_⟩
  · simp [Q, Matrix.det_mul, hdet _ hA0, det_rhUpper]
  · exact ModelRH.hasDerivAt_coefficient_of_origin_prefactor ha hx hδ hModel hA hΨ0
  have hr := tendsto_jacobiHardEdgeRadius_zero_right N hN
  have hξ : Tendsto (fun w => -(r w : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, neg_zero, Function.comp_apply] using
      (((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (hr.mono_right nhdsWithin_le_nhds)).neg)
  have hAcont := (hA _ hA0).continuousAt.tendsto.comp hξ
  have hLRE := ((tendsto_const_nhds (x := L)).mul
    (hR.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).mul
      (hE.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hQ := tendsto_jacobiHardEdge_modelBoundary_matching (b := b) hN ha ht
  have hprod := (hLRE.mul hAcont).mul hQ
  have hsmall : ∀ᶠ w : ℝ in 𝓝[>] 0, w ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with w hw hw₁
    exact ⟨hw, hw₁⟩
  have hrad : ∀ᶠ w : ℝ in 𝓝[>] 0, r w < δ :=
    (hr.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hδ)
  have hEq : Tendsto (jacobiFIKUpperTrace ha hb ht.le n) (𝓝[>] 0)
      (𝓝 (L * R 0 * E 0 * A 0 * (rhUpper (rhOriginCauchy a x 0) * rhDiagonal d d⁻¹))) := by
    refine hprod.congr' ?_
    filter_upwards [hsmall, hrad, h162] with w hw hrd hw162
    obtain ⟨M, hM, hY⟩ := hw162
    dsimp only at hY
    have hM_eq := eq_rhOriginLowerBoundary_of_trace ha hx.le (jacobiHardEdgeRadius_pos hN hw.1)
      hrd hA hΨ0 hM
    rw [hM_eq, ← jacobiHardEdgeWeightInverseHalf_eq_weight hw] at hY
    simpa only [L, r, Function.comp_apply, mul_assoc] using hY.symm
  have hfinal := tendsto_nhds_unique (tendsto_jacobiFIKUpperTrace_zero ha hb ht n) hEq
  simpa only [Q, L, d, jacobiEndpointGaugeAtZero, mul_assoc] using hfinal


/-- End-to-end actual hard-edge factorization from the opened local error,
including the exact coefficient derivative residue required by the correction
jet receiver. Continuous endpoint extension and full upper traces are inputs. -/
theorem jacobiFIK_zero_factorization_with_derivative_of_local_product
    {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0<t) (n : ℕ)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ y>(0:ℝ), ModelRH a y (Ψ y) (C y))
    (upper lower : Set ℂ) {R : ℂ → RHMatrix} {Rcut : ℝ → RHMatrix}
    (hRzero : ContinuousAt Rcut 0)
    (hUpper : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ), z∈upper)
    (hRtrace : ∀ᶠ w : ℝ in 𝓝[>] 0,
      Tendsto R (𝓝[{z:ℂ | 0<z.im}] (w:ℂ)) (𝓝 (Rcut w)))
    (hProduct : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ),
        jacobiLensS ha hb ht.le n upper lower z =
          R z*jacobiLocalParametrix (n+1) a b (Ψ (2*((n+1:ℕ):ℝ)^2*t)) z) :
    ∃ Q : RHMatrix, Q.det=1 ∧
      HasDerivAt C (rhSigma3Conjugate Q) (2*((n+1:ℕ):ℝ)^2*t) ∧
      jacobiFIKMatrix ha hb ht.le n 0 =
        rhDiagonal ((4:ℂ)^(n+1))⁻¹ ((4:ℂ)^(n+1)) * Rcut 0 *
          jacobiEndpointPrefactorAtZero (n+1) a b * Q *
          rhDiagonal (jacobiEndpointGaugeAtZero (n+1) a t) (jacobiEndpointGaugeAtZero (n+1) a t)⁻¹ := by
  have hx : 0<2*((n+1:ℕ):ℝ)^2*t := by positivity
  have h162 := jacobiFIK_upper162_of_local_product ha hb ht.le n (hModel _ hx)
    upper lower hUpper hRtrace hProduct
  have hE : ContinuousAt (fun w:ℝ => jacobiLocalAnalyticPrefactor (n+1) a b (w:ℂ)) 0 :=
    (analyticAt_jacobiLocalAnalyticPrefactor_zero (n+1) a b).continuousAt.comp_of_eq
      (Complex.continuous_ofReal.continuousAt : ContinuousAt Complex.ofReal (0:ℝ)) (by rfl)
  obtain ⟨Q,hQ,hDeriv,hFactor⟩ := jacobiFIK_zero_factorization_with_derivative_of_upperTrace
    ha hb ht n hModel hRzero hE h162
  exact ⟨Q,hQ,hDeriv,by simpa only [Complex.ofReal_zero,jacobiLocalAnalyticPrefactor_zero_eq_endpoint] using hFactor⟩

/-- On full upper approaches to every sufficiently small cut point, the actual
local parametrix is invertible. This is a consequence of its checked model
pullback and determinant, not an extra inverse premise. -/
theorem eventually_jacobiLocalParametrix_det_one_upper
    {N : ℕ} (hN : 0<N) {a x : ℝ} (b : ℝ) {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (hModel : ModelRH a x Ψ C) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ),
      (jacobiLocalParametrix N a b Ψ z).det=1 := by
  obtain ⟨δ,hδ,hDet⟩ := exists_ball_jacobiLocalParametrix_analytic_det hN b hModel
  have hCast : Tendsto (fun w:ℝ => (w:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hSmall : ∀ᶠ w : ℝ in 𝓝[>] 0, (w:ℂ)∈Metric.ball 0 δ :=
    hCast.eventually (eventually_of_mem (Metric.ball_mem_nhds (0:ℂ) hδ) (fun z hz => hz))
  filter_upwards [jacobiLocalCoordinate_full_cut_traces hN,hSmall] with w hCoord hw
  have hDom : ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ), jacobiLocalCoordinate N z∈rhDomain := by
    have hh := hCoord.1.eventually self_mem_nhdsWithin
    exact hh.mono (fun z hz => hz.1)
  have hBall : ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ), z∈Metric.ball 0 δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hw)
  filter_upwards [self_mem_nhdsWithin,hBall,hDom] with z hz hzδ hzD
  have hSlit : -z∈Complex.slitPlane := Or.inr (by
    have hzi : z.im≠0 := ne_of_gt hz
    simpa only [Complex.neg_im] using neg_ne_zero.mpr hzi)
  exact (hDet z ⟨hzδ,hSlit⟩ hzD).2

/-- Convert the literal local ratio `R=S(P⁽⁰⁾)⁻¹` into the product used by
upper reconstruction, using the actual determinant-one local parametrix. -/
theorem jacobiLocal_product_of_ratio_upper
    {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0≤t) (n : ℕ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix} (hModel : ModelRH a (2*((n+1:ℕ):ℝ)^2*t) Ψ C)
    (upper lower : Set ℂ) {R : ℂ → RHMatrix}
    (hRatio : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ),
      R z=jacobiLensS ha hb ht n upper lower z*(jacobiLocalParametrix (n+1) a b Ψ z)⁻¹) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ),
      jacobiLensS ha hb ht n upper lower z=R z*jacobiLocalParametrix (n+1) a b Ψ z := by
  filter_upwards [hRatio,eventually_jacobiLocalParametrix_det_one_upper (Nat.succ_pos n) b hModel]
    with w hRatio hDet
  filter_upwards [hRatio,hDet] with z hz hd
  rw [hz,mul_assoc,Matrix.nonsing_inv_mul _ (by rw [hd]; exact isUnit_one),mul_one]

/-- Literal ratio-to-FIK bridge: the actual local error `S(P⁽⁰⁾)⁻¹`, with
its supplied continuous endpoint value and full upper traces, gives every
algebraic endpoint input needed by the finite-correction jet receiver. -/
theorem jacobiFIK_zero_factorization_with_derivative_of_local_ratio
    {a b t : ℝ} (ha : -1<a) (hb : -1<b) (ht : 0<t) (n : ℕ)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ y>(0:ℝ), ModelRH a y (Ψ y) (C y))
    (upper lower : Set ℂ) {R : ℂ → RHMatrix} {Rcut : ℝ → RHMatrix}
    (hRzero : ContinuousAt Rcut 0)
    (hUpper : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ), z∈upper)
    (hRtrace : ∀ᶠ w : ℝ in 𝓝[>] 0,
      Tendsto R (𝓝[{z:ℂ | 0<z.im}] (w:ℂ)) (𝓝 (Rcut w)))
    (hRatio : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ), R z=
        jacobiLensS ha hb ht.le n upper lower z*
          (jacobiLocalParametrix (n+1) a b (Ψ (2*((n+1:ℕ):ℝ)^2*t)) z)⁻¹) :
    ∃ Q : RHMatrix, Q.det=1 ∧
      HasDerivAt C (rhSigma3Conjugate Q) (2*((n+1:ℕ):ℝ)^2*t) ∧
      jacobiFIKMatrix ha hb ht.le n 0 =
        rhDiagonal ((4:ℂ)^(n+1))⁻¹ ((4:ℂ)^(n+1)) * Rcut 0 *
          jacobiEndpointPrefactorAtZero (n+1) a b * Q *
          rhDiagonal (jacobiEndpointGaugeAtZero (n+1) a t) (jacobiEndpointGaugeAtZero (n+1) a t)⁻¹ := by
  have hx : 0<2*((n+1:ℕ):ℝ)^2*t := by positivity
  exact jacobiFIK_zero_factorization_with_derivative_of_local_product ha hb ht n hModel
    upper lower hRzero hUpper hRtrace
    (jacobiLocal_product_of_ratio_upper ha hb ht.le n (hModel _ hx) upper lower hRatio)

/-- The exact standard-time form `t=x/(2N²)`, directly matching the endpoint
factorization and coefficient-residue premises of the finite correction receiver. -/
theorem jacobiFIK_standardTime_zero_factorization_of_local_ratio
    {a b x : ℝ} (ha : -1<a) (hb : -1<b) (hx : 0<x) (n : ℕ)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ y>(0:ℝ), ModelRH a y (Ψ y) (C y))
    (upper lower : Set ℂ) {R : ℂ → RHMatrix} {Rcut : ℝ → RHMatrix}
    (hRzero : ContinuousAt Rcut 0)
    (hUpper : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ), z∈upper)
    (hRtrace : ∀ᶠ w : ℝ in 𝓝[>] 0,
      Tendsto R (𝓝[{z:ℂ | 0<z.im}] (w:ℂ)) (𝓝 (Rcut w)))
    (hRatio :
      let t : ℝ := x/(2*((n+1:ℕ):ℝ)^2)
      let ht : (0:ℝ)≤t := by dsimp [t]; positivity
      ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ), R z=
        jacobiLensS ha hb ht n upper lower z*(jacobiLocalParametrix (n+1) a b (Ψ x) z)⁻¹) :
    let t : ℝ := x/(2*((n+1:ℕ):ℝ)^2)
    let ht : (0:ℝ)≤t := by dsimp [t]; positivity
    ∃ Q : RHMatrix, Q.det=1 ∧ HasDerivAt C (rhSigma3Conjugate Q) x ∧
      jacobiFIKMatrix ha hb ht n 0 =
        rhDiagonal ((4:ℂ)^(n+1))⁻¹ ((4:ℂ)^(n+1)) * Rcut 0 *
          jacobiEndpointPrefactorAtZero (n+1) a b * Q *
          rhDiagonal (jacobiEndpointGaugeAtZero (n+1) a t) (jacobiEndpointGaugeAtZero (n+1) a t)⁻¹ := by
  let t : ℝ := x/(2*((n+1:ℕ):ℝ)^2)
  have ht : 0<t := by dsimp [t]; positivity
  have hScale : 2*((n+1:ℕ):ℝ)^2*t=x := by dsimp [t]; field_simp
  have hRatio' : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ z in 𝓝[{z:ℂ | 0<z.im}] (w:ℂ), R z=
      jacobiLensS ha hb ht.le n upper lower z*
        (jacobiLocalParametrix (n+1) a b (Ψ (2*((n+1:ℕ):ℝ)^2*t)) z)⁻¹ := by
    simpa only [hScale] using hRatio
  have h := jacobiFIK_zero_factorization_with_derivative_of_local_ratio ha hb ht n hModel
    upper lower hRzero hUpper hRtrace hRatio'
  simpa only [hScale] using h

end
end PainleveOrthogonalSymplectic
