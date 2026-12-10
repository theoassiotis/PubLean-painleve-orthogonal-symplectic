import PainleveOrthogonalSymplectic.JacobiLocalParametrix
import PainleveOrthogonalSymplectic.JacobiFIKEndpoints
import PainleveOrthogonalSymplectic.JacobiLensOpening
import PainleveOrthogonalSymplectic.RHOriginFlat
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic
/-! Actual bounded balanced factors at the finite left endpoint. -/
open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace PainleveOrthogonalSymplectic

theorem inv_jacobiLocalOriginBalance (N : ℕ) (a b : ℝ) (t z : ℂ) :
    (jacobiLocalOriginBalance N a b t z)⁻¹ =
      jacobiLocalOriginBalance N (-a) (-b) (-t) z := by
  simp only [jacobiLocalOriginBalance, jacobiLocalWeightRoot, mul_inv, Complex.cpow_neg,
    Complex.ofReal_neg, neg_div, Complex.exp_neg]
  congr 1
  rw [← Complex.exp_neg]
  congr 1
  ring

private theorem norm_rhUpper_le (c : ℂ) : ‖rhUpper c‖ ≤ 1 + ‖c‖ := by
  rw [Matrix.linfty_opNorm_def]
  change ((↑(Finset.univ.sup (fun i => ∑ j, ‖rhUpper c i j‖₊)) : ℝ)) ≤
    ((↑(1 + ‖c‖₊) : ℝ))
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  fin_cases i <;> simp [rhUpper, Fin.sum_univ_two]

private theorem norm_rhDiagonal_le (c d : ℂ) : ‖rhDiagonal c d‖ ≤ ‖c‖ + ‖d‖ := by
  rw [Matrix.linfty_opNorm_def]
  change ((↑(Finset.univ.sup (fun i => ∑ j, ‖rhDiagonal c d i j‖₊)) : ℝ)) ≤
    ((↑(‖c‖₊ + ‖d‖₊) : ℝ))
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  fin_cases i <;> simp [rhDiagonal, Fin.sum_univ_two]

theorem exists_ball_jacobiLocalOriginBalancedDiagonal_bound {N : ℕ} (hN : 0 < N)
    (a b : ℝ) (t : ℂ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z : ℂ, ‖z‖ < δ → z ≠ 0 →
      ‖rhDiagonal (Complex.I * jacobiLocalOriginBalance N a b t z)
        (Complex.I * jacobiLocalOriginBalance N a b t z)⁻¹‖ ≤ C := by
  obtain ⟨δ,C,K,hδ,hC,hK,hb⟩ := exists_ball_jacobiLocalOriginBalance_bound hN a b
  obtain ⟨δ',C',K',hδ',hC',hK',hb'⟩ :=
    exists_ball_jacobiLocalOriginBalance_bound hN (-a) (-b)
  refine ⟨min δ δ', C * Real.exp (K * ‖t‖) + C' * Real.exp (K' * ‖t‖),
    lt_min hδ hδ', by positivity, fun z hz hz₀ => ?_⟩
  apply (norm_rhDiagonal_le _ _).trans
  simp only [norm_mul, Complex.norm_I, one_mul, norm_inv]
  rw [← norm_inv, inv_jacobiLocalOriginBalance]
  exact add_le_add (hb z t (lt_of_lt_of_le hz (min_le_left _ _)) hz₀)
    (by simpa only [norm_neg] using hb' z (-t) (lt_of_lt_of_le hz (min_le_right _ _)) hz₀)

/-- The balanced expression after model sector cancellation in `S P₀⁻¹`. -/
def jacobiLocalOriginErrorCore (N : ℕ) (a b t : ℝ)
    (Y A : ℂ → RHMatrix) (z : ℂ) : RHMatrix :=
  Y z * rhDiagonal (Complex.I * jacobiLocalOriginBalance N a b t z)
    (Complex.I * jacobiLocalOriginBalance N a b t z)⁻¹ *
    rhUpper (-rhOriginCauchy a (2 * (N:ℝ)^2 * t) (jacobiLocalCoordinate N z)) *
    (A (jacobiLocalCoordinate N z))⁻¹ * (jacobiLocalAnalyticPrefactor N a b z)⁻¹

private theorem continuousAt_inv_of_det_one {A : ℂ → RHMatrix}
    (hA : AnalyticAt ℂ A 0) (hd : ∀ᶠ z in 𝓝 (0:ℂ), (A z).det = 1) :
    ContinuousAt (fun z => (A z)⁻¹) 0 := by
  have ha := analyticAt_rhQuotient (f := fun _ : ℂ => (1 : RHMatrix))
    (g := A) analyticAt_const hA
  have ha' : AnalyticAt ℂ (fun z => (A z).adjugate) 0 := by
    simpa only [rhQuotient, one_mul] using ha
  apply (ha'.congr ?_).continuousAt
  filter_upwards [hd] with z hz
  symm
  apply Matrix.inv_eq_right_inv
  simp [Matrix.mul_adjugate, hz]

/-- Actual FIK balanced error bounded through the full physical slit; `A` is
precisely the analytic determinant-one factor required in `ModelRH.origin`. -/
theorem exists_ball_jacobiLocalOriginErrorCore_bound
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ)
    {A : ℂ → RHMatrix} (hA : AnalyticAt ℂ A 0)
    (hd : ∀ᶠ ξ in 𝓝 (0:ℂ), (A ξ).det = 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z : ℂ,
      ‖z‖ < δ → -z ∈ Complex.slitPlane →
      jacobiOffCut z → jacobiLocalCoordinate (n+1) z ∈ Complex.slitPlane →
      ‖jacobiLocalOriginErrorCore (n+1) a b t
        (jacobiFIKMatrix ha hb ht.le n) A z‖ ≤ C := by
  have hN : 0 < n+1 := Nat.succ_pos n
  have hx : 0 < 2 * ((n+1:ℕ):ℝ)^2 * t := by positivity
  obtain ⟨δY,hδY,CY,hCY,hY⟩ := exists_norm_jacobiFIKMatrix_le_near_zero ha hb ht n
  obtain ⟨δD,CD,hδD,hCD,hD⟩ := exists_ball_jacobiLocalOriginBalancedDiagonal_bound hN a b (t:ℂ)
  obtain ⟨CF,hCF,hF⟩ := exists_norm_rhOriginCauchy_le_near_zero a hx
  obtain ⟨δE,CE,hδE,hCE,hE⟩ := exists_ball_jacobiLocalAnalyticPrefactor_norm_bound hN a b
  have hξ : ContinuousAt (jacobiLocalCoordinate (n+1)) 0 :=
    (hasDerivAt_jacobiLocalCoordinate_zero (n+1)).continuousAt
  have hAi' : ContinuousAt (fun z => ‖(A (jacobiLocalCoordinate (n+1) z))⁻¹‖) 0 := by
    simpa [jacobiLocalCoordinate, jacobiConformalPhase_zero] using
      ((continuousAt_inv_of_det_one hA hd).comp_of_eq hξ (by simp [jacobiLocalCoordinate])).norm
  let CA := ‖(A 0)⁻¹‖+1
  have hCA : 0 < CA := by dsimp [CA]; positivity
  have heA : ∀ᶠ z in 𝓝 (0:ℂ), ‖(A (jacobiLocalCoordinate (n+1) z))⁻¹‖ < CA := by
    exact hAi'.tendsto.eventually (Iio_mem_nhds (by
      simp [CA, jacobiLocalCoordinate]))
  have heξ : ∀ᶠ z in 𝓝 (0:ℂ), ‖jacobiLocalCoordinate (n+1) z‖ < 1/2 := by
    exact hξ.norm.tendsto.eventually (Iio_mem_nhds (by
      simp [jacobiLocalCoordinate]))
  have he : ∀ᶠ z in 𝓝 (0:ℂ),
      ‖z‖ < δY ∧ ‖z‖ < δD ∧ ‖z‖ < δE ∧
      ‖(A (jacobiLocalCoordinate (n+1) z))⁻¹‖ < CA ∧
      ‖jacobiLocalCoordinate (n+1) z‖ < 1/2 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hδY,
      Metric.ball_mem_nhds (0:ℂ) hδD, Metric.ball_mem_nhds (0:ℂ) hδE, heA, heξ] with z h1 h2 h3 h4 h5
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3,h4,h5⟩
  obtain ⟨δ,hδ,hδb⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, CY*CD*(1+CF)*CA*CE,hδ,by positivity, fun z hz hs ho hξs => ?_⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := hδb (by simpa only [dist_zero_right] using hz)
  have hz₀ : z ≠ 0 := by intro he; simpa [he] using hs
  have hEn : ‖(jacobiLocalAnalyticPrefactor (n+1) a b z)⁻¹‖ ≤ CE :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hE z (by simpa using h3))
  have hFn : ‖rhUpper (-rhOriginCauchy a (2 * ((n+1:ℕ):ℝ)^2 * t)
      (jacobiLocalCoordinate (n+1) z))‖ ≤ 1+CF := by
    apply (norm_rhUpper_le _).trans
    simpa only [norm_neg] using add_le_add_right (hF _ hξs h5.le) 1
  unfold jacobiLocalOriginErrorCore
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul (hY z ho h1) (hD z h2 hz₀)
          (norm_nonneg _) hCY.le)) hFn (norm_nonneg _) (by positivity)))
      h4.le (norm_nonneg _) (by positivity))) hEn (norm_nonneg _) (by positivity))

/-- The exact diagonal cancellation, before either matrix inverse or
removable-singularity arguments. -/
theorem jacobiLocalOriginBalancedDiagonal_mul_gauges
    (N : ℕ) (a b t : ℝ) {z : ℂ} (hz : z ≠ 0) (hz₁ : z ≠ 1)
    (hξ : jacobiLocalCoordinate N z ≠ 0) :
    rhDiagonal (Complex.I * jacobiLocalOriginBalance N a b t z)
      (Complex.I * jacobiLocalOriginBalance N a b t z)⁻¹ *
      rhDiagonal (Complex.exp (((2*(N:ℝ)^2*t:ℝ):ℂ) / jacobiLocalCoordinate N z))
        (Complex.exp (-((2*(N:ℝ)^2*t:ℝ):ℂ) / jacobiLocalCoordinate N z)) *
      rhDiagonal (jacobiLocalCoordinate N z ^ ((a:ℂ)/2))
        (jacobiLocalCoordinate N z ^ (-(a:ℂ)/2)) *
      jacobiLocalPhysicalGauge N a b z =
      jacobiLensGauge N t z (jacobiPhi z) := by
  have hW := jacobiLocalWeightRoot_ne_zero a b hz hz₁
  have hp := pow_ne_zero N (jacobiPhi_ne_zero z)
  have hq : jacobiLocalCoordinate N z ^ ((a:ℂ)/2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  have hx : (((2*(N:ℝ)^2*t:ℝ):ℂ)) = 2*(N:ℂ)^2*(t:ℂ) := by push_cast; ring
  simp only [jacobiLocalOriginBalance, Complex.cpow_neg, Complex.exp_sub,
    Complex.exp_neg, neg_div, hx, jacobiLocalPhysicalGauge, jacobiLensGauge,
    Matrix.mul_assoc, rhDiagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp [Complex.I_sq]

private theorem lower_mul_neg (c : ℂ) : rhLower c * rhLower (-c) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhLower, Matrix.mul_apply, Fin.sum_univ_two]

private theorem neg_lower_mul (c : ℂ) : rhLower (-c) * rhLower c = 1 := by
  simpa using lower_mul_neg (-c)

theorem jacobiLensDecay_eq_localScalar (N : ℕ) (a b : ℝ) {z : ℂ}
    (hz : z ∈ jacobiOuterDomain) :
    jacobiLensDecay N a b z = jacobiLocalLensScalar N a b z := by
  rw [jacobiLensDecay, jacobiLensPhase_eq_jacobiPhi hz, jacobiLocalLensScalar,
    jacobiLensWeight, mul_inv, div_eq_mul_inv]
  rw [show 2*N = N*2 by omega, pow_mul]
  ring

/-- The exact model sector required by the actual upper/lower lens geometry. -/
def jacobiLocalLensSector (a : ℝ) (upper lower : Set ℂ) (z : ℂ) : RHMatrix := by
  classical
  exact if z ∈ upper then rhJump a 2
    else if z ∈ lower then rhLower (-rhPhase a) else 1

/-- Concrete physical lens cancellation.  Sector coherence is geometric and
is stated explicitly, rather than replaced by a bounded-ratio premise. -/
theorem jacobiLensS_physicalGauge_sector
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (upper lower : Set ℂ) {z : ℂ} (hz : z ∈ jacobiOuterDomain)
    (hU : z ∈ upper → 0 < z.im) (hL : z ∈ lower → z.im < 0) :
    jacobiLensS ha hb ht n upper lower z * (jacobiLocalPhysicalGauge (n+1) a b z)⁻¹ =
      jacobiLensT ha hb ht n z * (jacobiLocalPhysicalGauge (n+1) a b z)⁻¹ *
        jacobiLocalLensSector a upper lower z := by
  classical
  let G := jacobiLocalPhysicalGauge (n+1) a b z
  let d := jacobiLocalLensScalar (n+1) a b z
  have hd := jacobiLensDecay_eq_localScalar (n+1) a b hz
  have hdet : G.det = 1 := det_jacobiLocalPhysicalGauge _ _ _
    (jacobiOuterDomain_ne_zero hz) (jacobiOuterDomain_ne_one hz)
  have hi : G⁻¹*G = 1 := Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one)
  have hi' : G*G⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [hdet]; exact isUnit_one)
  have move (L C : RHMatrix) (h : G*L = C*G) : L*G⁻¹ = G⁻¹*C := by
    calc
      _ = (G⁻¹*(G*L))*G⁻¹ := by simp only [← mul_assoc, hi, one_mul]
      _ = _ := by rw [h]; simp only [mul_assoc, hi', mul_one]
  by_cases hu : z ∈ upper
  · have hg : G*rhLower (-d) = rhJump a 2*G := by
      have hh := jacobiLocalPhysicalGauge_upper_lens (n+1) a b (hU hu)
      change rhJump a 2*G*rhLower d = G at hh
      calc
        _ = (rhJump a 2*G*rhLower d)*rhLower (-d) := by rw [hh]
        _ = _ := by rw [mul_assoc, lower_mul_neg, mul_one]
    simp only [jacobiLensS, hu, ↓reduceIte, hd, jacobiLocalLensSector]
    simpa only [G, d, mul_assoc] using congrArg (fun Q => jacobiLensT ha hb ht n z*Q)
      (move _ _ hg)
  · by_cases hl : z ∈ lower
    · have hg : G*rhLower d = rhLower (-rhPhase a)*G := by
        have hh := jacobiLocalPhysicalGauge_lower_lens (n+1) a b (hL hl)
        change rhLower (rhPhase a)*G*rhLower d = G at hh
        calc
          _ = rhLower (-rhPhase a)*(rhLower (rhPhase a)*G*rhLower d) := by
            simp only [← mul_assoc, neg_lower_mul, one_mul]
          _ = _ := by rw [hh]
      simp only [jacobiLensS, hu, hl, ↓reduceIte, hd, jacobiLocalLensSector]
      simpa only [G, d, mul_assoc] using congrArg (fun Q => jacobiLensT ha hb ht n z*Q)
        (move _ _ hg)
    · simp [jacobiLensS, jacobiLocalLensSector, hu, hl]

/-- Exact cancellation of the Cauchy factor and both singular model powers. -/
theorem jacobiLocalOriginBalanced_mul_factor
    (N : ℕ) (a b t : ℝ) {z : ℂ} (hz : z ≠ 0) (hz₁ : z ≠ 1)
    (hξ : jacobiLocalCoordinate N z ≠ 0) :
    rhDiagonal (Complex.I * jacobiLocalOriginBalance N a b t z)
      (Complex.I * jacobiLocalOriginBalance N a b t z)⁻¹ *
      rhUpper (-rhOriginCauchy a (2*(N:ℝ)^2*t) (jacobiLocalCoordinate N z)) *
      rhOriginFactor a (2*(N:ℝ)^2*t) (jacobiLocalCoordinate N z) =
    jacobiLensGauge N t z (jacobiPhi z) * (jacobiLocalPhysicalGauge N a b z)⁻¹ *
      rhSectorFactor a (jacobiLocalCoordinate N z) := by
  let G := jacobiLocalPhysicalGauge N a b z
  have hdet : G.det = 1 := det_jacobiLocalPhysicalGauge N a b hz hz₁
  have hi : G*G⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [hdet]; exact isUnit_one)
  have hu (c : ℂ) : rhUpper (-c)*rhUpper c = 1 := by
    rw [← rhUpper_add]; simp [rhUpper, Matrix.one_fin_two]
  have hg := congrArg (fun Q : RHMatrix => Q*G⁻¹)
    (jacobiLocalOriginBalancedDiagonal_mul_gauges N a b t hz hz₁ hξ)
  simp only [G, mul_assoc, hi, mul_one] at hg
  unfold rhOriginFactor
  simp only [mul_assoc]
  rw [← mul_assoc (rhUpper _) (rhUpper _), hu, one_mul]
  simpa only [mul_assoc, G] using congrArg
    (fun Q : RHMatrix => Q * rhSectorFactor a (jacobiLocalCoordinate N z)) hg

/-- The actual finite lens error equals the bounded balanced expression.
The sole geometric premise records the actual pulled-back model sectors. -/
theorem jacobiLensS_mul_localParametrix_inv
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (upper lower : Set ℂ) {z : ℂ} (hz : z ∈ jacobiOuterDomain)
    (hU : z ∈ upper → 0 < z.im) (hL : z ∈ lower → z.im < 0)
    {Ψ A : ℂ → RHMatrix}
    (hξ : jacobiLocalCoordinate (n+1) z ≠ 0)
    (hE : (jacobiLocalAnalyticPrefactor (n+1) a b z).det = 1)
    (hA : (A (jacobiLocalCoordinate (n+1) z)).det = 1)
    (hΨ : Ψ (jacobiLocalCoordinate (n+1) z) = A (jacobiLocalCoordinate (n+1) z) *
      rhOriginFactor a (2*((n+1:ℕ):ℝ)^2*t) (jacobiLocalCoordinate (n+1) z))
    (hsector : rhSectorFactor a (jacobiLocalCoordinate (n+1) z) =
      jacobiLocalLensSector a upper lower z) :
    jacobiLensS ha hb ht n upper lower z *
      (jacobiLocalParametrix (n+1) a b Ψ z)⁻¹ =
      rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹ *
        jacobiLocalOriginErrorCore (n+1) a b t (jacobiFIKMatrix ha hb ht n) A z := by
  let E := jacobiLocalAnalyticPrefactor (n+1) a b z
  let Az := A (jacobiLocalCoordinate (n+1) z)
  let G := jacobiLocalPhysicalGauge (n+1) a b z
  let F := rhOriginFactor a (2*((n+1:ℕ):ℝ)^2*t) (jacobiLocalCoordinate (n+1) z)
  let D := rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹
  have hEi : E⁻¹*E = 1 := Matrix.nonsing_inv_mul _ (by rw [hE]; exact isUnit_one)
  have hAi : Az⁻¹*Az = 1 := Matrix.nonsing_inv_mul _ (by rw [hA]; exact isUnit_one)
  have hGd : G.det = 1 := det_jacobiLocalPhysicalGauge _ _ _
    (jacobiOuterDomain_ne_zero hz) (jacobiOuterDomain_ne_one hz)
  have hGi : G⁻¹*G = 1 := Matrix.nonsing_inv_mul _ (by rw [hGd]; exact isUnit_one)
  have hPdet : (jacobiLocalParametrix (n+1) a b Ψ z).det = 1 := by
    simp only [jacobiLocalParametrix, Matrix.det_mul, hΨ, hE, hA,
      det_rhOriginFactor _ _ hξ, one_mul, mul_one]
    exact hGd
  have hprod : (D*jacobiLocalOriginErrorCore (n+1) a b t
      (jacobiFIKMatrix ha hb ht n) A z) * jacobiLocalParametrix (n+1) a b Ψ z =
      jacobiLensS ha hb ht n upper lower z := by
    have hbal := jacobiLocalOriginBalanced_mul_factor (n+1) a b t
      (jacobiOuterDomain_ne_zero hz) (jacobiOuterDomain_ne_one hz) hξ
    have hs := congrArg (fun Q : RHMatrix => Q*G)
      (jacobiLensS_physicalGauge_sector ha hb ht n upper lower hz hU hL)
    calc
      _ = D * (jacobiFIKMatrix ha hb ht n z *
          rhDiagonal (Complex.I*jacobiLocalOriginBalance (n+1) a b t z)
            (Complex.I*jacobiLocalOriginBalance (n+1) a b t z)⁻¹ *
          rhUpper (-rhOriginCauchy a (2*((n+1:ℕ):ℝ)^2*t) (jacobiLocalCoordinate (n+1) z)) *
          Az⁻¹ * (E⁻¹*E) * (Az*F) * G) := by
        simp only [jacobiLocalOriginErrorCore, jacobiLocalParametrix, hΨ, E, Az, F, G, mul_assoc]
      _ = D * (jacobiFIKMatrix ha hb ht n z *
          (rhDiagonal (Complex.I*jacobiLocalOriginBalance (n+1) a b t z)
            (Complex.I*jacobiLocalOriginBalance (n+1) a b t z)⁻¹ *
          rhUpper (-rhOriginCauchy a (2*((n+1:ℕ):ℝ)^2*t) (jacobiLocalCoordinate (n+1) z)) * F) * G) := by
        rw [hEi]
        simp only [mul_one, mul_assoc, ← mul_assoc Az⁻¹ Az, hAi, one_mul]
      _ = _ := by
        rw [show F = rhOriginFactor a (2*((n+1:ℕ):ℝ)^2*t) (jacobiLocalCoordinate (n+1) z) from rfl,
          hbal, hsector]
        simpa only [jacobiLensT, jacobiLensPhase_eq_jacobiPhi hz, D, G, mul_assoc,
          show (jacobiLocalPhysicalGauge (n+1) a b z)⁻¹ *
            jacobiLocalPhysicalGauge (n+1) a b z = 1 from hGi, mul_one] using hs.symm
  have hp := congrArg (fun Q : RHMatrix => Q*(jacobiLocalParametrix (n+1) a b Ψ z)⁻¹) hprod
  simpa only [mul_assoc, Matrix.mul_nonsing_inv _ (by rw [hPdet]; exact isUnit_one), mul_one] using hp.symm

/-- Positive-time endpoint boundedness of the literal finite error matrix,
with no assumed error bound.  The remaining premises describe only the
physical lens geometry at the evaluation point. -/
theorem exists_ball_jacobiLensS_localParametrix_inv_bound
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ)
    {Ψ : ℂ → RHMatrix} {C₁ : RHMatrix}
    (hModel : ModelRH a (2*((n+1:ℕ):ℝ)^2*t) Ψ C₁)
    (upper lower : Set ℂ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z : ℂ,
      ‖z‖ < δ → -z ∈ Complex.slitPlane → z ∈ jacobiOuterDomain →
      jacobiLocalCoordinate (n+1) z ∈ rhDomain →
      (z ∈ upper → 0 < z.im) → (z ∈ lower → z.im < 0) →
      rhSectorFactor a (jacobiLocalCoordinate (n+1) z) =
        jacobiLocalLensSector a upper lower z →
      ‖jacobiLensS ha hb ht.le n upper lower z *
        (jacobiLocalParametrix (n+1) a b Ψ z)⁻¹‖ ≤ C := by
  obtain ⟨δA,A,hδA,hA,hAd,hAf⟩ := hModel.origin
  have hAn : AnalyticAt ℂ A 0 := hA 0 (by simpa using hδA)
  have hAdn : ∀ᶠ ξ in 𝓝 (0:ℂ), (A ξ).det = 1 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hδA] with ξ hξ
    exact hAd ξ hξ
  obtain ⟨δB,CB,hδB,hCB,hB⟩ := exists_ball_jacobiLocalOriginErrorCore_bound ha hb ht n hAn hAdn
  have hξ : ContinuousAt (jacobiLocalCoordinate (n+1)) 0 :=
    (hasDerivAt_jacobiLocalCoordinate_zero (n+1)).continuousAt
  have heξ : ∀ᶠ z in 𝓝 (0:ℂ), jacobiLocalCoordinate (n+1) z ∈ Metric.ball (0:ℂ) δA := by
    have hh : Metric.ball (0:ℂ) δA ∈ 𝓝 (jacobiLocalCoordinate (n+1) 0) := by
      simpa [jacobiLocalCoordinate] using Metric.ball_mem_nhds (0:ℂ) hδA
    exact hξ.tendsto.eventually hh
  have he : ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖ < δB ∧
      jacobiLocalCoordinate (n+1) z ∈ Metric.ball (0:ℂ) δA ∧
      (jacobiLocalAnalyticPrefactor (n+1) a b z).det = 1 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hδB, heξ,
      eventually_det_jacobiLocalAnalyticPrefactor (Nat.succ_pos n) a b] with z hz h1 h2
    exact ⟨by simpa using hz,h1,h2⟩
  obtain ⟨δ,hδ,hδb⟩ := Metric.eventually_nhds_iff.mp he
  let D := rhDiagonal ((4:ℂ)^(n+1)) ((4:ℂ)^(n+1))⁻¹
  refine ⟨δ,(‖D‖+1)*CB,hδ,by positivity,fun z hz hs ho hdom hU hL hsector => ?_⟩
  obtain ⟨hzB,hzA,hzE⟩ := hδb (by simpa only [dist_zero_right] using hz)
  rw [jacobiLensS_mul_localParametrix_inv ha hb ht.le n upper lower ho hU hL
    hdom.1 hzE (hAd _ hzA) (hAf _ ⟨hdom,hzA⟩) hsector]
  exact (norm_mul_le _ _).trans (mul_le_mul
    (le_add_of_nonneg_right zero_le_one)
    (hB z hzB hs (mem_jacobiOuterDomain_iff.mp ho) (slit_of_mem_rhDomain hdom))
    (norm_nonneg _) (by positivity))

/-- A dense off-contour bound suffices for the glued matrix.  This lemma does
not assume boundedness of the glued matrix itself. -/
theorem norm_le_of_mem_closure_of_continuousAt {R : ℂ → RHMatrix} {D : Set ℂ}
    {C : ℝ} {z : ℂ} (hc : ContinuousAt R z) (hz : z ∈ closure D)
    (hb : ∀ w ∈ D, ‖R w‖ ≤ C) : ‖R z‖ ≤ C := by
  exact ContinuousWithinAt.closure_le hz hc.norm.continuousWithinAt
    continuousWithinAt_const hb

/-- Removable singularity for the glued endpoint error, transferring the
bound from a dense off-contour set where the balanced formula is known. -/
theorem jacobiLocalOriginError_removable {R : ℂ → RHMatrix} {D : Set ℂ}
    {δ C : ℝ} (hδ : 0 < δ)
    (hR : AnalyticOnNhd ℂ R (Metric.ball (0:ℂ) δ \ {0}))
    (hclosure : Metric.ball (0:ℂ) δ \ {0} ⊆ closure D)
    (hb : ∀ z ∈ D, ‖R z‖ ≤ C) :
    AnalyticOnNhd ℂ (Function.update R 0 (limUnder (𝓝[≠] (0:ℂ)) R))
      (Metric.ball (0:ℂ) δ) := by
  apply (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).2
  apply Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds _ hδ)
    hR.differentiableOn
  refine ⟨C, ?_⟩
  rintro y ⟨z,hz,rfl⟩
  exact norm_le_of_mem_closure_of_continuousAt (hR z hz).continuousAt (hclosure hz) hb

end PainleveOrthogonalSymplectic
end
