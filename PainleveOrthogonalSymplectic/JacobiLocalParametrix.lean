module

public import PainleveOrthogonalSymplectic.JacobiLocalWeight
public import PainleveOrthogonalSymplectic.JacobiLeftMatchingJets
import Mathlib.Tactic

/-! The actual left local parametrix (104), its normalization (103), and physical cut traces. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator ComplexOrder
set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The physical right gauge in (104), with the actual root of (101). -/
def jacobiLocalPhysicalGauge (N : ℕ) (a b : ℝ) (z : ℂ) : RHMatrix :=
  rhDiagonal (-Complex.I) Complex.I *
    rhDiagonal (jacobiLocalWeightRoot a b z)⁻¹ (jacobiLocalWeightRoot a b z) *
    rhDiagonal (jacobiPhi z ^ N)⁻¹ (jacobiPhi z ^ N)

/-- The actual local parametrix (104), using the holomorphic extension of `E₀`. -/
def jacobiLocalParametrix (N : ℕ) (a b : ℝ) (Ψ : ℂ → RHMatrix) (z : ℂ) : RHMatrix :=
  jacobiLocalAnalyticPrefactor N a b z * Ψ (jacobiLocalCoordinate N z) *
    jacobiLocalPhysicalGauge N a b z

theorem det_jacobiLocalPhysicalGauge (N : ℕ) (a b : ℝ) {z : ℂ}
    (hz : z ≠ 0) (hz₁ : z ≠ 1) : (jacobiLocalPhysicalGauge N a b z).det = 1 := by
  have hW := jacobiLocalWeightRoot_ne_zero a b hz hz₁
  have hp := pow_ne_zero N (jacobiPhi_ne_zero z)
  simp [jacobiLocalPhysicalGauge, Matrix.det_mul, det_rhDiagonal, hW, hp, Complex.I_mul_I]

theorem jacobiLocalPhysicalGauge_mul_diagonal (N : ℕ) (a b : ℝ) {z : ℂ}
    (hz : z ≠ 0) (hz₁ : z ≠ 1) :
    jacobiLocalPhysicalGauge N a b z *
      jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b z) =
        rhDiagonal (Complex.exp (-jacobiLocalLogRoot N z)) (Complex.exp (jacobiLocalLogRoot N z)) := by
  have hW := jacobiLocalWeightRoot_ne_zero a b hz hz₁
  have hp := pow_ne_zero N (jacobiPhi_ne_zero z)
  have hs : ((-1 : ℂ)^N)⁻¹ = (-1 : ℂ)^N := by rw [← inv_pow, inv_neg, inv_one]
  rw [Complex.exp_neg, jacobiLocalLogRoot_exp]
  unfold jacobiLocalPhysicalGauge jacobiLocalMatchingDiagonal
  rw [rhDiagonal_mul_diagonal, rhDiagonal_mul_diagonal, rhDiagonal_mul_diagonal]
  congr 1 <;> simp [mul_inv, hs, Complex.inv_I]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp [Complex.I_sq]

theorem rhInfinityNormalizer_eq_jacobiLocalMix (ξ : ℂ) :
    rhInfinityNormalizer ξ =
      rhDiagonal (Complex.exp (-(ξ^(1/2 : ℂ)))) (Complex.exp (ξ^(1/2 : ℂ))) *
        jacobiLocalMixMinus * rhDiagonal (ξ^(1/4 : ℂ)) (ξ^(1/4 : ℂ))⁻¹ := by
  simp only [rhInfinityNormalizer, jacobiLocalMixMinus,
    show (-1/4 : ℂ) = -(1/4 : ℂ) by ring, Complex.cpow_neg]

/-- The matching identity is algebraic once the actual two branch
equalities for the analytic prefactor and model square root are fixed. -/
theorem jacobiLocalParametrix_matching_of_branches (N : ℕ) (a b : ℝ) (Ψ : ℂ → RHMatrix)
    {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) (hdom : z ∈ jacobiOuterDomain)
    (hE : jacobiLocalAnalyticPrefactor N a b z = jacobiLocalPrincipalPrefactor N a b z)
    (hEd : (jacobiLocalAnalyticPrefactor N a b z).det = 1)
    (hR : jacobiLocalLogRoot N z = jacobiLocalCoordinate N z ^ (1/2 : ℂ)) :
    jacobiLocalParametrix N a b Ψ z * (jacobiOuterParametrix a b z)⁻¹ =
      jacobiLocalPrincipalPrefactor N a b z *
        (Ψ (jacobiLocalCoordinate N z) * rhInfinityNormalizer (jacobiLocalCoordinate N z)) *
        (jacobiLocalPrincipalPrefactor N a b z)⁻¹ := by
  let E := jacobiLocalAnalyticPrefactor N a b z
  let P := jacobiOuterParametrix a b z
  let D := jacobiLocalMatchingDiagonal N (jacobiLocalWeightRoot a b z)
  let G := jacobiLocalPhysicalGauge N a b z
  let ξ := jacobiLocalCoordinate N z
  have hE₀ : E = P*D*jacobiLocalMixMinus*rhDiagonal (ξ^(1/4 : ℂ)) (ξ^(1/4 : ℂ))⁻¹ :=
    hE
  have hdetE : E.det = 1 := hEd
  have hdetP : P.det = 1 := det_jacobiOuterParametrix a b hdom
  have hPi : P⁻¹*P = 1 := Matrix.nonsing_inv_mul _ (by rw [hdetP]; exact isUnit_one)
  have hEi : E*E⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [hdetE]; exact isUnit_one)
  have hGD : G*D = rhDiagonal (Complex.exp (-(ξ^(1/2 : ℂ)))) (Complex.exp (ξ^(1/2 : ℂ))) := by
    simpa only [G, D, hR, ξ] using jacobiLocalPhysicalGauge_mul_diagonal N a b hz₀ hz₁
  have hGN : G*P⁻¹*E = rhInfinityNormalizer ξ := by
    rw [hE₀]
    calc
      _ = (G*(P⁻¹*P))*D*jacobiLocalMixMinus*rhDiagonal (ξ^(1/4 : ℂ)) (ξ^(1/4 : ℂ))⁻¹ := by
        simp only [mul_assoc]
      _ = (G*D)*jacobiLocalMixMinus*rhDiagonal (ξ^(1/4 : ℂ)) (ξ^(1/4 : ℂ))⁻¹ := by
        rw [hPi, mul_one]
      _ = _ := by rw [hGD, rhInfinityNormalizer_eq_jacobiLocalMix]
  have hright : G*P⁻¹ = rhInfinityNormalizer ξ*E⁻¹ := by
    have hh := congrArg (fun A : RHMatrix => A*E⁻¹) hGN
    simpa only [mul_assoc, hEi, mul_one] using hh
  rw [← hE]
  change (E*Ψ ξ*G)*P⁻¹ = E*(Ψ ξ*rhInfinityNormalizer ξ)*E⁻¹
  rw [mul_assoc (E*Ψ ξ) G, hright]
  simp only [mul_assoc]

/-- The actual expression (104) has exactly the normalized-model matching product (103). -/
theorem exists_ball_jacobiLocalParametrix_matching {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Ψ : ℂ → RHMatrix) z, z ∈ jacobiLocalSlitDisk δ →
      jacobiLocalParametrix N a b Ψ z * (jacobiOuterParametrix a b z)⁻¹ =
        jacobiLocalPrincipalPrefactor N a b z *
          (Ψ (jacobiLocalCoordinate N z) * rhInfinityNormalizer (jacobiLocalCoordinate N z)) *
          (jacobiLocalPrincipalPrefactor N a b z)⁻¹ := by
  obtain ⟨δE, hδE, hEa, hEd, hE⟩ := exists_ball_jacobiLocalPrefactor hN a b
  obtain ⟨δR, hδR, hR⟩ := exists_ball_jacobiLocalLogRoot_principal hN
  let δ := min δE (min δR (1/2))
  have hδ : 0 < δ := lt_min hδE (lt_min hδR (by norm_num))
  refine ⟨δ, hδ, ?_⟩
  intro Ψ z hz
  have hzE : z ∈ jacobiLocalSlitDisk δE :=
    ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
  have hzR : z ∈ jacobiLocalSlitDisk δR :=
    ⟨Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz.1, hz.2⟩
  have hz₀ : z ≠ 0 := fun h => Complex.zero_notMem_slitPlane (by simpa [h] using hz.2)
  have hn : ‖z‖ < 1/2 := lt_of_lt_of_le
    (by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz.1)
    ((min_le_right _ _).trans (min_le_right _ _))
  have hz₁ : z ≠ 1 := by intro h; subst z; norm_num at hn
  have hdom : z ∈ jacobiOuterDomain := by
    rcases hz.2 with hz | hz
    · exact Or.inr (Or.inl (by simpa only [Complex.neg_re] using neg_pos.mp hz))
    · exact Or.inl (by simpa only [Complex.neg_im] using neg_ne_zero.mp hz)
  exact jacobiLocalParametrix_matching_of_branches N a b Ψ hz₀ hz₁ hdom
    (hE z hzE) (hEd z hzE.1) (hR z hzR)

theorem exists_ball_jacobiLocalParametrix_eq_leftMatchingJump {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Ψ : ℝ → ℂ → RHMatrix) (x : ℝ) z,
      z ∈ jacobiLocalSlitDisk δ →
      jacobiLocalParametrix N a b (Ψ x) z * (jacobiOuterParametrix a b z)⁻¹ =
        jacobiLeftMatchingJump N a b Ψ x z := by
  obtain ⟨δ, hδ, heq⟩ := exists_ball_jacobiLocalParametrix_matching hN a b
  exact ⟨δ, hδ, fun Ψ x z hz => heq (Ψ x) z hz⟩

private theorem jacobi_sqrt_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (Complex.sqrt z).re := by
  have hp : 0 < ‖z‖+z.re := by
    rcases hz with hz | hz
    · linarith [norm_nonneg z]
    · have hh := Complex.abs_re_lt_norm.mpr hz
      linarith [neg_abs_le z.re]
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  exact Real.sqrt_pos.mpr (by linarith)

private theorem jacobi_sqrt_im_neg {z : ℂ} (hz : z.im < 0) :
    (Complex.sqrt z).im < 0 := by
  have hh := Complex.abs_re_lt_norm.mpr hz.ne
  have hp : 0 < ‖z‖-z.re := by linarith [le_abs_self z.re]
  rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_neg_sqrt hz]
  exact neg_neg_of_pos (Real.sqrt_pos.mpr (by linarith))

private theorem jacobi_sqrt_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < (Complex.sqrt z).im := by
  have hh := Complex.abs_re_lt_norm.mpr hz.ne'
  have hp : 0 < ‖z‖-z.re := by linarith [le_abs_self z.re]
  rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt hz.le]
  exact Real.sqrt_pos.mpr (by linarith)

theorem jacobiPhi_ratio_sqrt_left {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    jacobiPhi z/jacobiPhi 0 = (Complex.sqrt (-z)+Complex.sqrt (1-z))^2 := by
  have h₀ : Complex.sqrt (-z)^2 = -z := by simp [Complex.sqrt]
  have h₁ : Complex.sqrt (1-z)^2 = 1-z := by simp [Complex.sqrt]
  rw [jacobiPhi_zero, jacobiPhi_left_formula hz]
  norm_num only [div_neg, div_one]
  linear_combination -h₀-h₁

theorem jacobiPhi_ratio_im_upper {z : ℂ} (hz : 0 < z.im) :
    (jacobiPhi z/jacobiPhi 0).im < 0 := by
  have hneg : -z ∈ Complex.slitPlane := Or.inr (by simpa using neg_ne_zero.mpr hz.ne')
  have hone : 1-z ∈ Complex.slitPlane := Or.inr (by simpa using neg_ne_zero.mpr hz.ne')
  have hr₀ := jacobi_sqrt_re_pos hneg
  have hr₁ := jacobi_sqrt_re_pos hone
  have hi₀ := jacobi_sqrt_im_neg (z := -z) (by simpa using neg_lt_zero.mpr hz)
  have hi₁ := jacobi_sqrt_im_neg (z := 1-z) (by simpa using neg_lt_zero.mpr hz)
  rw [jacobiPhi_ratio_sqrt_left hneg, pow_two, Complex.mul_im]
  simp only [Complex.add_re, Complex.add_im]
  nlinarith [mul_neg_of_pos_of_neg (add_pos hr₀ hr₁) (add_neg hi₀ hi₁)]

theorem jacobiPhi_ratio_im_lower {z : ℂ} (hz : z.im < 0) :
    0 < (jacobiPhi z/jacobiPhi 0).im := by
  have hneg : -z ∈ Complex.slitPlane := Or.inr (by simpa using neg_ne_zero.mpr hz.ne)
  have hone : 1-z ∈ Complex.slitPlane := Or.inr (by simpa using neg_ne_zero.mpr hz.ne)
  have hr₀ := jacobi_sqrt_re_pos hneg
  have hr₁ := jacobi_sqrt_re_pos hone
  have hi₀ := jacobi_sqrt_im_pos (z := -z) (by simpa using neg_pos.mpr hz)
  have hi₁ := jacobi_sqrt_im_pos (z := 1-z) (by simpa using neg_pos.mpr hz)
  rw [jacobiPhi_ratio_sqrt_left hneg, pow_two, Complex.mul_im]
  simp only [Complex.add_re, Complex.add_im]
  nlinarith [mul_pos (add_pos hr₀ hr₁) (add_pos hi₀ hi₁)]

theorem jacobiLocalLogRoot_im_upper {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) :
    (jacobiLocalLogRoot N z).im < 0 := by
  have hi := Complex.arg_neg_iff.mpr (jacobiPhi_ratio_im_upper hz)
  simpa [jacobiLocalLogRoot, Complex.log_im] using mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hN) hi

theorem jacobiLocalLogRoot_im_lower {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : z.im < 0) :
    0 < (jacobiLocalLogRoot N z).im := by
  have him := jacobiPhi_ratio_im_lower hz
  have hi₀ := Complex.arg_nonneg_iff.mpr him.le
  have hi₁ : (jacobiPhi z/jacobiPhi 0).arg ≠ 0 := fun h => him.ne' (Complex.arg_eq_zero_iff.mp h).2
  have hi : 0 < (jacobiPhi z/jacobiPhi 0).arg := lt_of_le_of_ne hi₀ hi₁.symm
  simpa [jacobiLocalLogRoot, Complex.log_im] using mul_pos (Nat.cast_pos.mpr hN) hi

/-- The physical upper/lower sides map to the lower/upper sides of the inward model middle ray. -/
theorem exists_ball_jacobiLocalCoordinate_side_reversal {N : ℕ} (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball (0 : ℂ) δ,
      (0 < z.im → (jacobiLocalCoordinate N z).im < 0) ∧
      (z.im < 0 → 0 < (jacobiLocalCoordinate N z).im) := by
  obtain ⟨δR, hδR, hroot⟩ := exists_ball_jacobiLocalLogRoot_principal hN
  obtain ⟨δS, hδS, hslit⟩ := Metric.eventually_nhds_iff.mp eventually_jacobiLocalCoordinate_slit
  refine ⟨min δR δS, lt_min hδR hδS, ?_⟩
  intro z hz
  have hzR : z ∈ Metric.ball (0 : ℂ) δR := Metric.ball_subset_ball (min_le_left _ _) hz
  have hzS := hslit (lt_of_lt_of_le (by simpa only [Metric.mem_ball] using hz) (min_le_right _ _))
  have haux (hzi : z.im ≠ 0) : 0 < (jacobiLocalLogRoot N z).re ∧
      jacobiLocalLogRoot N z^2 = jacobiLocalCoordinate N z := by
    have hn : -z ∈ Complex.slitPlane := Or.inr (by simpa using neg_ne_zero.mpr hzi)
    have hr := hroot z ⟨hzR, hn⟩
    have hs := hzS N hN hn
    constructor
    · rw [hr]
      simpa only [Complex.sqrt, one_div] using jacobi_sqrt_re_pos hs
    · rw [hr]
      simpa only [one_div, Nat.cast_ofNat] using
        Complex.cpow_nat_inv_pow (jacobiLocalCoordinate N z) (by norm_num : (2 : ℕ) ≠ 0)
  constructor
  · intro hi
    obtain ⟨hRe, hsq⟩ := haux hi.ne'
    have hIm := jacobiLocalLogRoot_im_upper hN hi
    have h := congrArg Complex.im hsq
    simp only [pow_two, Complex.mul_im] at h
    rw [← h]
    nlinarith [mul_neg_of_pos_of_neg hRe hIm]
  · intro hi
    obtain ⟨hRe, hsq⟩ := haux hi.ne
    have hIm := jacobiLocalLogRoot_im_lower hN hi
    have h := congrArg Complex.im hsq
    simp only [pow_two, Complex.mul_im] at h
    rw [← h]
    nlinarith [mul_pos hRe hIm]

private theorem jacobi_phase_positive_half : rhPhase (1/2) = Complex.I := by
  unfold rhPhase
  rw [show (↑(Real.pi*(1/2 : ℝ)) : ℂ)*Complex.I = (Real.pi : ℂ)/2*Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

private theorem jacobi_phase_negative_half : rhPhase (-1/2) = -Complex.I := by
  unfold rhPhase
  rw [show (↑(Real.pi*(-1/2 : ℝ)) : ℂ)*Complex.I = -(Real.pi : ℂ)/2*Complex.I by push_cast; ring]
  exact Complex.exp_neg_pi_div_two_mul_I

/-- The two literal boundary values of the global Jacobi phase. -/
def jacobiPhiCut (w : ℝ) (upper : Bool) : ℂ :=
  2*(w : ℂ)-1 + (if upper then 1 else -1)*
    (2*Complex.I*(Real.sqrt w : ℂ)*(Real.sqrt (1-w) : ℂ))

theorem jacobiPhiCut_product {w : ℝ} (hw : w ∈ Ioo 0 1) :
    jacobiPhiCut w true*jacobiPhiCut w false = 1 := by
  have h₀ := congrArg Complex.ofReal (Real.sq_sqrt hw.1.le)
  have h₁ := congrArg Complex.ofReal (Real.sq_sqrt (sub_nonneg.mpr hw.2.le))
  have hh : ((Real.sqrt w : ℂ)*(Real.sqrt (1-w) : ℂ))^2 = (w : ℂ)*(1-w) := by
    rw [mul_pow]
    push_cast at h₀ h₁
    rw [h₀, h₁]
  simp only [jacobiPhiCut, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination 4*hh

theorem jacobiPhi_boundary {w : ℝ} (hw : w ∈ Ioo 0 1) :
    Tendsto jacobiPhi (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 (jacobiPhiCut w true)) ∧
    Tendsto jacobiPhi (𝓝[{z : ℂ | z.im < 0}] (w : ℂ)) (𝓝 (jacobiPhiCut w false)) := by
  obtain ⟨hu, hl⟩ := jacobiLocalWeightRoot_boundary 1 0 hw
  have hu' : Tendsto (fun z : ℂ => Complex.sqrt (-z)) (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ))
      (𝓝 (-Complex.I*(Real.sqrt w : ℂ))) := by
    change Tendsto (fun z : ℂ => (-z)^((1 : ℂ)/2)*(1-z)^((0 : ℂ)/2)) _ _ at hu
    simp only [zero_div, Complex.cpow_zero, Real.rpow_zero, mul_one] at hu
    rw [jacobi_phase_negative_half, ← Real.sqrt_eq_rpow] at hu
    simpa only [Complex.sqrt, one_div] using! hu
  have hl' : Tendsto (fun z : ℂ => Complex.sqrt (-z)) (𝓝[{z : ℂ | z.im < 0}] (w : ℂ))
      (𝓝 (Complex.I*(Real.sqrt w : ℂ))) := by
    change Tendsto (fun z : ℂ => (-z)^((1 : ℂ)/2)*(1-z)^((0 : ℂ)/2)) _ _ at hl
    simp only [zero_div, Complex.cpow_zero, Real.rpow_zero, mul_one] at hl
    rw [jacobi_phase_positive_half, ← Real.sqrt_eq_rpow] at hl
    simpa only [Complex.sqrt, one_div] using! hl
  have hslit : 1-(w : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using sub_pos.mpr hw.2)
  have hv : Complex.sqrt (1-(w : ℂ)) = (Real.sqrt (1-w) : ℂ) := by
    rw [Complex.sqrt_of_nonneg (by exact_mod_cast (sub_nonneg.mpr hw.2.le) : (0 : ℂ) ≤ 1-(w : ℂ))]
    rfl
  have hc : Tendsto (fun z : ℂ => Complex.sqrt (1-z)) (𝓝 (w : ℂ))
      (𝓝 (Real.sqrt (1-w) : ℂ)) := by
    have hh := (Complex.differentiableOn_sqrt.analyticAt
      (Complex.isOpen_slitPlane.mem_nhds hslit)).comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 1-z) (w : ℂ)) rfl
    simpa only [Function.comp_def, hv] using hh.continuousAt.tendsto
  have hlin : Tendsto (fun z : ℂ => 2*z-1) (𝓝 (w : ℂ)) (𝓝 (2*(w : ℂ)-1)) := by
    exact (show Continuous (fun z : ℂ => 2*z-1) by fun_prop).tendsto _
  constructor
  · have hh := (hlin.mono_left nhdsWithin_le_nhds).sub
      ((hu'.const_mul 2).mul (hc.mono_left nhdsWithin_le_nhds))
    have hh' : Tendsto (fun z : ℂ => 2*z-1-2*Complex.sqrt (-z)*Complex.sqrt (1-z))
        (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 (jacobiPhiCut w true)) := by
      have he : 2*(w : ℂ)-1-2*(-Complex.I*(Real.sqrt w : ℂ))*(Real.sqrt (1-w) : ℂ) =
          jacobiPhiCut w true := by simp only [jacobiPhiCut, ↓reduceIte, one_mul]; ring
      rw [he] at hh
      exact hh
    apply hh'.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (jacobiPhi_left_formula (Or.inr (by simpa using neg_ne_zero.mpr (ne_of_gt hz)))).symm
  · have hh := (hlin.mono_left nhdsWithin_le_nhds).sub
      ((hl'.const_mul 2).mul (hc.mono_left nhdsWithin_le_nhds))
    have hh' : Tendsto (fun z : ℂ => 2*z-1-2*Complex.sqrt (-z)*Complex.sqrt (1-z))
        (𝓝[{z : ℂ | z.im < 0}] (w : ℂ)) (𝓝 (jacobiPhiCut w false)) := by
      have he : 2*(w : ℂ)-1-2*(Complex.I*(Real.sqrt w : ℂ))*(Real.sqrt (1-w) : ℂ) =
          jacobiPhiCut w false := by simp only [jacobiPhiCut, Bool.false_eq_true, ↓reduceIte, neg_one_mul]; ring
      rw [he] at hh
      exact hh
    apply hh'.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (jacobiPhi_left_formula (Or.inr (by simpa using neg_ne_zero.mpr (ne_of_lt hz)))).symm

def jacobiLocalWeightCut (a b w : ℝ) (upper : Bool) : ℂ :=
  rhPhase (if upper then -a/2 else a/2)*((w^(a/2)*(1-w)^(b/2) : ℝ) : ℂ)

def jacobiLocalGaugeValue (N : ℕ) (W p : ℂ) : RHMatrix :=
  rhDiagonal (-Complex.I) Complex.I * rhDiagonal W⁻¹ W * rhDiagonal (p^N)⁻¹ (p^N)

def jacobiLocalGaugeCut (N : ℕ) (a b w : ℝ) (upper : Bool) : RHMatrix :=
  jacobiLocalGaugeValue N (jacobiLocalWeightCut a b w upper) (jacobiPhiCut w upper)

private theorem jacobiLocalWeightCut_ne_zero (a b : ℝ) {w : ℝ} (hw : w ∈ Ioo 0 1) (upper : Bool) :
    jacobiLocalWeightCut a b w upper ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr
    (mul_pos (Real.rpow_pos_of_pos hw.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hw.2) _)).ne')

private theorem jacobiPhiCut_ne_zero {w : ℝ} (hw : w ∈ Ioo 0 1) (upper : Bool) :
    jacobiPhiCut w upper ≠ 0 := by
  have hp := jacobiPhiCut_product hw
  cases upper
  · intro h; rw [h, mul_zero] at hp; norm_num at hp
  · intro h; rw [h, zero_mul] at hp; norm_num at hp

private theorem continuous_jacobiLocalDiagonal : Continuous (fun p : (ℂ × ℂ) => rhDiagonal p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal] <;> fun_prop

private theorem tendsto_jacobiLocalGaugeValue {l : Filter ℂ} {W p : ℂ → ℂ} {w q : ℂ}
    (N : ℕ) (hW : Tendsto W l (𝓝 w)) (hp : Tendsto p l (𝓝 q)) (hw : w ≠ 0) (hq : q ≠ 0) :
    Tendsto (fun z => jacobiLocalGaugeValue N (W z) (p z)) l (𝓝 (jacobiLocalGaugeValue N w q)) := by
  have h₁ := continuous_jacobiLocalDiagonal.tendsto (w⁻¹,w)
  have h₂ := continuous_jacobiLocalDiagonal.tendsto ((q^N)⁻¹,q^N)
  have hd₁ := h₁.comp ((hW.inv₀ hw).prodMk_nhds hW)
  have hd₂ := h₂.comp (((hp.pow N).inv₀ (pow_ne_zero N hq)).prodMk_nhds (hp.pow N))
  exact (tendsto_const_nhds.mul hd₁).mul hd₂

theorem jacobiLocalPhysicalGauge_boundary (N : ℕ) (a b : ℝ) {w : ℝ} (hw : w ∈ Ioo 0 1) :
    Tendsto (jacobiLocalPhysicalGauge N a b) (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ))
      (𝓝 (jacobiLocalGaugeCut N a b w true)) ∧
    Tendsto (jacobiLocalPhysicalGauge N a b) (𝓝[{z : ℂ | z.im < 0}] (w : ℂ))
      (𝓝 (jacobiLocalGaugeCut N a b w false)) := by
  obtain ⟨hWu,hWl⟩ := jacobiLocalWeightRoot_boundary a b hw
  obtain ⟨hpu,hpl⟩ := jacobiPhi_boundary hw
  exact ⟨tendsto_jacobiLocalGaugeValue N hWu hpu (jacobiLocalWeightCut_ne_zero a b hw true)
      (jacobiPhiCut_ne_zero hw true),
    tendsto_jacobiLocalGaugeValue N hWl hpl (jacobiLocalWeightCut_ne_zero a b hw false)
      (jacobiPhiCut_ne_zero hw false)⟩

private theorem jacobiLocalGaugeValue_interval_algebra {wp wm p q : ℂ}
    (hwp : wp ≠ 0) (hwm : wm ≠ 0) (hp : p*q=1) (N : ℕ) :
    (!![0,1;-1,0] : RHMatrix) * jacobiLocalGaugeValue N wm q * jacobiOuterJump (wp*wm) =
      jacobiLocalGaugeValue N wp p := by
  have hpn : p^N*q^N=1 := by rw [← mul_pow, hp, one_pow]
  have hpinv : (p^N)⁻¹=q^N := inv_eq_of_mul_eq_one_left (by simpa only [mul_comm] using hpn)
  have hqinv : (q^N)⁻¹=p^N := inv_eq_of_mul_eq_one_left hpn
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiLocalGaugeValue, jacobiOuterJump, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two,
      hpinv, hqinv, Complex.I_sq]
  all_goals field_simp
  all_goals ring

/-- The reversed model middle jump gives exactly the physical weighted Jacobi interval jump. -/
theorem jacobiLocalGaugeCut_interval_jump (N : ℕ) (a b : ℝ) {w : ℝ} (hw : w ∈ Ioo 0 1) :
    rhJump a 1 * jacobiLocalGaugeCut N a b w false *
      jacobiOuterJump ((w^a*(1-w)^b : ℝ) : ℂ) = jacobiLocalGaugeCut N a b w true := by
  have hprod : jacobiLocalWeightCut a b w true*jacobiLocalWeightCut a b w false =
      ((w^a*(1-w)^b : ℝ) : ℂ) := jacobiLocalWeightRoot_boundary_product a b hw
  rw [← hprod]
  exact jacobiLocalGaugeValue_interval_algebra (jacobiLocalWeightCut_ne_zero a b hw true)
    (jacobiLocalWeightCut_ne_zero a b hw false) (jacobiPhiCut_product hw) N

/-- Full Euclidean upper/lower approaches pull back to the opposite model middle sides. -/
theorem jacobiLocalCoordinate_full_cut_traces {N : ℕ} (hN : 0 < N) :
    ∀ᶠ w : ℝ in 𝓝[>] 0,
      Tendsto (jacobiLocalCoordinate N) (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ))
        (𝓝[rhSide 1 (-(jacobiHardEdgeRadius N w : ℂ)) false] (-(jacobiHardEdgeRadius N w : ℂ))) ∧
      Tendsto (jacobiLocalCoordinate N) (𝓝[{z : ℂ | z.im < 0}] (w : ℂ))
        (𝓝[rhSide 1 (-(jacobiHardEdgeRadius N w : ℂ)) true] (-(jacobiHardEdgeRadius N w : ℂ))) := by
  obtain ⟨δ, hδ, hrev⟩ := exists_ball_jacobiLocalCoordinate_side_reversal hN
  have hcast : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hA : AnalyticAt ℂ (jacobiLocalCoordinate N) 0 :=
    analyticAt_const.mul analyticAt_jacobiConformalPhase
  have hsmall : ∀ᶠ w : ℝ in 𝓝[>] 0, w < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [jacobiLocalCoordinate_upperCut, hcast.eventually hA.eventually_analyticAt,
    self_mem_nhdsWithin, hsmall] with w heq hA hw hwδ
  have hr := jacobiHardEdgeRadius_pos hN (show 0 < w from hw)
  have hcenter := heq N
  have hcont := hA.continuousAt.tendsto
  rw [hcenter] at hcont
  have hξray : -(jacobiHardEdgeRadius N w : ℂ) ∈ rhRay 1 := by
    refine ⟨jacobiHardEdgeRadius N w, hr, ?_⟩
    rw [rhRayDir_middle]
    ring
  obtain ⟨U, hU, hξU, hline⟩ := rhRay_local_line hξray
  have hnear := hcont.eventually (hU.mem_nhds hξU)
  have hwB : (w : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ w from le_of_lt hw)] using hwδ
  have hball := Metric.isOpen_ball.mem_nhds hwB
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnear,
      mem_nhdsWithin_of_mem_nhds hball] with z hz hzU hzB
    have hi := (hrev z hzB).1 hz
    have hdom := hline (jacobiLocalCoordinate N z) hzU (by
      simpa [rhRayDir_middle, div_neg, div_one] using neg_ne_zero.mpr hi.ne)
    refine ⟨hdom, ?_⟩
    simpa [rhSide, rhRayDir_middle] using hi
  · refine tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnear,
      mem_nhdsWithin_of_mem_nhds hball] with z hz hzU hzB
    have hi := (hrev z hzB).2 hz
    have hdom := hline (jacobiLocalCoordinate N z) hzU (by
      simpa [rhRayDir_middle, div_neg, div_one] using neg_ne_zero.mpr hi.ne')
    refine ⟨hdom, ?_⟩
    simpa [rhSide, rhRayDir_middle] using hi

/-- Actual full interval traces of (104), with the weighted Jacobi jump and no trace assumption. -/
theorem jacobiLocalParametrix_interval_jump {N : ℕ} (hN : 0 < N) {a x : ℝ} (b : ℝ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix} (hModel : ModelRH a x Ψ C) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ U L : RHMatrix,
      Tendsto (jacobiLocalParametrix N a b Ψ) (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 U) ∧
      Tendsto (jacobiLocalParametrix N a b Ψ) (𝓝[{z : ℂ | z.im < 0}] (w : ℂ)) (𝓝 L) ∧
      U = L*jacobiOuterJump ((w^a*(1-w)^b : ℝ) : ℂ) := by
  have hcast : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hE := hcast.eventually (analyticAt_jacobiLocalAnalyticPrefactor_zero N a b).eventually_analyticAt
  have hsmall : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [jacobiLocalCoordinate_full_cut_traces hN, hE, self_mem_nhdsWithin, hsmall]
    with w hcoord hE hw hw₁
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨hw,hw₁⟩
  have hr := jacobiHardEdgeRadius_pos hN (show 0 < w from hw)
  have hξray : -(jacobiHardEdgeRadius N w : ℂ) ∈ rhRay 1 := by
    refine ⟨jacobiHardEdgeRadius N w, hr, ?_⟩
    rw [rhRayDir_middle]
    ring
  obtain ⟨m,p,hm,hp,hjump⟩ := hModel.jumps 1 _ hξray
  obtain ⟨hGu,hGl⟩ := jacobiLocalPhysicalGauge_boundary N a b hwI
  refine ⟨jacobiLocalAnalyticPrefactor N a b (w : ℂ)*m*jacobiLocalGaugeCut N a b w true,
    jacobiLocalAnalyticPrefactor N a b (w : ℂ)*p*jacobiLocalGaugeCut N a b w false, ?_, ?_, ?_⟩
  · exact ((hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hm.comp hcoord.1)).mul hGu
  · exact ((hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hp.comp hcoord.2)).mul hGl
  · rw [hjump]
    simpa only [mul_assoc] using congrArg
      (fun A : RHMatrix => jacobiLocalAnalyticPrefactor N a b (w : ℂ)*m*A)
      (jacobiLocalGaugeCut_interval_jump N a b hwI).symm

theorem analyticAt_jacobiLocalPhysicalGauge (N : ℕ) (a b : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    AnalyticAt ℂ (jacobiLocalPhysicalGauge N a b) z := by
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  have hz₁ : z ≠ 1 := by intro h; simp [h] at hz
  have hW := analyticAt_jacobiLocalWeightRoot_nonreal a b hz
  have hW₀ := jacobiLocalWeightRoot_ne_zero a b hz₀ hz₁
  have hφ := (analyticAt_jacobiPhi (Or.inl hz)).pow N
  have hφ₀ := pow_ne_zero N (jacobiPhi_ne_zero z)
  exact (analyticAt_const.mul (analyticAt_rhDiagonal_comp (hW.inv hW₀) hW)).mul
    (analyticAt_rhDiagonal_comp (hφ.inv hφ₀) hφ)

private theorem jacobi_phase_half_sq (a : ℝ) : rhPhase (a/2)^2 = rhPhase a := by
  unfold rhPhase
  rw [pow_two, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem jacobiLocalWeightRoot_sq_upper (a b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    jacobiLocalWeightRoot a b z^2 = rhPhase (-a)*(z^(a : ℂ)*(1-z)^(b : ℂ)) := by
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  have hz₁ : 1-z ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; linarith
  rw [jacobiLocalWeightRoot_upper a b hz, mul_pow, mul_pow,
    show (-a/2 : ℝ) = (-a)/2 by ring, jacobi_phase_half_sq,
    pow_two (z^((a : ℂ)/2)), ← Complex.cpow_add _ _ hz₀,
    pow_two ((1-z)^((b : ℂ)/2)), ← Complex.cpow_add _ _ hz₁]
  rw [show (a : ℂ)/2+(a : ℂ)/2 = (a : ℂ) by ring,
    show (b : ℂ)/2+(b : ℂ)/2 = (b : ℂ) by ring]
  ring

theorem jacobiLocalWeightRoot_sq_lower (a b : ℝ) {z : ℂ} (hz : z.im < 0) :
    jacobiLocalWeightRoot a b z^2 = rhPhase a*(z^(a : ℂ)*(1-z)^(b : ℂ)) := by
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  have hz₁ : 1-z ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; linarith
  rw [jacobiLocalWeightRoot_lower a b hz, mul_pow, mul_pow, jacobi_phase_half_sq,
    pow_two (z^((a : ℂ)/2)), ← Complex.cpow_add _ _ hz₀,
    pow_two ((1-z)^((b : ℂ)/2)), ← Complex.cpow_add _ _ hz₁]
  rw [show (a : ℂ)/2+(a : ℂ)/2 = (a : ℂ) by ring,
    show (b : ℂ)/2+(b : ℂ)/2 = (b : ℂ) by ring]
  ring

/-- The lower lens entry in donor (53). -/
def jacobiLocalLensScalar (N : ℕ) (a b : ℝ) (z : ℂ) : ℂ :=
  ((z^(a : ℂ)*(1-z)^(b : ℂ))*(jacobiPhi z^N)^2)⁻¹

private theorem jacobiLocalGaugeValue_lens_algebra {W p c w : ℂ}
    (hW : W ≠ 0) (hp : p ≠ 0) (hw : w ≠ 0) (h : W^2=c*w) (N : ℕ) :
    rhLower c * jacobiLocalGaugeValue N W p * rhLower ((w*(p^N)^2)⁻¹) =
      jacobiLocalGaugeValue N W p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiLocalGaugeValue, rhLower, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring_nf
  linear_combination Complex.I*h

/-- Upper physical lens: its outward orientation reverses the inward model third-ray jump. -/
theorem jacobiLocalPhysicalGauge_upper_lens (N : ℕ) (a b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    rhJump a 2 * jacobiLocalPhysicalGauge N a b z * rhLower (jacobiLocalLensScalar N a b z) =
      jacobiLocalPhysicalGauge N a b z := by
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  have hz₁ : z ≠ 1 := by intro h; simp [h] at hz
  have hw : z^(a : ℂ)*(1-z)^(b : ℂ) ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hz₀))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (sub_ne_zero.mpr hz₁.symm)))
  exact jacobiLocalGaugeValue_lens_algebra (jacobiLocalWeightRoot_ne_zero a b hz₀ hz₁)
    (jacobiPhi_ne_zero z) hw (jacobiLocalWeightRoot_sq_upper a b hz) N

/-- Lower physical lens: its outward orientation reverses the inward model first-ray jump. -/
theorem jacobiLocalPhysicalGauge_lower_lens (N : ℕ) (a b : ℝ) {z : ℂ} (hz : z.im < 0) :
    rhJump a 0 * jacobiLocalPhysicalGauge N a b z * rhLower (jacobiLocalLensScalar N a b z) =
      jacobiLocalPhysicalGauge N a b z := by
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  have hz₁ : z ≠ 1 := by intro h; simp [h] at hz
  have hw : z^(a : ℂ)*(1-z)^(b : ℂ) ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hz₀))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (sub_ne_zero.mpr hz₁.symm)))
  exact jacobiLocalGaugeValue_lens_algebra (jacobiLocalWeightRoot_ne_zero a b hz₀ hz₁)
    (jacobiPhi_ne_zero z) hw (jacobiLocalWeightRoot_sq_lower a b hz) N

/-- The physical lenses point away from zero, so their trace signs reverse the model signs. -/
def jacobiLocalLensSide (N : ℕ) (j : Fin 3) (z : ℂ) (plus : Bool) : Set ℂ :=
  (jacobiLocalCoordinate N) ⁻¹' rhSide j (jacobiLocalCoordinate N z) (!plus)

private theorem jacobiLocalParametrix_lens_trace {N : ℕ} {a b x : ℝ}
    {Ψ : ℂ → RHMatrix} {C : RHMatrix} (hModel : ModelRH a x Ψ C)
    {j : Fin 3} {z : ℂ} (hξ : jacobiLocalCoordinate N z ∈ rhRay j) (hzi : z.im ≠ 0)
    (hE : ContinuousAt (jacobiLocalAnalyticPrefactor N a b) z)
    (hξc : ContinuousAt (jacobiLocalCoordinate N) z)
    (hGauge : rhJump a j*jacobiLocalPhysicalGauge N a b z*
      rhLower (jacobiLocalLensScalar N a b z) = jacobiLocalPhysicalGauge N a b z) :
    ∃ U L : RHMatrix,
      Tendsto (jacobiLocalParametrix N a b Ψ) (𝓝[jacobiLocalLensSide N j z true] z) (𝓝 U) ∧
      Tendsto (jacobiLocalParametrix N a b Ψ) (𝓝[jacobiLocalLensSide N j z false] z) (𝓝 L) ∧
      U = L*rhLower (jacobiLocalLensScalar N a b z) := by
  obtain ⟨m,p,hm,hp,hjump⟩ := hModel.jumps j _ hξ
  have hmap (side : Bool) : Tendsto (jacobiLocalCoordinate N) (𝓝[jacobiLocalLensSide N j z side] z)
      (𝓝[rhSide j (jacobiLocalCoordinate N z) (!side)] (jacobiLocalCoordinate N z)) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨hξc.tendsto.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  have hG := (analyticAt_jacobiLocalPhysicalGauge N a b hzi).continuousAt
  refine ⟨jacobiLocalAnalyticPrefactor N a b z*m*jacobiLocalPhysicalGauge N a b z,
    jacobiLocalAnalyticPrefactor N a b z*p*jacobiLocalPhysicalGauge N a b z, ?_, ?_, ?_⟩
  · exact ((hE.tendsto.mono_left nhdsWithin_le_nhds).mul (hm.comp (hmap true))).mul
      (hG.tendsto.mono_left nhdsWithin_le_nhds)
  · exact ((hE.tendsto.mono_left nhdsWithin_le_nhds).mul (hp.comp (hmap false))).mul
      (hG.tendsto.mono_left nhdsWithin_le_nhds)
  · rw [hjump]
    simpa only [mul_assoc] using congrArg
      (fun A : RHMatrix => jacobiLocalAnalyticPrefactor N a b z*m*A) hGauge.symm

/-- Both actual physical lens jumps of (104), with their outward orientation and literal entry (53). -/
theorem exists_ball_jacobiLocalParametrix_lens_jumps {N : ℕ} (hN : 0 < N) {a x : ℝ} (b : ℝ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix} (hModel : ModelRH a x Ψ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (j : Fin 3) z, z ∈ Metric.ball (0 : ℂ) δ →
      jacobiLocalCoordinate N z ∈ rhRay j →
      ((j=2 ∧ 0 < z.im) ∨ (j=0 ∧ z.im < 0)) →
      ∃ U L : RHMatrix,
        Tendsto (jacobiLocalParametrix N a b Ψ) (𝓝[jacobiLocalLensSide N j z true] z) (𝓝 U) ∧
        Tendsto (jacobiLocalParametrix N a b Ψ) (𝓝[jacobiLocalLensSide N j z false] z) (𝓝 L) ∧
        U = L*rhLower (jacobiLocalLensScalar N a b z) := by
  have hA : AnalyticAt ℂ (jacobiLocalCoordinate N) 0 :=
    analyticAt_const.mul analyticAt_jacobiConformalPhase
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    ((analyticAt_jacobiLocalAnalyticPrefactor_zero N a b).eventually_analyticAt.and hA.eventually_analyticAt)
  refine ⟨δ,hδ,?_⟩
  intro j z hz hξ hcase
  have hh := hd (by simpa only [Metric.mem_ball] using hz)
  have hzi : z.im ≠ 0 := hcase.elim (fun h => h.2.ne') (fun h => h.2.ne)
  apply jacobiLocalParametrix_lens_trace hModel hξ hzi hh.1.continuousAt hh.2.continuousAt
  rcases hcase with ⟨rfl,hi⟩ | ⟨rfl,hi⟩
  · exact jacobiLocalPhysicalGauge_upper_lens N a b hi
  · exact jacobiLocalPhysicalGauge_lower_lens N a b hi

/-- The pulled-back lens trace filters are nontrivial; the full traces above are not vacuous. -/
theorem exists_ball_jacobiLocalLensSide_neBot {N : ℕ} (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (j : Fin 3) z, z ∈ Metric.ball (0 : ℂ) δ →
      jacobiLocalCoordinate N z ∈ rhRay j → ∀ side : Bool,
        (𝓝[jacobiLocalLensSide N j z side] z).NeBot := by
  have hA : AnalyticAt ℂ (jacobiLocalCoordinate N) 0 :=
    analyticAt_const.mul analyticAt_jacobiConformalPhase
  have hderiv : deriv (jacobiLocalCoordinate N) 0 ≠ 0 := by
    rw [(hasDerivAt_jacobiLocalCoordinate_zero N).deriv]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne'))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (hA.eventually_analyticAt.and (hA.deriv.continuousAt.eventually_ne hderiv))
  refine ⟨δ,hδ,?_⟩
  intro j z hz hξ side
  have hh := hd (by simpa only [Metric.mem_ball] using hz)
  have hmap := hh.1.hasStrictDerivAt.map_nhds_eq hh.2
  have hξ₀ : jacobiLocalCoordinate N z ≠ 0 := by
    obtain ⟨r,hr,heq⟩ := hξ
    rw [heq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hcircle := nhdsWithin_rhSide_circle_neBot hξ (norm_pos_iff.mpr hξ₀) rfl (!side)
  have hside : (𝓝[rhSide j (jacobiLocalCoordinate N z) (!side)] (jacobiLocalCoordinate N z)).NeBot :=
    hcircle.mono (nhdsWithin_mono _ inter_subset_left)
  apply Filter.NeBot.of_map (m := jacobiLocalCoordinate N)
  have heq : Filter.map (jacobiLocalCoordinate N) (𝓝[jacobiLocalLensSide N j z side] z) =
      𝓝[rhSide j (jacobiLocalCoordinate N z) (!side)] (jacobiLocalCoordinate N z) := by
    simp only [jacobiLocalLensSide, nhdsWithin, map_inf_principal_preimage, hmap]
  rw [heq]
  exact hside

theorem analyticAt_jacobiLocalPhysicalGauge_left (N : ℕ) (a b : ℝ) {z : ℂ}
    (hz : -z ∈ Complex.slitPlane) (hz₁ : 1-z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (jacobiLocalPhysicalGauge N a b) z := by
  have hz₀ : z ≠ 0 := fun h => Complex.zero_notMem_slitPlane (by simpa [h] using hz)
  have hz₁' : z ≠ 1 := fun h => Complex.zero_notMem_slitPlane (by simpa [h] using hz₁)
  have hW := analyticAt_jacobiLocalWeightRoot a b hz hz₁
  have hW₀ := jacobiLocalWeightRoot_ne_zero a b hz₀ hz₁'
  have hφ := (analyticAt_jacobiPhi_left hz hz₁).pow N
  have hφ₀ := pow_ne_zero N (jacobiPhi_ne_zero z)
  exact (analyticAt_const.mul (analyticAt_rhDiagonal_comp (hW.inv hW₀) hW)).mul
    (analyticAt_rhDiagonal_comp (hφ.inv hφ₀) hφ)

/-- The concrete local solution is analytic off its pulled-back model contour and has determinant one. -/
theorem exists_ball_jacobiLocalParametrix_analytic_det {N : ℕ} (hN : 0 < N) {a x : ℝ} (b : ℝ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix} (hModel : ModelRH a x Ψ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ jacobiLocalSlitDisk δ,
      jacobiLocalCoordinate N z ∈ rhDomain →
        AnalyticAt ℂ (jacobiLocalParametrix N a b Ψ) z ∧
        (jacobiLocalParametrix N a b Ψ z).det = 1 := by
  obtain ⟨δE,hδE,hEA,hED,_⟩ := exists_ball_jacobiLocalPrefactor hN a b
  have hA : AnalyticAt ℂ (jacobiLocalCoordinate N) 0 :=
    analyticAt_const.mul analyticAt_jacobiConformalPhase
  obtain ⟨δA,hδA,hAD⟩ := Metric.eventually_nhds_iff.mp hA.eventually_analyticAt
  let δ := min δE (min δA (1/2))
  have hδ : 0 < δ := lt_min hδE (lt_min hδA (by norm_num))
  refine ⟨δ,hδ,?_⟩
  intro z hz hξ
  have hzE : z ∈ Metric.ball (0 : ℂ) δE := Metric.ball_subset_ball (min_le_left _ _) hz.1
  have hCoord := hAD (lt_of_lt_of_le (by simpa only [Metric.mem_ball] using hz.1)
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hn : ‖z‖ < 1/2 := lt_of_lt_of_le
    (by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz.1)
    ((min_le_right _ _).trans (min_le_right _ _))
  have hz₁ : 1-z ∈ Complex.slitPlane := by
    apply Or.inl
    have hh := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hz₀ : z ≠ 0 := fun h => Complex.zero_notMem_slitPlane (by simpa [h] using hz.2)
  have hz₁' : z ≠ 1 := fun h => Complex.zero_notMem_slitPlane (by simpa [h] using hz₁)
  constructor
  · exact (((hEA z hzE).mul ((hModel.analytic _ hξ).comp_of_eq hCoord rfl)).mul
      (analyticAt_jacobiLocalPhysicalGauge_left N a b hz.2 hz₁))
  · simp only [jacobiLocalParametrix, Matrix.det_mul, hED z hzE,
      hModel.det_eq_one hξ, det_jacobiLocalPhysicalGauge N a b hz₀ hz₁', one_mul]

/-- The upper-lens undoing factor, including the finite Jacobi time gauge. -/
def jacobiLocalUpperUndoValue (N : ℕ) (a b t w : ℝ) : RHMatrix :=
  rhLower ((((w^a*(1-w)^b : ℝ) : ℂ)*(jacobiPhiCut w true^N)^2)⁻¹) *
    rhDiagonal (jacobiPhiCut w true^N) (jacobiPhiCut w true^N)⁻¹ *
    rhDiagonal ((Real.exp (t/(2*w)) : ℝ) : ℂ) (((Real.exp (t/(2*w)) : ℝ) : ℂ)⁻¹)

private theorem jacobiLocal_upper_undo_algebra {q S p e : ℂ}
    (hq : q ≠ 0) (hS : S ≠ 0) (hp : p ≠ 0) (he : e ≠ 0) (N : ℕ) :
    jacobiLocalGaugeValue N (q*S) p * rhLower ((S^2*(p^N)^2)⁻¹) *
      rhDiagonal (p^N) (p^N)⁻¹ * rhDiagonal e e⁻¹ =
      rhDiagonal (-Complex.I*q⁻¹) (-Complex.I*q⁻¹)⁻¹ * rhLower 1 *
        rhDiagonal (S⁻¹*e) (S⁻¹*e)⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiLocalGaugeValue, rhLower, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

/-- Exact upper-cut phase and weight cancellation in the reconstruction (162). -/
theorem jacobiLocalGaugeCut_upper_undo (N : ℕ) (a b t : ℝ) {w : ℝ} (hw : w ∈ Ioo 0 1) :
    jacobiLocalGaugeCut N a b w true * jacobiLocalUpperUndoValue N a b t w =
      rhDiagonal (rhPhase ((a-1)/2)) (rhPhase ((a-1)/2))⁻¹ * rhLower 1 *
        rhDiagonal (jacobiHardEdgeWeightInverseHalf a b t w) (jacobiHardEdgeWeightInverseHalf a b t w)⁻¹ := by
  let S : ℂ := ((w^(a/2)*(1-w)^(b/2) : ℝ) : ℂ)
  let e : ℂ := Real.exp (t/(2*w))
  have hS : S ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (Real.rpow_pos_of_pos hw.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hw.2) _)).ne'
  have hsReal : (w^(a/2)*(1-w)^(b/2))^2 = w^a*(1-w)^b := by
    rw [mul_pow, pow_two (w^(a/2)), pow_two ((1-w)^(b/2)),
      ← Real.rpow_add hw.1, ← Real.rpow_add (sub_pos.mpr hw.2),
      show a/2+a/2=a by ring, show b/2+b/2=b by ring]
  have hS2 : S^2 = ((w^a*(1-w)^b : ℝ) : ℂ) := by
    simpa only [S, ← Complex.ofReal_pow] using congrArg Complex.ofReal hsReal
  have hD : S⁻¹*e = jacobiHardEdgeWeightInverseHalf a b t w := by
    unfold jacobiHardEdgeWeightInverseHalf
    dsimp [S,e]
    rw [show -a/2 = -(a/2) by ring, show -b/2 = -(b/2) by ring,
      Real.rpow_neg hw.1.le, Real.rpow_neg (sub_nonneg.mpr hw.2.le)]
    push_cast
    simp only [mul_inv]
  have hphase : -Complex.I*(rhPhase (-a/2))⁻¹ = rhPhase ((a-1)/2) := by
    unfold rhPhase
    rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hh := jacobiLocal_upper_undo_algebra (Complex.exp_ne_zero _) hS
    (jacobiPhiCut_ne_zero hw true) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') N
      (q := rhPhase (-a/2)) (e := e)
  rw [hS2, hD, hphase] at hh
  simpa only [jacobiLocalGaugeCut, jacobiLocalWeightCut, jacobiLocalUpperUndoValue,
    ↓reduceIte, mul_assoc, S, e] using hh

/-- The actual upper trace of (104), after undoing the upper lens, has the exact factors in (162). -/
theorem jacobiLocalParametrix_upper_reconstruction {N : ℕ} (hN : 0 < N) {a x : ℝ} (b t : ℝ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix} (hModel : ModelRH a x Ψ C) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ m U : RHMatrix,
      rhTrace Ψ 1 (-(jacobiHardEdgeRadius N w : ℂ)) false m ∧
      Tendsto (jacobiLocalParametrix N a b Ψ) (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 U) ∧
      U*jacobiLocalUpperUndoValue N a b t w =
        jacobiLocalAnalyticPrefactor N a b (w : ℂ)*m*
          rhDiagonal (rhPhase ((a-1)/2)) (rhPhase ((a-1)/2))⁻¹ * rhLower 1 *
          rhDiagonal (jacobiHardEdgeWeightInverseHalf a b t w) (jacobiHardEdgeWeightInverseHalf a b t w)⁻¹ := by
  have hcast : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hE := hcast.eventually (analyticAt_jacobiLocalAnalyticPrefactor_zero N a b).eventually_analyticAt
  have hsmall : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [jacobiLocalCoordinate_full_cut_traces hN, hE, self_mem_nhdsWithin, hsmall]
    with w hcoord hE hw hw₁
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨hw,hw₁⟩
  have hr := jacobiHardEdgeRadius_pos hN (show 0 < w from hw)
  have hξray : -(jacobiHardEdgeRadius N w : ℂ) ∈ rhRay 1 := by
    refine ⟨jacobiHardEdgeRadius N w,hr,?_⟩
    rw [rhRayDir_middle]
    ring
  obtain ⟨m,p,hm,hp,hjump⟩ := hModel.jumps 1 _ hξray
  have hGu := (jacobiLocalPhysicalGauge_boundary N a b hwI).1
  refine ⟨m,jacobiLocalAnalyticPrefactor N a b (w : ℂ)*m*jacobiLocalGaugeCut N a b w true,hm,?_,?_⟩
  · exact ((hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hm.comp hcoord.1)).mul hGu
  · simpa only [mul_assoc] using congrArg
      (fun A : RHMatrix => jacobiLocalAnalyticPrefactor N a b (w : ℂ)*m*A)
      (jacobiLocalGaugeCut_upper_undo N a b t hwI)

private theorem norm_jacobiLocalWeight_balance {N : ℕ} (hN : 0 < N) (a b : ℝ) {z : ℂ}
    (hz : z ≠ 0) (hF : jacobiConformalFactor z ≠ 0) :
    ‖jacobiLocalWeightRoot a b z * jacobiLocalCoordinate N z^(-(a : ℂ)/2)‖ =
      (4*(N : ℝ)^2)^(-a/2)*‖jacobiConformalFactor z‖^(-a/2)*‖1-z‖^(b/2) := by
  have hn : 0 < 4*(N : ℝ)^2 := by positivity
  have hzN : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hFN : 0 < ‖jacobiConformalFactor z‖ := norm_pos_iff.mpr hF
  have hξ : ‖jacobiLocalCoordinate N z‖ = 4*(N : ℝ)^2*‖z‖*‖jacobiConformalFactor z‖ := by
    simp only [jacobiLocalCoordinate, jacobiConformalPhase_eq_factor, norm_mul, norm_pow,
      Complex.norm_natCast, norm_neg, Complex.norm_ofNat]
    ring
  rw [norm_mul, jacobiLocalWeightRoot, norm_mul,
    show (a : ℂ)/2 = ((a/2 : ℝ) : ℂ) by push_cast; rfl,
    show (b : ℂ)/2 = ((b/2 : ℝ) : ℂ) by push_cast; rfl,
    show -(a : ℂ)/2 = ((-a/2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, Complex.norm_cpow_real, Complex.norm_cpow_real, norm_neg, hξ,
    Real.mul_rpow (mul_pos hn hzN).le hFN.le, Real.mul_rpow hn.le hzN.le]
  have hc : ‖z‖^(a/2)*‖z‖^(-a/2) = 1 := by
    rw [← Real.rpow_add hzN, show a/2+-a/2=0 by ring, Real.rpow_zero]
  calc
    _ = (4*(N : ℝ)^2)^(-a/2)*‖jacobiConformalFactor z‖^(-a/2)*‖1-z‖^(b/2)*
        (‖z‖^(a/2)*‖z‖^(-a/2)) := by ring
    _ = _ := by rw [hc, mul_one]

/-- The precise scalar left after the finite time and model-origin singular factors cancel. -/
def jacobiLocalOriginBalance (N : ℕ) (a b : ℝ) (t z : ℂ) : ℂ :=
  jacobiLocalWeightRoot a b z * jacobiLocalCoordinate N z^(-(a : ℂ)/2) *
    Complex.exp (-(2*(N : ℂ)^2*t)/jacobiLocalCoordinate N z-t/(2*z))

/-- Concrete bounded origin balance, valid for all real endpoint shapes and complex time. -/
theorem exists_ball_jacobiLocalOriginBalance_bound {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    ∃ δ C K : ℝ, 0 < δ ∧ 0 < C ∧ 0 < K ∧ ∀ (z t : ℂ), ‖z‖ < δ → z ≠ 0 →
      ‖jacobiLocalOriginBalance N a b t z‖ ≤ C*Real.exp (K*‖t‖) := by
  obtain ⟨δT,K,hδT,hK,_,hT⟩ := exists_ball_jacobiLocalDeformation_uniform
  have hband : ∀ᶠ z in 𝓝 (0 : ℂ), ‖jacobiConformalFactor z-1‖ < 1/2 := by
    have hb := analyticAt_jacobiConformalFactor.continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))
    simpa only [jacobiConformalFactor_zero, Metric.mem_ball, dist_eq_norm] using hb
  obtain ⟨δF,hδF,hF⟩ := Metric.eventually_nhds_iff.mp hband
  let δ := min δT (min δF (1/2))
  let C := (4*(N : ℝ)^2)^(-a/2) * (2 : ℝ)^|a/2| * (2 : ℝ)^|b/2|
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ,C,K,lt_min hδT (lt_min hδF (by norm_num)),hC,hK,?_⟩
  intro z t hz hz₀
  have hzT : ‖z‖ < δT := lt_of_lt_of_le hz (min_le_left _ _)
  have hzF : ‖z‖ < δF := lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _))
  have hzHalf : ‖z‖ < 1/2 := lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_right _ _))
  have hf := hF (by simpa only [dist_eq_norm, sub_zero] using hzF)
  have hFl : 1/2 ≤ ‖jacobiConformalFactor z‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) (jacobiConformalFactor z)
    rw [norm_one, norm_sub_rev] at hh
    linarith
  have hFu : ‖jacobiConformalFactor z‖ ≤ 2 := by
    have hh := norm_le_norm_add_norm_sub (1 : ℂ) (jacobiConformalFactor z)
    rw [norm_one, norm_sub_rev] at hh
    linarith
  have hFn : jacobiConformalFactor z ≠ 0 := by
    intro h
    simp [h] at hFl
    norm_num at hFl
  have hGl : 1/2 ≤ ‖1-z‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at hh
    linarith
  have hGu : ‖1-z‖ ≤ 2 := by
    have hh := norm_sub_le (1 : ℂ) z
    rw [norm_one] at hh
    linarith
  have hpower : ‖jacobiLocalWeightRoot a b z*jacobiLocalCoordinate N z^(-(a : ℂ)/2)‖ ≤ C := by
    rw [norm_jacobiLocalWeight_balance hN a b hz₀ hFn]
    have h₁ := jacobiOuter_rpow_bound (-a/2) hFl hFu
    have h₂ := jacobiOuter_rpow_bound (b/2) hGl hGu
    have h₁' : ‖jacobiConformalFactor z‖^(-a/2) ≤ (2 : ℝ)^|a/2| := by
      simpa only [show -a/2=-(a/2) by ring, abs_neg] using h₁
    dsimp [C]
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul h₁' h₂ (by positivity) (by positivity))
      (show 0 ≤ (4*(N : ℝ)^2)^(-a/2) by positivity)
    simpa only [mul_assoc] using hm
  have heq : -(2*(N : ℂ)^2*t)/jacobiLocalCoordinate N z-t/(2*z) =
      (-t)*jacobiLocalDeformationCorrection z := by
    have hh := jacobiLocalDeformation_timeScaling hN hz₀ hFn (-t)
    convert hh using 1 <;> ring
  have hb := (hT N hN z (-t) hzT hz₀).2
  simp only [norm_neg] at hb
  rw [jacobiLocalOriginBalance, norm_mul, heq]
  exact mul_le_mul hpower hb (norm_nonneg _) hC.le

end PainleveOrthogonalSymplectic
end
