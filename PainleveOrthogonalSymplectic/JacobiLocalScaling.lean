module

public import PainleveOrthogonalSymplectic.JacobiConformalPhase
public import PainleveOrthogonalSymplectic.JacobiHardEdgeGauge
import Mathlib.Tactic

/-! Exact finite-degree scaling of the holomorphic Jacobi endpoint coordinate. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The actual model argument `ξ=N²f₀(z)`. -/
def jacobiLocalCoordinate (N : ℕ) (z : ℂ) : ℂ := (N : ℂ)^2 * jacobiConformalPhase z

/-- The coherently chosen square root of `N²f₀`, before crossing its cut. -/
def jacobiLocalLogRoot (N : ℕ) (z : ℂ) : ℂ :=
  (N : ℂ) * Complex.log (jacobiPhi z / jacobiPhi 0)

theorem jacobiLocalLogRoot_sq (N : ℕ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), jacobiLocalLogRoot N z ^ 2 = jacobiLocalCoordinate N z := by
  filter_upwards [jacobiConformalPhase_eq_logPhase] with z hz
  simp only [jacobiLocalLogRoot, jacobiLocalCoordinate, hz, jacobiLogPhase, mul_pow]

/-- The scalar cancellation behind (105), with its branch stated explicitly. -/
theorem jacobiLocalLogRoot_exp_cancel (N : ℕ) (z : ℂ) :
    Complex.exp (jacobiLocalLogRoot N z) * (jacobiPhi z ^ N)⁻¹ = (-1 : ℂ)^N := by
  have hp : jacobiPhi z / jacobiPhi 0 ≠ 0 :=
    div_ne_zero (jacobiPhi_ne_zero z) (by simp)
  rw [jacobiLocalLogRoot, Complex.exp_nat_mul, Complex.exp_log hp, div_pow,
    jacobiPhi_zero, div_eq_mul_inv, mul_assoc,
    mul_comm ((-1 : ℂ)^N)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero N (jacobiPhi_ne_zero z)), one_mul]
  rw [← inv_pow, inv_neg, inv_one]

theorem jacobiLocalLogRoot_exp (N : ℕ) (z : ℂ) :
    Complex.exp (jacobiLocalLogRoot N z) = (-1 : ℂ)^N * jacobiPhi z ^ N := by
  have h := jacobiLocalLogRoot_exp_cancel N z
  have hp := pow_ne_zero N (jacobiPhi_ne_zero z)
  calc
    Complex.exp (jacobiLocalLogRoot N z) =
        (Complex.exp (jacobiLocalLogRoot N z) * (jacobiPhi z ^ N)⁻¹) * jacobiPhi z ^ N := by
          rw [mul_assoc, inv_mul_cancel₀ hp, mul_one]
    _ = _ := by rw [h]

/-- Exact diagonal cancellation, also retaining an arbitrary nonzero weight-root factor. -/
theorem jacobiLocalLogRoot_diagonal_cancel (N : ℕ) (z W : ℂ) (hW : W ≠ 0) :
    rhDiagonal (Complex.exp (jacobiLocalLogRoot N z))
        (Complex.exp (jacobiLocalLogRoot N z))⁻¹ *
      rhDiagonal W⁻¹ W * rhDiagonal (jacobiPhi z ^ N)⁻¹ (jacobiPhi z ^ N) =
      rhDiagonal ((-1 : ℂ)^N * W⁻¹) ((-1 : ℂ)^N * W) := by
  have hp : jacobiPhi z ^ N ≠ 0 := pow_ne_zero N (jacobiPhi_ne_zero z)
  have hs : ((-1 : ℂ)^N)⁻¹ = (-1 : ℂ)^N := by rw [← inv_pow, inv_neg, inv_one]
  rw [rhDiagonal_mul_diagonal, rhDiagonal_mul_diagonal, jacobiLocalLogRoot_exp,
    mul_inv, hs]
  congr 1 <;> field_simp

/-- The diagonal `D₀` in (100), for a supplied value of the nonzero root `W̃`. -/
def jacobiLocalMatchingDiagonal (N : ℕ) (W : ℂ) : RHMatrix :=
  rhDiagonal ((-1 : ℂ)^N*W*Complex.I) (((-1 : ℂ)^N*W*Complex.I)⁻¹)

theorem det_jacobiLocalMatchingDiagonal (N : ℕ) {W : ℂ} (hW : W ≠ 0) :
    (jacobiLocalMatchingDiagonal N W).det = 1 := by
  rw [jacobiLocalMatchingDiagonal, det_rhDiagonal, mul_inv_cancel₀]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero N (by norm_num)) hW) Complex.I_ne_zero

theorem inv_jacobiLocalMatchingDiagonal (N : ℕ) {W : ℂ} (hW : W ≠ 0) :
    (jacobiLocalMatchingDiagonal N W)⁻¹ =
      rhDiagonal (((-1 : ℂ)^N*W*Complex.I)⁻¹) ((-1 : ℂ)^N*W*Complex.I) := by
  have hq : (-1 : ℂ)^N*W*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero N (by norm_num)) hW) Complex.I_ne_zero
  apply Matrix.inv_eq_right_inv
  rw [jacobiLocalMatchingDiagonal, rhDiagonal_mul_diagonal,
    mul_inv_cancel₀ hq, inv_mul_cancel₀ hq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal]

/-- Equation (105), with both scalar powers and the quarter-turn phase explicit.
The output is written as the reciprocal determinant-one diagonal. -/
theorem jacobiLocalLogRoot_cancellation_105 (N : ℕ) (z W : ℂ) (hW : W ≠ 0) :
    rhDiagonal (Complex.exp (jacobiLocalLogRoot N z))
        (Complex.exp (jacobiLocalLogRoot N z))⁻¹ *
      rhDiagonal (-Complex.I) Complex.I * rhDiagonal W⁻¹ W *
      rhDiagonal (jacobiPhi z ^ N)⁻¹ (jacobiPhi z ^ N) =
      rhDiagonal (((-1 : ℂ)^N*W*Complex.I)⁻¹) ((-1 : ℂ)^N*W*Complex.I) := by
  have hp : jacobiPhi z ^ N ≠ 0 := pow_ne_zero N (jacobiPhi_ne_zero z)
  have hs : ((-1 : ℂ)^N)⁻¹ = (-1 : ℂ)^N := by rw [← inv_pow, inv_neg, inv_one]
  rw [rhDiagonal_mul_diagonal, rhDiagonal_mul_diagonal, rhDiagonal_mul_diagonal,
    jacobiLocalLogRoot_exp, mul_inv, hs]
  congr 1 <;> field_simp
  ring_nf
  simp [Complex.I_sq, show N*2=2*N by omega, pow_mul]

theorem jacobiLocalLogRoot_cancellation_105_inv (N : ℕ) (z W : ℂ) (hW : W ≠ 0) :
    rhDiagonal (Complex.exp (jacobiLocalLogRoot N z))
        (Complex.exp (jacobiLocalLogRoot N z))⁻¹ *
      rhDiagonal (-Complex.I) Complex.I * rhDiagonal W⁻¹ W *
      rhDiagonal (jacobiPhi z ^ N)⁻¹ (jacobiPhi z ^ N) =
      (jacobiLocalMatchingDiagonal N W)⁻¹ := by
  rw [inv_jacobiLocalMatchingDiagonal N hW]
  exact jacobiLocalLogRoot_cancellation_105 N z W hW

@[simp] theorem jacobiLocalCoordinate_zero (N : ℕ) : jacobiLocalCoordinate N 0 = 0 := by
  simp [jacobiLocalCoordinate]

theorem hasDerivAt_jacobiLocalCoordinate_zero (N : ℕ) :
    HasDerivAt (jacobiLocalCoordinate N) (-4*(N : ℂ)^2) 0 := by
  change HasDerivAt (fun z : ℂ => (N : ℂ)^2*jacobiConformalPhase z) (-4*(N : ℂ)^2) 0
  convert hasDerivAt_jacobiConformalPhase_zero.const_mul ((N : ℂ)^2) using 1
  ring

/-- Uniform finite-degree comparison; the disk does not depend on `N`. -/
theorem exists_ball_jacobiLocalCoordinate_norm_bounds :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (z : ℂ), ‖z‖ < δ →
      2*(N : ℝ)^2*‖z‖ ≤ ‖jacobiLocalCoordinate N z‖ ∧
      ‖jacobiLocalCoordinate N z‖ ≤ 6*(N : ℝ)^2*‖z‖ := by
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ), jacobiConformalFactor z ∈ Metric.ball 1 (1/2) := by
    simpa only [jacobiConformalFactor_zero, Metric.mem_ball] using
      analyticAt_jacobiConformalFactor.continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hc
  refine ⟨δ, hδ, ?_⟩
  intro N z hz
  have hb : ‖jacobiConformalFactor z-1‖ < 1/2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hd (by simpa only [dist_eq_norm, sub_zero] using hz)
  have hlo : 1/2 ≤ ‖jacobiConformalFactor z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (jacobiConformalFactor z)
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hhi : ‖jacobiConformalFactor z‖ ≤ 3/2 := by
    have h := norm_le_norm_add_norm_sub (1 : ℂ) (jacobiConformalFactor z)
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hn : ‖jacobiLocalCoordinate N z‖ =
      4*(N : ℝ)^2*‖z‖*‖jacobiConformalFactor z‖ := by
    simp only [jacobiLocalCoordinate, jacobiConformalPhase_eq_factor, norm_mul,
      norm_pow, Complex.norm_natCast, norm_neg]
    norm_num
    ring
  rw [hn]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 4*(N : ℝ)^2*‖z‖)]
  · nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 4*(N : ℝ)^2*‖z‖)]

/-- An explicit entire inverse germ for the scaled local coordinate. -/
def jacobiLocalCoordinateInverse (N : ℕ) (ξ : ℂ) : ℂ :=
  jacobiPhaseInverse (ξ / (N : ℂ)^2)

theorem analyticAt_jacobiLocalCoordinateInverse (N : ℕ) (ξ : ℂ) :
    AnalyticAt ℂ (jacobiLocalCoordinateInverse N) ξ := by
  exact (analyticAt_jacobiPhaseInverse (ξ / (N : ℂ)^2)).comp_of_eq
    (by fun_prop : AnalyticAt ℂ (fun u : ℂ => u/(N : ℂ)^2) ξ) rfl

theorem hasDerivAt_jacobiLocalCoordinateInverse_zero (N : ℕ) :
    HasDerivAt (jacobiLocalCoordinateInverse N) (-1/(4*(N : ℂ)^2)) 0 := by
  have hlin : HasDerivAt (fun ξ : ℂ => ξ/(N : ℂ)^2) (1/(N : ℂ)^2) 0 :=
    (hasDerivAt_id (0 : ℂ)).div_const _
  have h := hasDerivAt_jacobiPhaseInverse_zero.comp_of_eq 0 hlin (by simp)
  convert! h using 1
  ring

theorem jacobiLocalCoordinateInverse_coordinate {N : ℕ} (hN : 0 < N) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      jacobiLocalCoordinateInverse N (jacobiLocalCoordinate N z) = z := by
  have hn : (N : ℂ)^2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
  filter_upwards [jacobiPhaseInverse_conformalPhase] with z hz
  simpa only [jacobiLocalCoordinateInverse, jacobiLocalCoordinate, mul_div_cancel_left₀ _ hn] using hz

theorem jacobiLocalCoordinate_coordinateInverse {N : ℕ} (hN : 0 < N) :
    ∀ᶠ ξ in 𝓝 (0 : ℂ),
      jacobiLocalCoordinate N (jacobiLocalCoordinateInverse N ξ) = ξ := by
  have hn : (N : ℂ)^2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
  have hi := (analyticAt_jacobiPhaseInverse 0).hasStrictDerivAt.eventually_left_inverse
    jacobiPhaseInverse_deriv_ne
  have ht : Tendsto (fun ξ : ℂ => ξ/(N : ℂ)^2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_div, id_eq] using
      (tendsto_id : Tendsto (fun ξ : ℂ => ξ) (𝓝 0) (𝓝 0)).div_const ((N : ℂ)^2)
  filter_upwards [ht.eventually hi] with ξ hξ
  change (N : ℂ)^2 * jacobiConformalPhase (jacobiPhaseInverse (ξ/(N : ℂ)^2)) = ξ
  change jacobiConformalPhase (jacobiPhaseInverse (ξ/(N : ℂ)^2)) = ξ/(N : ℂ)^2 at hξ
  rw [hξ, mul_div_cancel₀ _ hn]

/-- Uniform source and scaled target disks for the explicit inverse; neither constant depends on `N`. -/
theorem exists_uniform_jacobiLocalCoordinate_inverse :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      (∀ (N : ℕ), 0 < N → ∀ z : ℂ, ‖z‖ < δ →
        jacobiLocalCoordinateInverse N (jacobiLocalCoordinate N z) = z) ∧
      (∀ (N : ℕ), 0 < N → ∀ ξ : ℂ, ‖ξ‖ < ε*(N : ℝ)^2 →
        ‖jacobiLocalCoordinateInverse N ξ‖ < δ ∧
        jacobiLocalCoordinate N (jacobiLocalCoordinateInverse N ξ) = ξ) := by
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp jacobiPhaseInverse_conformalPhase
  have hi := (analyticAt_jacobiPhaseInverse 0).hasStrictDerivAt.eventually_left_inverse
    jacobiPhaseInverse_deriv_ne
  have hb : ∀ᶠ u in 𝓝 (0 : ℂ), jacobiPhaseInverse u ∈ Metric.ball 0 δ := by
    simpa only [jacobiPhaseInverse_zero, Metric.mem_ball] using
      (analyticAt_jacobiPhaseInverse 0).continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds _ hδ)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (hi.and hb)
  refine ⟨δ, ε, hδ, hε, ?_, ?_⟩
  · intro N hN z hz
    have hn : (N : ℂ)^2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
    have h := hd (by simpa only [dist_eq_norm, sub_zero] using hz)
    simpa only [jacobiLocalCoordinateInverse, jacobiLocalCoordinate,
      mul_div_cancel_left₀ _ hn] using h
  · intro N hN ξ hξ
    have hnR : 0 < (N : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hN) 2
    have hn : (N : ℂ)^2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
    have hq : ‖ξ/(N : ℂ)^2‖ < ε := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact (div_lt_iff₀ hnR).mpr hξ
    have hh := he (by simpa only [dist_eq_norm, sub_zero] using hq)
    refine ⟨?_, ?_⟩
    · simpa only [jacobiLocalCoordinateInverse, Metric.mem_ball, dist_eq_norm, sub_zero]
        using hh.2
    · change (N : ℂ)^2 * jacobiConformalPhase (jacobiPhaseInverse (ξ/(N : ℂ)^2)) = ξ
      have hhe := hh.1
      change jacobiConformalPhase (jacobiPhaseInverse (ξ/(N : ℂ)^2)) = ξ/(N : ℂ)^2 at hhe
      rw [hhe, mul_div_cancel₀ _ hn]

/-- The singular exponential discrepancy is an analytic scalar at the endpoint. -/
def jacobiLocalDeformationCorrection (z : ℂ) : ℂ :=
  dslope jacobiConformalFactor 0 z / (2*jacobiConformalFactor z)

theorem analyticAt_jacobiLocalDeformationCorrection :
    AnalyticAt ℂ jacobiLocalDeformationCorrection 0 := by
  obtain ⟨p, hp⟩ := analyticAt_jacobiConformalFactor
  exact hp.has_fpower_series_dslope_fslope.analyticAt.div
    (analyticAt_const.mul analyticAt_jacobiConformalFactor) (by simp)

@[simp] theorem jacobiLocalDeformationCorrection_zero :
    jacobiLocalDeformationCorrection 0 = 1/6 := by
  norm_num [jacobiLocalDeformationCorrection, deriv_jacobiConformalFactor_zero]

theorem jacobiLocalDeformationCorrection_identity {z : ℂ} (hz : z ≠ 0)
    (hf : jacobiConformalFactor z ≠ 0) (t : ℂ) :
    2*t/jacobiConformalPhase z + t/(2*z) = t*jacobiLocalDeformationCorrection z := by
  have h := sub_smul_dslope jacobiConformalFactor 0 z
  simp only [sub_zero, smul_eq_mul, jacobiConformalFactor_zero] at h
  rw [jacobiConformalPhase_eq_factor, jacobiLocalDeformationCorrection]
  field_simp [hz, hf]
  linear_combination -4 * t * h

/-- Exact conversion of model time `x=2N²t` and Jacobi time `t`. -/
theorem jacobiLocalDeformation_timeScaling {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz : z ≠ 0) (hf : jacobiConformalFactor z ≠ 0) (t : ℂ) :
    (2*(N : ℂ)^2*t)/jacobiLocalCoordinate N z + t/(2*z) =
      t*jacobiLocalDeformationCorrection z := by
  have hn : (N : ℂ)^2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
  have hscale : (2*(N : ℂ)^2*t)/jacobiLocalCoordinate N z =
      2*t/jacobiConformalPhase z := by
    unfold jacobiLocalCoordinate
    have hn₀ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hn₀]
  rw [hscale]
  exact jacobiLocalDeformationCorrection_identity hz hf t

theorem jacobiLocalDeformation_exp_cancel {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz : z ≠ 0) (hf : jacobiConformalFactor z ≠ 0) (t : ℂ) :
    Complex.exp ((2*(N : ℂ)^2*t)/jacobiLocalCoordinate N z) * Complex.exp (t/(2*z)) =
      Complex.exp (t*jacobiLocalDeformationCorrection z) := by
  rw [← Complex.exp_add, jacobiLocalDeformation_timeScaling hN hz hf]

theorem analyticAt_jacobiLocalDeformation_exp (t : ℂ) :
    AnalyticAt ℂ (fun z => Complex.exp (t*jacobiLocalDeformationCorrection z)) 0 :=
  (analyticAt_const.mul analyticAt_jacobiLocalDeformationCorrection).cexp

/-- The removable exponential has the exact endpoint normalization of (167). -/
theorem jacobiLocalDeformation_exp_zero (t : ℂ) :
    Complex.exp (t*jacobiLocalDeformationCorrection 0) = Complex.exp (t/6) := by
  rw [jacobiLocalDeformationCorrection_zero]
  congr 1
  ring

/-- A single source disk and a single bound work for every finite degree and every complex time. -/
theorem exists_ball_jacobiLocalDeformation_uniform :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      AnalyticOnNhd ℂ jacobiLocalDeformationCorrection (Metric.ball 0 δ) ∧
      ∀ (N : ℕ), 0 < N → ∀ (z t : ℂ), ‖z‖ < δ → z ≠ 0 →
        Complex.exp ((2*(N : ℂ)^2*t)/jacobiLocalCoordinate N z) * Complex.exp (t/(2*z)) =
          Complex.exp (t*jacobiLocalDeformationCorrection z) ∧
        ‖Complex.exp (t*jacobiLocalDeformationCorrection z)‖ ≤ Real.exp (K*‖t‖) := by
  have ha := analyticAt_jacobiLocalDeformationCorrection.eventually_analyticAt
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), jacobiConformalFactor z ≠ 0 :=
    analyticAt_jacobiConformalFactor.continuousAt.eventually_ne (by simp)
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), jacobiLocalDeformationCorrection z ∈ Metric.ball (1/6) 1 := by
    simpa only [jacobiLocalDeformationCorrection_zero, Metric.mem_ball] using
      analyticAt_jacobiLocalDeformationCorrection.continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (ha.and (hne.and hb))
  refine ⟨δ, 2, hδ, by norm_num, ?_, ?_⟩
  · intro z hz
    exact (hd (by simpa only [Metric.mem_ball] using hz)).1
  · intro N hN z t hz hz₀
    have hh := hd (by simpa only [dist_eq_norm, sub_zero] using hz)
    refine ⟨jacobiLocalDeformation_exp_cancel hN hz₀ hh.2.1 t, ?_⟩
    have hb' : ‖jacobiLocalDeformationCorrection z-(1/6 : ℂ)‖ < 1 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hh.2.2
    have hn : ‖jacobiLocalDeformationCorrection z‖ ≤ 2 := by
      have ht := norm_le_norm_add_norm_sub (1/6 : ℂ) (jacobiLocalDeformationCorrection z)
      rw [norm_sub_rev] at ht
      norm_num at ht
      linarith
    calc
      ‖Complex.exp (t*jacobiLocalDeformationCorrection z)‖ ≤
          Real.exp ‖t*jacobiLocalDeformationCorrection z‖ := Complex.norm_exp_le_exp_norm _
      _ ≤ Real.exp (2*‖t‖) := by
        apply Real.exp_le_exp.mpr
        rw [norm_mul]
        nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg t)]

/-- The matching-circle comparison (108), derived from the actual endpoint coordinate. -/
theorem exists_jacobiLocalCoordinate_matching_circle :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∀ (N : ℕ) (z : ℂ), z ∈ Metric.sphere 0 r →
        (2*r)*(N : ℝ)^2 ≤ ‖jacobiLocalCoordinate N z‖ ∧
        ‖jacobiLocalCoordinate N z‖ ≤ (6*r)*(N : ℝ)^2 := by
  obtain ⟨δ, hδ, hd⟩ := exists_ball_jacobiLocalCoordinate_norm_bounds
  refine ⟨δ, hδ, fun r hr hrδ N z hz => ?_⟩
  have hz' : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hz
  have hh := hd N z (hz' ▸ hrδ)
  simpa only [hz', mul_assoc, mul_comm, mul_left_comm] using hh

/-- The complex coordinate is the actual negative model-ray radius already used in the finite gauge. -/
theorem jacobiLocalCoordinate_upperCut :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ N : ℕ,
      jacobiLocalCoordinate N (w : ℂ) = -(jacobiHardEdgeRadius N w : ℂ) := by
  filter_upwards [jacobiConformalPhase_upperCut] with w hw N
  simp only [jacobiLocalCoordinate, hw, jacobiHardEdgeRadius]
  push_cast
  ring

/-- Under the actual hard-edge scaling, the positive model time is exactly `x`. -/
theorem jacobiLocalTime_rescaling {N : ℕ} (hN : 0 < N) (x : ℝ) :
    2*(N : ℝ)^2*(x/(2*(N : ℝ)^2)) = x := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

end PainleveOrthogonalSymplectic

end
