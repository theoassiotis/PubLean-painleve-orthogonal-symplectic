module

public import PainleveOrthogonalSymplectic.JacobiOuterParametrix
public import PainleveOrthogonalSymplectic.JacobiLocalScaling
public import PainleveOrthogonalSymplectic.JacobiLocalWeight
public import PainleveOrthogonalSymplectic.BesselKIntegerIntegral
import all PainleveOrthogonalSymplectic.JacobiOuterParametrix
import all PainleveOrthogonalSymplectic.JacobiConformalPhase
import all PainleveOrthogonalSymplectic.RHModelVanishing
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The right Bessel construction (61)–(67) of Chen–Chen–Fan. The common
zero model includes a constant lower shear; removing it gives the standard
Appendix-A normalization needed for the O(1/N) right-circle matching. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
open private rhSide_middle_nhds from PainleveOrthogonalSymplectic.RHModelVanishing
open private jacobi_sqrt_sq from PainleveOrthogonalSymplectic.JacobiConformalPhase
open private jacobiOuterM_inv jacobiOuterMInv jacobiOuterCore_one jacobiOuter_right_geometry exp_half_boundary continuous_jacobiOuterDiagonal from PainleveOrthogonalSymplectic.JacobiOuterParametrix

set_option maxHeartbeats 1200000

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

def jacobiRightBesselShear (b : ℝ) : ℂ := Complex.I / 8 * (4 * (b : ℂ)^2 + 3)

/-- The standard Bessel model of Appendix A, with the common zero model's
constant lower normalization shear removed. -/
def jacobiRightBesselModel (b : ℝ) (ξ : ℂ) : RHMatrix :=
  rhLower (-jacobiRightBesselShear b) * besselThetaModel b ξ

/-- The actual right conformal model coordinate. -/
def jacobiRightCoordinate (N : ℕ) (z : ℂ) : ℂ := (N : ℂ)^2 * jacobiConformalPhaseRight z

/-- The square root before crossing its cut, with exact exponential cancellation. -/
def jacobiRightLogRoot (N : ℕ) (z : ℂ) : ℂ := (N : ℂ) * Complex.log (jacobiPhi z)

theorem jacobiRightLogRoot_sq (N : ℕ) :
    ∀ᶠ z in 𝓝 (1 : ℂ), jacobiRightLogRoot N z ^ 2 = jacobiRightCoordinate N z := by
  filter_upwards [jacobiConformalPhaseRight_eq_logPhaseRight] with z hz
  simp only [jacobiRightLogRoot, jacobiRightCoordinate, hz, jacobiLogPhaseRight,
    jacobiPhi_one, div_one, mul_pow]

theorem jacobiRightLogRoot_exp_cancel (N : ℕ) (z : ℂ) :
    Complex.exp (jacobiRightLogRoot N z) * (jacobiPhi z ^ N)⁻¹ = 1 := by
  rw [jacobiRightLogRoot, Complex.exp_nat_mul, Complex.exp_log (jacobiPhi_ne_zero z),
    mul_inv_cancel₀ (pow_ne_zero N (jacobiPhi_ne_zero z))]

@[simp] theorem jacobiRightCoordinate_one (N : ℕ) : jacobiRightCoordinate N 1 = 0 := by
  simp [jacobiRightCoordinate]

theorem hasDerivAt_jacobiRightCoordinate_one (N : ℕ) :
    HasDerivAt (jacobiRightCoordinate N) (4 * (N : ℂ)^2) 1 := by
  change HasDerivAt (fun z => (N : ℂ)^2 * jacobiConformalPhaseRight z) _ 1
  apply (hasDerivAt_jacobiConformalPhaseRight_one.const_mul ((N : ℂ)^2)).congr_deriv
  ring

/-- W in (62), chosen as the principal right-endpoint weight root. -/
def jacobiRightSzegoRoot (a b : ℝ) (z : ℂ) : ℂ := z ^ ((a : ℂ)/2) * (z-1) ^ ((b : ℂ)/2)

theorem jacobiRightSzegoRoot_ne_zero (a b : ℝ) {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    jacobiRightSzegoRoot a b z ≠ 0 :=
  mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h₀))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (sub_ne_zero.mpr h₁)))

theorem analyticAt_jacobiRightSzegoRoot (a b : ℝ) {z : ℂ}
    (h₀ : z ∈ Complex.slitPlane) (h₁ : z-1 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (jacobiRightSzegoRoot a b) z := by
  exact (analyticAt_id.cpow analyticAt_const h₀).mul
    ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const h₁)

theorem jacobiRightSzegoRoot_sq (a b : ℝ) {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    jacobiRightSzegoRoot a b z ^ 2 = z ^ (a : ℂ) * (z-1) ^ (b : ℂ) := by
  unfold jacobiRightSzegoRoot
  rw [mul_pow, pow_two, pow_two, ← Complex.cpow_add _ _ h₀,
    ← Complex.cpow_add _ _ (sub_ne_zero.mpr h₁)]
  congr 1 <;> congr 1 <;> ring

theorem analyticOnNhd_jacobiRightBesselModel {b : ℝ} (hb : -1 < b) :
    AnalyticOnNhd ℂ (jacobiRightBesselModel b) rhDomain := by
  intro ξ hξ
  exact analyticAt_const.mul (analyticOnNhd_besselThetaModel hb ξ hξ)

theorem det_jacobiRightBesselModel {b : ℝ} (hb : -1 < b) {ξ : ℂ} (hξ : ξ ≠ 0) :
    (jacobiRightBesselModel b ξ).det = 1 := by
  rw [jacobiRightBesselModel, Matrix.det_mul, det_rhLower, det_besselThetaModel hb hξ, mul_one]

private theorem right_M_inv_mul : jacobiOuterM⁻¹ * jacobiOuterM = 1 := by
  have h := jacobiOuterCore_eq_M (1 : ℂ)
  simpa only [inv_one, show rhDiagonal (1 : ℂ) 1 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [rhDiagonal],
    mul_one, jacobiOuterCore_one] using h.symm

private theorem norm_diagonal_le {c d : ℂ} {r : ℝ} (hr : 0 ≤ r) (hc : ‖c‖ ≤ r) (hd : ‖d‖ ≤ r) :
    ‖rhDiagonal c d‖ ≤ r := by
  have hEq : rhDiagonal c d = Matrix.diagonal ![c,d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  rw [hEq, Matrix.linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  fin_cases i
  · exact hc
  · exact hd

/-- The Appendix-A normalized Bessel matrix. -/
def jacobiRightBesselNormalized (b : ℝ) (ξ : ℂ) : RHMatrix :=
  jacobiOuterM⁻¹ * rhDiagonal (ξ ^ (1/4 : ℂ)) (ξ ^ (1/4 : ℂ))⁻¹ *
    jacobiRightBesselModel b ξ *
      rhDiagonal (Complex.exp (-(ξ ^ (1/2 : ℂ)))) (Complex.exp (ξ ^ (1/2 : ℂ)))

private theorem right_normalized_factorization (b : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    jacobiRightBesselNormalized b ξ =
      jacobiOuterM⁻¹ * rhDiagonal (ξ ^ (1/4 : ℂ)) (ξ ^ (1/4 : ℂ))⁻¹ *
        rhLower (-jacobiRightBesselShear b) *
        (besselThetaModel b ξ * rhInfinityNormalizer ξ) *
        rhDiagonal (ξ ^ (1/4 : ℂ))⁻¹ (ξ ^ (1/4 : ℂ)) * jacobiOuterM := by
  let u := ξ ^ (1/4 : ℂ)
  have hu : u ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  have hN : rhInfinityNormalizer ξ =
      rhDiagonal (Complex.exp (-(ξ ^ (1/2 : ℂ)))) (Complex.exp (ξ ^ (1/2 : ℂ))) *
        jacobiOuterM⁻¹ * rhDiagonal u u⁻¹ := by
    rw [rhInfinityNormalizer, jacobiOuterM_inv]
    rw [show (-1 / 4 : ℂ) = -(1/4) by ring, Complex.cpow_neg]
    rfl
  rw [hN]
  change _ = jacobiOuterM⁻¹ * rhDiagonal u u⁻¹ * rhLower (-jacobiRightBesselShear b) *
    (besselThetaModel b ξ * (_ * jacobiOuterM⁻¹ * rhDiagonal u u⁻¹)) *
      rhDiagonal u⁻¹ u * jacobiOuterM
  have hd : rhDiagonal u u⁻¹ * rhDiagonal u⁻¹ u = 1 := by
    rw [rhDiagonal_mul_diagonal, mul_inv_cancel₀ hu, inv_mul_cancel₀ hu]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  calc
    _ = jacobiOuterM⁻¹ * rhDiagonal u u⁻¹ * rhLower (-jacobiRightBesselShear b) *
        besselThetaModel b ξ *
        rhDiagonal (Complex.exp (-(ξ ^ (1/2 : ℂ)))) (Complex.exp (ξ ^ (1/2 : ℂ))) *
          (jacobiOuterM⁻¹ * (rhDiagonal u u⁻¹ * rhDiagonal u⁻¹ u) * jacobiOuterM) := by
      rw [hd, mul_one, right_M_inv_mul, mul_one]
      simp only [jacobiRightBesselNormalized, jacobiRightBesselModel, u, mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- The checked all-order Bessel expansion implies an actual O(1/ξ)
error for the common model, uniformly off all its rays. -/
theorem exists_besselTheta_normalized_bound {b : ℝ} (hb : -1 < b) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ ∀ ξ ∈ rhDomain, R ≤ ‖ξ‖ →
      ‖besselThetaModel b ξ * rhInfinityNormalizer ξ - 1‖ ≤ C / ‖ξ‖ := by
  obtain ⟨R, C, hR, hC, hBound⟩ := besselZeroUniformExpansion_all hb
  refine ⟨max 1 R, ‖besselZeroFirstCoefficient b‖ + C, le_max_left _ _, by positivity, ?_⟩
  intro ξ hξ hN
  have hN₁ : 1 ≤ ‖ξ‖ := (le_max_left _ _).trans hN
  have hN₀ : 0 < ‖ξ‖ := zero_lt_one.trans_le hN₁
  have hRem := hBound ξ hξ ((le_max_right _ _).trans hN)
  have hCdiv : C / ‖ξ‖ ^ 2 ≤ C / ‖ξ‖ :=
    div_le_div_of_nonneg_left hC.le hN₀ (by nlinarith)
  calc
    _ = ‖(besselThetaModel b ξ * rhInfinityNormalizer ξ - 1 - ξ⁻¹ • besselZeroFirstCoefficient b) +
        ξ⁻¹ • besselZeroFirstCoefficient b‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ C / ‖ξ‖ + ‖ξ⁻¹ • besselZeroFirstCoefficient b‖ := add_le_add_left (hRem.trans hCdiv) _
    _ = _ := by rw [norm_smul, norm_inv]; ring

private theorem right_quarter_fourth {ξ : ℂ} : (ξ ^ (1/4 : ℂ)) ^ 4 = ξ := by
  rw [← Complex.cpow_nat_mul]
  norm_num

private theorem right_quarter_square {ξ : ℂ} : (ξ ^ (1/4 : ℂ)) ^ 2 = ξ ^ (1/2 : ℂ) := by
  rw [← Complex.cpow_nat_mul]
  norm_num

/-- Actual Appendix-A error estimate for every admissible Bessel order.
The O(1/sqrt ξ) loss is the correct effect of removing the lower shear. -/
theorem exists_jacobiRightBesselNormalized_bound {b : ℝ} (hb : -1 < b) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ ∀ ξ ∈ rhDomain, R ≤ ‖ξ‖ →
      ‖jacobiRightBesselNormalized b ξ - 1‖ ≤ C / ‖ξ ^ (1/2 : ℂ)‖ := by
  obtain ⟨R, K, hR, hK, hTBound⟩ := exists_besselTheta_normalized_bound hb
  let L := rhLower (-jacobiRightBesselShear b)
  let E : RHMatrix := Matrix.single 1 0 (1 : ℂ)
  let B := ‖jacobiRightBesselShear b‖ * ‖E‖
  let A := ‖jacobiOuterM⁻¹‖ * ‖jacobiOuterM‖
  let C := 1 + A * (‖L‖ * K + B)
  refine ⟨R, C, hR, by dsimp [C, A, B]; positivity, fun ξ hξ hN => ?_⟩
  let u := ξ ^ (1/4 : ℂ)
  let D := rhDiagonal u u⁻¹
  let Di := rhDiagonal u⁻¹ u
  let T := besselThetaModel b ξ * rhInfinityNormalizer ξ
  have hξ₀ := hξ.1
  have hu : u ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ₀)
  have huP : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hU₁ : 1 ≤ ‖u‖ := by
    change 1 ≤ ‖ξ ^ (1/4 : ℂ)‖
    rw [show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
    exact Real.one_le_rpow (hR.trans hN) (by norm_num)
  have hUi : ‖u⁻¹‖ ≤ ‖u‖ := by
    rw [norm_inv]
    exact (inv_le_one_of_one_le₀ hU₁).trans hU₁
  have hD : ‖D‖ ≤ ‖u‖ := norm_diagonal_le huP.le le_rfl hUi
  have hDi : ‖Di‖ ≤ ‖u‖ := norm_diagonal_le huP.le hUi le_rfl
  have hU4 : ‖u‖ ^ 4 = ‖ξ‖ := by rw [← norm_pow]; exact congrArg norm right_quarter_fourth
  have hU2 : ‖u‖ ^ 2 = ‖ξ ^ (1/2 : ℂ)‖ := by rw [← norm_pow]; exact congrArg norm right_quarter_square
  have hTB : ‖T - 1‖ ≤ K / ‖u‖ ^ 4 := by
    rw [hU4]
    exact hTBound ξ hξ hN
  have hLow : D * L * Di - 1 = (-jacobiRightBesselShear b * (u⁻¹)^2) • E := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Di, L, E, rhLower, rhDiagonal]
    all_goals field_simp [hu]
    all_goals ring
  have hLowNorm : ‖D * L * Di - 1‖ ≤ B / ‖u‖ ^ 2 := by
    rw [hLow, norm_smul, norm_mul, norm_neg, norm_pow, norm_inv]
    dsimp [B]
    field_simp
    exact le_rfl
  have hTerm : ‖D * L * (T - 1) * Di‖ ≤ ‖L‖ * K / ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖D‖ * ‖L‖ * ‖T - 1‖ * ‖Di‖ := by
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ ‖u‖ * ‖L‖ * (K / ‖u‖ ^ 4) * ‖u‖ := by gcongr
      _ = _ := by field_simp [huP.ne']
  have hError : jacobiRightBesselNormalized b ξ - 1 =
      jacobiOuterM⁻¹ * (D * L * (T - 1) * Di + (D * L * Di - 1)) * jacobiOuterM := by
    rw [right_normalized_factorization b hξ₀]
    change jacobiOuterM⁻¹ * D * L * T * Di * jacobiOuterM - 1 = _
    symm
    calc
      _ = jacobiOuterM⁻¹ * D * L * T * Di * jacobiOuterM - jacobiOuterM⁻¹ * jacobiOuterM := by noncomm_ring
      _ = _ := by rw [right_M_inv_mul]
  rw [hError, ← hU2]
  calc
    _ ≤ ‖jacobiOuterM⁻¹‖ * ‖D * L * (T - 1) * Di + (D * L * Di - 1)‖ * ‖jacobiOuterM‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖jacobiOuterM⁻¹‖ * (‖D * L * (T - 1) * Di‖ + ‖D * L * Di - 1‖) * ‖jacobiOuterM‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ ‖jacobiOuterM⁻¹‖ * (‖L‖ * K / ‖u‖ ^ 2 + B / ‖u‖ ^ 2) * ‖jacobiOuterM‖ := by gcongr
    _ ≤ C / ‖u‖ ^ 2 := by
      dsimp [C, A]
      field_simp [huP.ne']
      nlinarith

/-- All three actual full jumps of the standard right Bessel model,
for every b>-1 including integer and integrable negative orders. -/
theorem jacobiRightBesselModel_jumps {b : ℝ} (hb : -1 < b) (j : Fin 3) {ξ : ℂ}
    (hξ : ξ ∈ rhRay j) :
    ∃ m p : RHMatrix, rhTrace (jacobiRightBesselModel b) j ξ false m ∧
      rhTrace (jacobiRightBesselModel b) j ξ true p ∧ p = m * rhJump b j := by
  obtain ⟨m, p, hm, hp, hJump⟩ := besselZeroModel_jumps hb j hξ
  let L := rhLower (-jacobiRightBesselShear b)
  refine ⟨L * m, L * p, ?_, ?_, ?_⟩
  · have h := (tendsto_const_nhds (x := L)).mul hm
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [jacobiRightBesselModel, besselZeroModel, ite_eq_left hz.1, L]
  · have h := (tendsto_const_nhds (x := L)).mul hp
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [jacobiRightBesselModel, besselZeroModel, ite_eq_left hz.1, L]
  · rw [hJump, mul_assoc]

/-- Reflected analytic factor f₁(z)=4(z−1)F(1−z). -/
def jacobiRightConformalFactor (z : ℂ) : ℂ := jacobiConformalFactor (1-z)

theorem jacobiRightCoordinate_factor (N : ℕ) (z : ℂ) :
    jacobiRightCoordinate N z = 4 * (N : ℂ)^2 * (z-1) * jacobiRightConformalFactor z := by
  unfold jacobiRightCoordinate jacobiConformalPhaseRight jacobiRightConformalFactor
  rw [jacobiConformalPhase_eq_factor]
  ring

theorem analyticAt_jacobiRightConformalFactor : AnalyticAt ℂ jacobiRightConformalFactor 1 := by
  have h : AnalyticAt ℂ (fun z : ℂ => 1-z) 1 := by fun_prop
  simpa only [jacobiRightConformalFactor, Function.comp_def, sub_self] using!
    analyticAt_jacobiConformalFactor.comp_of_eq h (by ring)

@[simp] theorem jacobiRightConformalFactor_one : jacobiRightConformalFactor 1 = 1 := by
  simp [jacobiRightConformalFactor]

/-- A genuine fixed-radius lower bound for the actual right coordinate. -/
theorem exists_jacobiRight_phase_radius : ∃ δ > (0 : ℝ), δ ≤ 1/2 ∧
    ∀ z : ℂ, ‖z-1‖ ≤ δ → 2 * ‖z-1‖ ≤ ‖jacobiConformalPhaseRight z‖ := by
  have hCont := analyticAt_jacobiRightConformalFactor.continuousAt
  have hNear : ∀ᶠ z in 𝓝 (1 : ℂ), (1/2 : ℝ) < ‖jacobiRightConformalFactor z‖ := by
    have h := hCont.norm.tendsto.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < ‖jacobiRightConformalFactor 1‖))
    exact h
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨min (1/2) (r/2), by positivity, min_le_left _ _, fun z hz => ?_⟩
  have hdist : dist z 1 < r := by
    rw [dist_eq_norm]
    have hδ : min (1/2 : ℝ) (r/2) ≤ r/2 := min_le_right _ _
    linarith
  have hF := hBall hdist
  change (1/2 : ℝ) < ‖jacobiRightConformalFactor z‖ at hF
  have hFactor : jacobiConformalPhaseRight z = 4 * (z-1) * jacobiRightConformalFactor z := by
    have h := jacobiRightCoordinate_factor 1 z
    simpa only [Nat.cast_one, one_pow, mul_one, jacobiRightCoordinate, one_mul] using h
  rw [hFactor, norm_mul, norm_mul, Complex.norm_ofNat]
  nlinarith [norm_nonneg (z-1)]

/-- Uniform O(1/N) matching input on every sufficiently small fixed right
circle, for the actual all-order Bessel model and actual conformal coordinate. -/
theorem exists_jacobiRightBessel_circle_bound {b : ℝ} (hb : -1 < b) :
    ∃ δ > (0 : ℝ), δ ≤ 1/2 ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ N₀ : ℕ, ∃ C > (0 : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ z : ℂ,
        ‖z-1‖ = r → jacobiRightCoordinate N z ∈ rhDomain →
          ‖jacobiRightBesselNormalized b (jacobiRightCoordinate N z) - 1‖ ≤ C / (N : ℝ) := by
  obtain ⟨δ, hδ, hδ₂, hPhase⟩ := exists_jacobiRight_phase_radius
  obtain ⟨R, C, hR, hC, hB⟩ := exists_jacobiRightBesselNormalized_bound hb
  refine ⟨δ, hδ, hδ₂, fun r hr hrδ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (R / (2*r)))
  refine ⟨N₀, C / Real.sqrt (2*r), by positivity, fun N hN z hz hξ => ?_⟩
  have hNreal : max 1 (R / (2*r)) < (N : ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hN₁ : (1 : ℝ) < N := (le_max_left _ _).trans_lt hNreal
  have hNP : (0 : ℝ) < N := zero_lt_one.trans hN₁
  have hScale : ‖jacobiRightCoordinate N z‖ = (N : ℝ)^2 * ‖jacobiConformalPhaseRight z‖ := by
    simp only [jacobiRightCoordinate, norm_mul, norm_pow, Complex.norm_natCast]
  have hF : 2*r ≤ ‖jacobiConformalPhaseRight z‖ := by
    simpa only [hz] using hPhase z (by rw [hz]; exact hrδ)
  have hLower : (N : ℝ)^2 * (2*r) ≤ ‖jacobiRightCoordinate N z‖ := by
    rw [hScale]
    exact mul_le_mul_of_nonneg_left hF (sq_nonneg _)
  have hRξ : R ≤ ‖jacobiRightCoordinate N z‖ := by
    have hNR : R < (N : ℝ) * (2*r) := (div_lt_iff₀ (by positivity : 0 < 2*r)).mp
      ((le_max_right _ _).trans_lt hNreal)
    have hNSq : (N : ℝ) ≤ (N : ℝ)^2 := by nlinarith
    exact (hNR.le.trans (mul_le_mul_of_nonneg_right hNSq (by positivity))).trans hLower
  have hSq : ‖(jacobiRightCoordinate N z) ^ (1/2 : ℂ)‖ ^ 2 = ‖jacobiRightCoordinate N z‖ := by
    rw [← norm_pow, ← Complex.cpow_nat_mul]
    norm_num
  have hDen : (N : ℝ) * Real.sqrt (2*r) ≤ ‖(jacobiRightCoordinate N z) ^ (1/2 : ℂ)‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*r)]
    rw [hSq]
    exact hLower
  calc
    _ ≤ C / ‖(jacobiRightCoordinate N z) ^ (1/2 : ℂ)‖ := hB _ hξ hRξ
    _ ≤ C / ((N : ℝ) * Real.sqrt (2*r)) :=
      div_le_div_of_nonneg_left hC.le (by positivity) hDen
    _ = _ := by ring

private theorem right_matrix_norm_le_two_entry {A : RHMatrix} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, ‖A i j‖ ≤ B) : ‖A‖ ≤ 2*B := by
  rw [Matrix.linfty_opNorm_def]
  let b : NNReal := ⟨B,hB⟩
  change ((↑(Finset.univ.sup (fun i => ∑ j, ‖A i j‖₊)) : ℝ)) ≤ ((↑(2*b) : ℝ))
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  calc
    (∑ j : Fin 2, ‖A i j‖₊) ≤ ∑ _j : Fin 2, b :=
      Finset.sum_le_sum fun j _ => NNReal.coe_le_coe.mp (h i j)
    _ = _ := by simp [two_mul]

/-- Uniform outer and inverse-outer bounds on a fixed right circle,
including the two limiting sides of its interval intersection. -/
theorem exists_jacobiOuter_right_circle_bounds (a b : ℝ) {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 1/2) :
    ∃ K > (0 : ℝ), ∀ z ∈ jacobiOuterDomain, ‖z-1‖ = r →
      ‖jacobiOuterParametrix a b z‖ ≤ K ∧ ‖(jacobiOuterParametrix a b z)⁻¹‖ ≤ K := by
  obtain ⟨C, hC, hGrowth⟩ := jacobiOuterParametrix_right_growth a b
  let B := C * (r ^ (-(b/2)-1/4) + r ^ (b/2-1/4))
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨2*B, by positivity, fun z hz hzr => ?_⟩
  have hCols (i : Fin 2) := hGrowth z hz (by rw [hzr]; exact hr₂) i
  have hEntry : ∀ i j, ‖jacobiOuterParametrix a b z i j‖ ≤ B := by
    intro i j
    obtain ⟨h₀,h₁⟩ := hCols i
    rw [hzr] at h₀ h₁
    fin_cases j <;> dsimp [B]
    · nlinarith [Real.rpow_pos_of_pos hr (b/2-1/4)]
    · nlinarith [Real.rpow_pos_of_pos hr (-(b/2)-1/4)]
  have hInv : (jacobiOuterParametrix a b z)⁻¹ = (jacobiOuterParametrix a b z).adjugate := by
    rw [Matrix.inv_def, det_jacobiOuterParametrix a b hz]
    simp
  refine ⟨right_matrix_norm_le_two_entry hB.le hEntry, ?_⟩
  rw [hInv]
  apply right_matrix_norm_le_two_entry hB.le
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.adjugate_fin_two] using hEntry 1 1
  · simpa [Matrix.adjugate_fin_two] using hEntry 0 1
  · simpa [Matrix.adjugate_fin_two] using hEntry 1 0
  · simpa [Matrix.adjugate_fin_two] using hEntry 0 0

theorem norm_jacobiRightSzegoRoot (a b : ℝ) (z : ℂ) :
    ‖jacobiRightSzegoRoot a b z‖ = ‖z‖ ^ (a/2) * ‖z-1‖ ^ (b/2) := by
  rw [jacobiRightSzegoRoot, norm_mul,
    show (a : ℂ)/2 = ((a/2 : ℝ) : ℂ) by push_cast; rfl,
    show (b : ℂ)/2 = ((b/2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, Complex.norm_cpow_real]

private theorem jacobiRightSzegoRoot_neg (a b : ℝ) (z : ℂ) :
    jacobiRightSzegoRoot (-a) (-b) z = (jacobiRightSzegoRoot a b z)⁻¹ := by
  unfold jacobiRightSzegoRoot
  push_cast
  rw [neg_div, neg_div, Complex.cpow_neg, Complex.cpow_neg, mul_inv]

/-- Weight gauges and their inverses are uniformly bounded on a fixed
right circle, with no restriction excluding negative endpoint exponents. -/
theorem exists_jacobiRightSzego_circle_bounds (a b : ℝ) {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 1/2) :
    ∃ K > (0 : ℝ), ∀ z : ℂ, ‖z-1‖ = r →
      ‖jacobiRightSzegoRoot a b z‖ ≤ K ∧ ‖(jacobiRightSzegoRoot a b z)⁻¹‖ ≤ K := by
  let B := (2 : ℝ) ^ |a/2| * r ^ (b/2)
  let Bi := (2 : ℝ) ^ |a/2| * r ^ (-(b/2))
  refine ⟨1+B+Bi, by dsimp [B,Bi]; positivity, fun z hz => ?_⟩
  obtain ⟨h₀,h₁⟩ := jacobiOuter_right_geometry (by rw [hz]; exact hr₂)
  have hB : ‖jacobiRightSzegoRoot a b z‖ ≤ B := by
    rw [norm_jacobiRightSzegoRoot, hz]
    exact mul_le_mul_of_nonneg_right (jacobiOuter_rpow_bound (a/2) h₀ h₁) (by positivity)
  have hBi : ‖(jacobiRightSzegoRoot a b z)⁻¹‖ ≤ Bi := by
    rw [← jacobiRightSzegoRoot_neg, norm_jacobiRightSzegoRoot, hz]
    simpa only [neg_div, abs_neg] using
      mul_le_mul_of_nonneg_right (jacobiOuter_rpow_bound (-(a/2)) h₀ h₁)
        (by positivity : 0 ≤ r ^ (-(b/2)))
  have hBp : 0 ≤ B := by dsimp [B]; positivity
  have hBip : 0 ≤ Bi := by dsimp [Bi]; positivity
  constructor <;> linarith

/-- The concrete finite-degree right Bessel candidate in principal-root
normalization. Its agreement with (66) uses the consistent square-root branch. -/
def jacobiRightParametrixCandidate (a b : ℝ) (N : ℕ) (z : ℂ) : RHMatrix :=
  jacobiOuterParametrix a b z *
    rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
      jacobiRightBesselNormalized b (jacobiRightCoordinate N z) *
        rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z)

private theorem right_candidate_error (a b : ℝ) (N : ℕ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    jacobiRightParametrixCandidate a b N z * (jacobiOuterParametrix a b z)⁻¹ - 1 =
      (jacobiOuterParametrix a b z * rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹) *
        (jacobiRightBesselNormalized b (jacobiRightCoordinate N z) - 1) *
        (rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) * (jacobiOuterParametrix a b z)⁻¹) := by
  have hW := jacobiRightSzegoRoot_ne_zero a b (jacobiOuterDomain_ne_zero hz) (jacobiOuterDomain_ne_one hz)
  have hD : rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
      rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) = 1 := by
    rw [rhDiagonal_mul_diagonal, mul_inv_cancel₀ hW, inv_mul_cancel₀ hW]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  have hP : jacobiOuterParametrix a b z * (jacobiOuterParametrix a b z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [det_jacobiOuterParametrix a b hz]; exact isUnit_one)
  unfold jacobiRightParametrixCandidate
  simp only [mul_sub, sub_mul, mul_one]
  rw [show (jacobiOuterParametrix a b z * rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹) *
      (rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) * (jacobiOuterParametrix a b z)⁻¹) = 1 by
    rw [mul_assoc, ← mul_assoc (rhDiagonal _ _), hD, one_mul, hP]]
  simp only [mul_assoc]

/-- Actual uniform matching of the concrete right candidate to the outer
matrix on every sufficiently small fixed right circle. -/
theorem exists_jacobiRightParametrix_circle_matching (a : ℝ) {b : ℝ} (hb : -1 < b) :
    ∃ δ > (0 : ℝ), δ ≤ 1/2 ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ N₀ : ℕ, ∃ C > (0 : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ z ∈ jacobiOuterDomain,
        ‖z-1‖ = r → jacobiRightCoordinate N z ∈ rhDomain →
          ‖jacobiRightParametrixCandidate a b N z * (jacobiOuterParametrix a b z)⁻¹ - 1‖ ≤ C / (N : ℝ) := by
  obtain ⟨δ,hδ,hδ₂,hB⟩ := exists_jacobiRightBessel_circle_bound hb
  refine ⟨δ,hδ,hδ₂,fun r hr hrδ => ?_⟩
  obtain ⟨N₀,C,hC,hB⟩ := hB r hr hrδ
  obtain ⟨K,hK,hP⟩ := exists_jacobiOuter_right_circle_bounds a b hr (hrδ.trans hδ₂)
  obtain ⟨W,hW,hWb⟩ := exists_jacobiRightSzego_circle_bounds a b hr (hrδ.trans hδ₂)
  refine ⟨N₀, (K*W)^2*C, by positivity, fun N hN z hz hzr hξ => ?_⟩
  obtain ⟨hP,hPi⟩ := hP z hz hzr
  obtain ⟨hW₀,hWi⟩ := hWb z hzr
  have hD := norm_diagonal_le hW.le hW₀ hWi
  have hDi := norm_diagonal_le hW.le hWi hW₀
  have hNormL : ‖jacobiOuterParametrix a b z * rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹‖ ≤ K*W :=
    (norm_mul_le _ _).trans (mul_le_mul hP hD (norm_nonneg _) hK.le)
  have hNormR : ‖rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) * (jacobiOuterParametrix a b z)⁻¹‖ ≤ K*W := by
    calc
      _ ≤ ‖rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z)‖ * ‖(jacobiOuterParametrix a b z)⁻¹‖ := norm_mul_le _ _
      _ ≤ W*K := mul_le_mul hDi hPi (norm_nonneg _) hW.le
      _ = _ := by ring
  rw [right_candidate_error a b N hz]
  calc
    _ ≤ (K*W) * ‖jacobiRightBesselNormalized b (jacobiRightCoordinate N z) - 1‖ * (K*W) := by
      exact (norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hNormL (norm_nonneg _))) hNormR (norm_nonneg _) (by positivity))
    _ ≤ (K*W) * (C / (N : ℝ)) * (K*W) := by gcongr; exact hB N hN z hzr hξ
    _ = _ := by ring

private theorem right_sqrt_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (Complex.sqrt z).re := by
  have hp : 0 < ‖z‖ + z.re := by
    rcases hz with hr | hi
    · linarith [norm_nonneg z]
    · have h := Complex.abs_re_lt_norm.mpr hi
      linarith [le_abs_self z.re, neg_abs_le z.re]
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  exact Real.sqrt_pos.mpr (by linarith)

/-- The selected Jacobi conformal map has modulus >1 on the actual
right slit domain. This fixes the principal root in the Bessel exponential. -/
theorem jacobiPhi_norm_gt_one_right {z : ℂ} (hz : 0 < z.re) (hz₁ : z-1 ∈ Complex.slitPlane) :
    1 < ‖jacobiPhi z‖ := by
  let A := Complex.sqrt z
  let B := Complex.sqrt (z-1)
  have hA : 0 < A.re := right_sqrt_re_pos (Or.inl hz)
  have hB : 0 < B.re := right_sqrt_re_pos hz₁
  have hIm : 0 ≤ A.im * B.im := by
    by_cases hi : 0 ≤ z.im
    · have hAi : 0 ≤ A.im := by
        dsimp [A]
        rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt hi]
        positivity
      have hBi : 0 ≤ B.im := by
        dsimp [B]
        rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt (by simpa using hi)]
        positivity
      exact mul_nonneg hAi hBi
    · have hi' : z.im < 0 := lt_of_not_ge hi
      have hAi : A.im ≤ 0 := by
        dsimp [A]
        rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_neg_sqrt hi']
        exact neg_nonpos.mpr (Real.sqrt_nonneg _)
      have hBi : B.im ≤ 0 := by
        dsimp [B]
        rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_neg_sqrt (by simpa using hi')]
        exact neg_nonpos.mpr (Real.sqrt_nonneg _)
      exact mul_nonneg_of_nonpos_of_nonpos hAi hBi
  have hProd : 0 < A.re * B.re + A.im * B.im := by nlinarith [mul_pos hA hB]
  have hAB : (A+B) * (A-B) = 1 := by
    have hA₂ := jacobi_sqrt_sq z
    have hB₂ := jacobi_sqrt_sq (z-1)
    dsimp [A,B]
    linear_combination hA₂ - hB₂
  have hNormProd : ‖A+B‖ * ‖A-B‖ = 1 := by
    rw [← norm_mul, hAB, norm_one]
  have hA₀ : A+B ≠ 0 := by intro h; rw [h,zero_mul] at hAB; exact zero_ne_one hAB
  have hPos : 0 < ‖A+B‖ := norm_pos_iff.mpr hA₀
  have hDiff : ‖A+B‖ ^ 2 - ‖A-B‖ ^ 2 = 4*(A.re*B.re+A.im*B.im) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hLt : ‖A-B‖ < ‖A+B‖ := by nlinarith [norm_nonneg (A+B), norm_nonneg (A-B)]
  have hSquare : 1 < ‖A+B‖ ^ 2 := by
    have h := mul_lt_mul_of_pos_left hLt hPos
    rw [hNormProd] at h
    nlinarith
  have hPhi : jacobiPhi z = (A+B)^2 := by
    unfold jacobiPhi
    dsimp [A,B]
    linear_combination -(jacobi_sqrt_sq z) - (jacobi_sqrt_sq (z-1))
  rw [hPhi, norm_pow]
  exact hSquare

/-- Actual principal-root/logarithm coherence near the right endpoint. -/
theorem jacobiRightPrincipalRoot_eq_logRoot (N : ℕ) (hN : 0 < N) :
    ∀ᶠ z in 𝓝 (1 : ℂ), 0 < z.re → z-1 ∈ Complex.slitPlane →
      (jacobiRightCoordinate N z) ^ (1/2 : ℂ) = jacobiRightLogRoot N z := by
  filter_upwards [jacobiConformalPhaseRight_eq_logPhaseRight] with z hz hRe hSlit
  have hLog : 0 < (Complex.log (jacobiPhi z)).re := by
    rw [Complex.log_re]
    exact Real.log_pos (jacobiPhi_norm_gt_one_right hRe hSlit)
  have hRootRe : 0 < (jacobiRightLogRoot N z).re := by
    simp only [jacobiRightLogRoot, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    exact mul_pos (Nat.cast_pos.mpr hN) hLog
  rw [jacobiRightCoordinate, hz, jacobiLogPhaseRight, jacobiPhi_one, div_one,
    ← mul_pow, show (1/2 : ℂ) = 2⁻¹ by norm_num]
  exact Complex.sq_cpow_two_inv hRootRe

/-- The literal analytic-prefactor expression (67), on its initial slit domain. -/
def jacobiRightPrefactor (a b : ℝ) (N : ℕ) (z : ℂ) : RHMatrix :=
  jacobiOuterParametrix a b z * rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
    jacobiOuterM⁻¹ * rhDiagonal ((jacobiRightCoordinate N z) ^ (1/4 : ℂ))
      ((jacobiRightCoordinate N z) ^ (1/4 : ℂ))⁻¹

/-- The actual displayed construction (66), before its analytic extension
across the interval and the center of the right disk. -/
def jacobiRightPaperParametrix (a b : ℝ) (N : ℕ) (z : ℂ) : RHMatrix :=
  jacobiRightPrefactor a b N z * jacobiRightBesselModel b (jacobiRightCoordinate N z) *
    rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
      rhDiagonal (jacobiPhi z ^ N)⁻¹ (jacobiPhi z ^ N)

/-- Exact agreement of the candidate and the paper expression under the
actual square-root/log branch identity. -/
theorem jacobiRightCandidate_eq_paper_of_root (a b : ℝ) (N : ℕ) (z : ℂ)
    (hRoot : (jacobiRightCoordinate N z) ^ (1/2 : ℂ) = jacobiRightLogRoot N z) :
    jacobiRightParametrixCandidate a b N z = jacobiRightPaperParametrix a b N z := by
  have hExp : Complex.exp ((jacobiRightCoordinate N z) ^ (1/2 : ℂ)) = jacobiPhi z ^ N := by
    rw [hRoot, jacobiRightLogRoot, Complex.exp_nat_mul, Complex.exp_log (jacobiPhi_ne_zero z)]
  have hExpNeg : Complex.exp (-((jacobiRightCoordinate N z) ^ (1/2 : ℂ))) = (jacobiPhi z ^ N)⁻¹ := by
    rw [Complex.exp_neg, hExp]
  have hComm : rhDiagonal (Complex.exp (-((jacobiRightCoordinate N z) ^ (1/2 : ℂ))))
      (Complex.exp ((jacobiRightCoordinate N z) ^ (1/2 : ℂ))) *
        rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) =
      rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
        rhDiagonal (jacobiPhi z ^ N)⁻¹ (jacobiPhi z ^ N) := by
    rw [hExp,hExpNeg,rhDiagonal_mul_diagonal,rhDiagonal_mul_diagonal]
    congr 1 <;> ring
  unfold jacobiRightParametrixCandidate jacobiRightBesselNormalized jacobiRightPaperParametrix jacobiRightPrefactor
  simp only [mul_assoc]
  rw [← hComm]

/-- One fixed neighborhood works for every positive degree in the branch
identity; the neighborhood is independent of N. -/
theorem eventually_jacobiRightCandidate_eq_paper (a b : ℝ) :
    ∀ᶠ z in 𝓝 (1 : ℂ), ∀ N : ℕ, 0 < N → 0 < z.re → z-1 ∈ Complex.slitPlane →
      jacobiRightParametrixCandidate a b N z = jacobiRightPaperParametrix a b N z := by
  filter_upwards [jacobiConformalPhaseRight_eq_logPhaseRight] with z hz N hN hRe hSlit
  apply jacobiRightCandidate_eq_paper_of_root
  have hLog : 0 < (Complex.log (jacobiPhi z)).re := by
    rw [Complex.log_re]
    exact Real.log_pos (jacobiPhi_norm_gt_one_right hRe hSlit)
  have hRootRe : 0 < (jacobiRightLogRoot N z).re := by
    simp only [jacobiRightLogRoot, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    exact mul_pos (Nat.cast_pos.mpr hN) hLog
  rw [jacobiRightCoordinate, hz, jacobiLogPhaseRight, jacobiPhi_one, div_one,
    ← mul_pow, show (1/2 : ℂ) = 2⁻¹ by norm_num]
  exact Complex.sq_cpow_two_inv hRootRe

/-- Uniform matching for the literal paper construction (66), with all
branch obligations discharged for every sufficiently small fixed right circle. -/
theorem exists_jacobiRightPaper_circle_matching (a : ℝ) {b : ℝ} (hb : -1 < b) :
    ∃ δ > (0 : ℝ), δ ≤ 1/2 ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ N₀ : ℕ, ∃ C > (0 : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ z ∈ jacobiOuterDomain,
        ‖z-1‖ = r → jacobiRightCoordinate N z ∈ rhDomain →
          ‖jacobiRightPaperParametrix a b N z * (jacobiOuterParametrix a b z)⁻¹ - 1‖ ≤ C / (N : ℝ) := by
  obtain ⟨δ,hδ,hδ₂,hMatch⟩ := exists_jacobiRightParametrix_circle_matching a hb
  obtain ⟨r₁,hr₁,hEq⟩ := Metric.mem_nhds_iff.mp (eventually_jacobiRightCandidate_eq_paper a b)
  refine ⟨min δ (r₁/2), by positivity, (min_le_left _ _).trans hδ₂, fun r hr hrδ => ?_⟩
  have hrδ₀ : r ≤ δ := hrδ.trans (min_le_left _ _)
  obtain ⟨N₀,C,hC,hMatch⟩ := hMatch r hr hrδ₀
  refine ⟨max 1 N₀,C,hC,fun N hN z hz hzr hξ => ?_⟩
  have hNP : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN)
  have hN₀ : N₀ ≤ N := (le_max_right _ _).trans hN
  have hzRe : 0 < z.re := by
    have hBound := (abs_le.mp (Complex.abs_re_le_norm (z-1))).1
    simp only [Complex.sub_re, Complex.one_re] at hBound
    rw [hzr] at hBound
    linarith [hrδ₀.trans hδ₂]
  have hzSlit : z-1 ∈ Complex.slitPlane := by
    rcases hz with hi | hNeg | hPos
    · exact Or.inr (by simpa only [Complex.sub_im, Complex.one_im, sub_zero] using hi)
    · exact False.elim (by linarith)
    · exact Or.inl (by simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr hPos)
  have hzBall : dist z 1 < r₁ := by
    rw [dist_eq_norm,hzr]
    have := hrδ.trans (min_le_right δ (r₁/2))
    linarith
  rw [← hEq hzBall N hNP hzRe hzSlit]
  exact hMatch N hN₀ z hz hzr hξ

private theorem right_Phi_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (jacobiPhi z).im := by
  have hA : 0 ≤ (Complex.sqrt z).re := by rw [Complex.sqrt, Complex.cpow_inv_two_re]; positivity
  have hB : 0 ≤ (Complex.sqrt (z-1)).re := by rw [Complex.sqrt, Complex.cpow_inv_two_re]; positivity
  have hAi : 0 ≤ (Complex.sqrt z).im := by
    rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt hz.le]; positivity
  have hBi : 0 ≤ (Complex.sqrt (z-1)).im := by
    rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt (by simpa using hz.le)]; positivity
  norm_num only [jacobiPhi, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
    show (2:ℂ).re = (2:ℝ) by rfl, show (2:ℂ).im = (0:ℝ) by rfl, Complex.one_im, zero_mul, add_zero, zero_add, mul_zero, sub_zero]
  nlinarith [mul_nonneg hA hBi, mul_nonneg hAi hB]

private theorem right_Phi_im_neg {z : ℂ} (hz : z.im < 0) : (jacobiPhi z).im < 0 := by
  have hA : 0 ≤ (Complex.sqrt z).re := by rw [Complex.sqrt, Complex.cpow_inv_two_re]; positivity
  have hB : 0 ≤ (Complex.sqrt (z-1)).re := by rw [Complex.sqrt, Complex.cpow_inv_two_re]; positivity
  have hAi : (Complex.sqrt z).im ≤ 0 := by
    rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_neg_sqrt hz]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hBi : (Complex.sqrt (z-1)).im ≤ 0 := by
    rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_neg_sqrt (by simpa using hz)]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  norm_num only [jacobiPhi, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
    show (2:ℂ).re = (2:ℝ) by rfl, show (2:ℂ).im = (0:ℝ) by rfl, Complex.one_im, zero_mul, add_zero, zero_add, mul_zero, sub_zero]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hA hBi, mul_nonpos_of_nonpos_of_nonneg hAi hB]

/-- The actual conformal coordinate preserves the upper/lower sides near
one, uniformly for all positive degrees. -/
theorem eventually_jacobiRightCoordinate_sides :
    ∀ᶠ z in 𝓝 (1 : ℂ), ∀ N : ℕ, 0 < N →
      (0 < z.im → 0 < (jacobiRightCoordinate N z).im) ∧
      (z.im < 0 → (jacobiRightCoordinate N z).im < 0) := by
  have hRe : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), 0 < z.re := by
    exact Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < (1:ℂ).re))
  filter_upwards [jacobiConformalPhaseRight_eq_logPhaseRight,hRe] with z hz hRe N hN
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hFormula : (jacobiRightCoordinate N z).im =
      2*(N : ℝ)^2 * (Complex.log (jacobiPhi z)).re * (Complex.log (jacobiPhi z)).im := by
    rw [jacobiRightCoordinate,hz,jacobiLogPhaseRight,jacobiPhi_one,div_one]
    simp [Complex.mul_im, Complex.mul_re, pow_two]
    ring
  constructor
  · intro hIm
    have hSlit : z-1 ∈ Complex.slitPlane := Or.inr (by simpa using hIm.ne')
    have hLogRe : 0 < (Complex.log (jacobiPhi z)).re := by
      rw [Complex.log_re]; exact Real.log_pos (jacobiPhi_norm_gt_one_right hRe hSlit)
    have hLogIm : 0 < (Complex.log (jacobiPhi z)).im := by
      rw [Complex.log_im]
      have hPi := right_Phi_im_pos hIm
      have hNonneg : 0 ≤ (jacobiPhi z).arg := Complex.arg_nonneg_iff.mpr hPi.le
      have hNe : (jacobiPhi z).arg ≠ 0 := by
        intro h; exact hPi.ne' ((Complex.arg_eq_zero_iff.mp h).2)
      exact lt_of_le_of_ne hNonneg hNe.symm
    rw [hFormula]
    positivity
  · intro hIm
    have hSlit : z-1 ∈ Complex.slitPlane := Or.inr (by simpa using hIm.ne)
    have hLogRe : 0 < (Complex.log (jacobiPhi z)).re := by
      rw [Complex.log_re]; exact Real.log_pos (jacobiPhi_norm_gt_one_right hRe hSlit)
    have hLogIm : (Complex.log (jacobiPhi z)).im < 0 := by
      rw [Complex.log_im]; exact Complex.arg_neg_iff.mpr (right_Phi_im_neg hIm)
    rw [hFormula]
    exact mul_neg_of_pos_of_neg (by positivity) hLogIm

private theorem right_sub_one_halfPlane {x : ℝ} (_hx : x < 1) :
    Tendsto (fun z : ℂ => z-1) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝[{z : ℂ | 0 < z.im}] (-((1-x : ℝ) : ℂ))) ∧
    Tendsto (fun z : ℂ => z-1) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝[{z : ℂ | z.im < 0}] (-((1-x : ℝ) : ℂ))) := by
  have hC₀ : Tendsto (fun z : ℂ => z-1) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ)-1)) :=
    ((continuous_id : Continuous (fun z : ℂ => z)).sub
      (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))).tendsto (x : ℂ)
  have hVal : (x : ℂ)-1 = -((1-x : ℝ) : ℂ) := by push_cast; ring
  rw [hVal] at hC₀
  have hC := hC₀
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hC.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [Complex.sub_im, Complex.one_im, sub_zero] using hz
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hC.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [Complex.sub_im, Complex.one_im, sub_zero] using hz

/-- Full traces of the actual principal right weight root have product w. -/
theorem jacobiRightSzegoRoot_trace_product (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ U L : ℂ, U ≠ 0 ∧ L ≠ 0 ∧
      Tendsto (jacobiRightSzegoRoot a b) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 U) ∧
      Tendsto (jacobiRightSzegoRoot a b) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 L) ∧
      U*L = (SymplecticOrthogonal.jacobiWeight a b x : ℂ) := by
  let v := (x : ℂ)^((a : ℂ)/2)
  let ep := Complex.exp (((Real.log (1-x) : ℂ) + (Real.pi : ℂ)*Complex.I) * ((b : ℂ)/2))
  let em := Complex.exp (((Real.log (1-x) : ℂ) - (Real.pi : ℂ)*Complex.I) * ((b : ℂ)/2))
  have hv : v ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hx.1.ne'))
  have hz : Tendsto (fun z : ℂ => z^((a : ℂ)/2)) (𝓝 (x : ℂ)) (𝓝 v) :=
    (analyticAt_id.cpow analyticAt_const (Or.inl (by simpa using hx.1))).continuousAt.tendsto
  obtain ⟨hUp,hLo⟩ := tendsto_cpow_at_neg (sub_pos.mpr hx.2) ((b : ℂ)/2)
  obtain ⟨hSubUp,hSubLo⟩ := right_sub_one_halfPlane hx.2
  refine ⟨v*ep,v*em,mul_ne_zero hv (Complex.exp_ne_zero _),mul_ne_zero hv (Complex.exp_ne_zero _),
    (hz.mono_left nhdsWithin_le_nhds).mul (hUp.comp hSubUp),
    (hz.mono_left nhdsWithin_le_nhds).mul (hLo.comp hSubLo), ?_⟩
  have hv₂ : v^2 = (x : ℂ)^(a : ℂ) := by
    dsimp [v]
    rw [← Complex.cpow_nat_mul]
    congr 1
    ring
  have he : ep*em = (((1-x : ℝ) : ℂ))^(b : ℂ) := by
    dsimp [ep,em]
    rw [← Complex.exp_add, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'),
      ← Complex.ofReal_log (sub_pos.mpr hx.2).le]
    congr 1
    ring
  calc
    _ = v^2*(ep*em) := by ring
    _ = _ := by
      rw [hv₂,he, ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_pos.mpr hx.2).le, ← Complex.ofReal_mul]
      rfl

/-- Full conformal-factor traces have reciprocal boundary values on the cut. -/
theorem jacobiPhi_trace_product {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ U L : ℂ, U ≠ 0 ∧ L ≠ 0 ∧
      Tendsto jacobiPhi (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 U) ∧
      Tendsto jacobiPhi (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 L) ∧ U*L = 1 := by
  let A := ((x ^ (1/2 : ℝ) : ℝ) : ℂ)
  let B := (((1-x) ^ (1/2 : ℝ) : ℝ) : ℂ)
  have hA : Tendsto Complex.sqrt (𝓝 (x : ℂ)) (𝓝 A) := by
    have h := (Complex.continuousAt_sqrt (z := (x : ℂ)) (Or.inl (by simpa using hx.1.le))).tendsto
    have hVal : Complex.sqrt (x : ℂ) = A := by
      unfold Complex.sqrt
      rw [show (2 : ℂ)⁻¹ = ((1/2 : ℝ) : ℂ) by push_cast; norm_num, ← Complex.ofReal_cpow hx.1.le]
    rwa [hVal] at h
  obtain ⟨hU,hL⟩ := tendsto_cpow_at_neg (sub_pos.mpr hx.2) (1/2 : ℂ)
  obtain ⟨hSU,hSL⟩ := right_sub_one_halfPlane hx.2
  obtain ⟨hEu,hEl⟩ := exp_half_boundary (sub_pos.mpr hx.2)
  rw [hEu] at hU
  rw [hEl] at hL
  have hBU : Tendsto (fun z : ℂ => Complex.sqrt (z-1)) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (B*Complex.I)) := by
    simpa only [Complex.sqrt, show (1/2 : ℂ) = 2⁻¹ by norm_num, Function.comp_def, B] using hU.comp hSU
  have hBL : Tendsto (fun z : ℂ => Complex.sqrt (z-1)) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (-B*Complex.I)) := by
    simpa only [Complex.sqrt, show (1/2 : ℂ) = 2⁻¹ by norm_num, Function.comp_def, B] using hL.comp hSL
  let p := 2*(x : ℂ)-1+2*A*(B*Complex.I)
  let m := 2*(x : ℂ)-1+2*A*(-B*Complex.I)
  have hUphi : Tendsto jacobiPhi (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 p) :=
    (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 2).sub_const 1).add
      (((hA.mono_left nhdsWithin_le_nhds).const_mul 2).mul hBU)
  have hLphi : Tendsto jacobiPhi (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 m) :=
    (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 2).sub_const 1).add
      (((hA.mono_left nhdsWithin_le_nhds).const_mul 2).mul hBL)
  have hA₂ : A^2 = (x : ℂ) := by
    dsimp [A]
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
    norm_num
  have hB₂ : B^2 = ((1-x : ℝ) : ℂ) := by
    dsimp [B]
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hx.2).le]
    norm_num
  have hpm : p*m = 1 := by
    dsimp [p,m]
    ring_nf
    simp only [Complex.I_sq,hA₂,hB₂]
    push_cast
    ring
  refine ⟨p,m,?_,?_,hUphi,hLphi,hpm⟩
  · intro h; rw [h,zero_mul] at hpm; exact zero_ne_one hpm
  · intro h; rw [h,mul_zero] at hpm; exact zero_ne_one hpm

/-- Ordinary full half-plane traces of the standard Bessel middle jump. -/
theorem jacobiRightBesselModel_middle_full_jumps {b r : ℝ} (hb : -1 < b) (hr : 0 < r) :
    ∃ L U : RHMatrix,
      Tendsto (jacobiRightBesselModel b) (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))) (𝓝 L) ∧
      Tendsto (jacobiRightBesselModel b) (𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ))) (𝓝 U) ∧
      U = L * jacobiOuterJump 1 := by
  have hξ : -(r : ℂ) ∈ rhRay 1 := ⟨r,hr,by rw [rhRayDir_middle,mul_neg,mul_one]⟩
  obtain ⟨L,U,hL,hU,hJ⟩ := jacobiRightBesselModel_jumps hb 1 hξ
  rw [rhTrace,rhSide_middle_nhds hr false] at hL
  rw [rhTrace,rhSide_middle_nhds hr true] at hU
  exact ⟨L,U,hL,hU,by simpa [rhJump,jacobiOuterJump] using hJ⟩

private theorem right_middle_prefactor_cancel {wp wm u w : ℂ}
    (hwp : wp ≠ 0) (hwm : wm ≠ 0) (hu : u ≠ 0) (hProd : wp*wm=w) :
    jacobiOuterJump w * rhDiagonal wp wp⁻¹ * jacobiOuterM⁻¹ *
      rhDiagonal (Complex.I*u) (Complex.I*u)⁻¹ =
        rhDiagonal wm wm⁻¹ * jacobiOuterM⁻¹ * rhDiagonal u u⁻¹ := by
  subst w
  rw [jacobiOuterM_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiOuterJump,rhDiagonal,jacobiOuterMInv,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp [hwp,hwm,hu]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]

private theorem right_middle_gauge_jump {wp wm pp pm w : ℂ}
    (hwp : wp ≠ 0) (hwm : wm ≠ 0) (hpm : pm ≠ 0) (hW : wp*wm=w) (hP : pp*pm=1) :
    jacobiOuterJump 1 * rhDiagonal wp⁻¹ wp * rhDiagonal pp⁻¹ pp =
      rhDiagonal wm⁻¹ wm * rhDiagonal pm⁻¹ pm * jacobiOuterJump w := by
  have hpp : pp=pm⁻¹ := by
    apply mul_right_cancel₀ hpm
    rw [inv_mul_cancel₀ hpm]
    exact hP
  subst pp
  subst w
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobiOuterJump,rhDiagonal,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp [hwp,hwm,hpm]

/-- The literal right construction has the weighted interval jump whenever
its actual conformal map carries the two local sides to the model sides.
The side obligations are discharged uniformly near one below. -/
theorem jacobiRightPaper_interval_jump_of_coordinate (a : ℝ) {b x r : ℝ} (N : ℕ)
    (hb : -1 < b) (hx : x ∈ Ioo (0:ℝ) 1) (hr : 0 < r)
    (hCont : ContinuousAt (jacobiRightCoordinate N) (x : ℂ))
    (hVal : jacobiRightCoordinate N (x : ℂ) = -(r : ℂ))
    (hSides : ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → 0 < (jacobiRightCoordinate N z).im) ∧
      (z.im < 0 → (jacobiRightCoordinate N z).im < 0)) :
    ∃ U L : RHMatrix,
      Tendsto (jacobiRightPaperParametrix a b N)
        (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 U) ∧
      Tendsto (jacobiRightPaperParametrix a b N)
        (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 L) ∧
      U = L * jacobiOuterJump (SymplecticOrthogonal.jacobiWeight a b x : ℂ) := by
  have hUp : Tendsto (jacobiRightCoordinate N) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [hVal] using hCont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hSides.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzIm
    exact hz.1 hzIm
  have hLo : Tendsto (jacobiRightCoordinate N) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [hVal] using hCont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hSides.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzIm
    exact hz.2 hzIm
  let u := Complex.exp (((Real.log r : ℂ) - (Real.pi : ℂ)*Complex.I)*(1/4 : ℂ))
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hQu,hQl⟩ := tendsto_cpow_at_neg hr (1/4 : ℂ)
  rw [jacobiOuterQuarter_boundary_multiplier] at hQu
  have hQu := hQu.comp hUp
  have hQl := hQl.comp hLo
  obtain ⟨PU,PL,hPU,hPL,hPJ⟩ := jacobiOuterParametrix_trace_jump a b hx
  obtain ⟨wp,wm,hwp,hwm,hWp,hWm,hW⟩ := jacobiRightSzegoRoot_trace_product a b hx
  obtain ⟨pp,pm,hpp,hpm,hPp,hPm,hP⟩ := jacobiPhi_trace_product hx
  obtain ⟨BL,BU,hBL,hBU,hBJ⟩ := jacobiRightBesselModel_middle_full_jumps hb hr
  have hDwp := (continuous_jacobiOuterDiagonal.tendsto (wp,wp⁻¹)).comp (hWp.prodMk_nhds (hWp.inv₀ hwp))
  have hDwm := (continuous_jacobiOuterDiagonal.tendsto (wm,wm⁻¹)).comp (hWm.prodMk_nhds (hWm.inv₀ hwm))
  have hDqu := (continuous_jacobiOuterDiagonal.tendsto (Complex.I*u,(Complex.I*u)⁻¹)).comp
    (hQu.prodMk_nhds (hQu.inv₀ (mul_ne_zero Complex.I_ne_zero hu)))
  have hDql := (continuous_jacobiOuterDiagonal.tendsto (u,u⁻¹)).comp (hQl.prodMk_nhds (hQl.inv₀ hu))
  let E := PL * rhDiagonal wm wm⁻¹ * jacobiOuterM⁻¹ * rhDiagonal u u⁻¹
  have hEU : Tendsto (jacobiRightPrefactor a b N)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 E) := by
    have h := ((hPU.mul hDwp).mul (tendsto_const_nhds (x := jacobiOuterM⁻¹))).mul hDqu
    have hEq : PU * rhDiagonal wp wp⁻¹ * jacobiOuterM⁻¹ * rhDiagonal (Complex.I*u) (Complex.I*u)⁻¹ = E := by
      rw [hPJ]
      simp only [mul_assoc]
      simpa only [E,mul_assoc,SymplecticOrthogonal.jacobiWeight,Real.rpow_eq_pow] using
        congrArg (PL * ·) (right_middle_prefactor_cancel hwp hwm hu hW)
    rw [hEq] at h
    change Tendsto (fun z => jacobiOuterParametrix a b z *
      rhDiagonal (jacobiRightSzegoRoot a b z) (jacobiRightSzegoRoot a b z)⁻¹ *
      jacobiOuterM⁻¹ * rhDiagonal ((jacobiRightCoordinate N z)^(1/4:ℂ))
        ((jacobiRightCoordinate N z)^(1/4:ℂ))⁻¹) _ _
    simpa only [Function.comp_def,Prod.fst,Prod.snd] using h
  have hEL : Tendsto (jacobiRightPrefactor a b N)
      (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 E) :=
    ((hPL.mul hDwm).mul tendsto_const_nhds).mul hDql
  have hIwU := (continuous_jacobiOuterDiagonal.tendsto (wp⁻¹,wp)).comp ((hWp.inv₀ hwp).prodMk_nhds hWp)
  have hIwL := (continuous_jacobiOuterDiagonal.tendsto (wm⁻¹,wm)).comp ((hWm.inv₀ hwm).prodMk_nhds hWm)
  have hIpU := (continuous_jacobiOuterDiagonal.tendsto ((pp^N)⁻¹,pp^N)).comp
    (((hPp.pow N).inv₀ (pow_ne_zero N hpp)).prodMk_nhds (hPp.pow N))
  have hIpL := (continuous_jacobiOuterDiagonal.tendsto ((pm^N)⁻¹,pm^N)).comp
    (((hPm.pow N).inv₀ (pow_ne_zero N hpm)).prodMk_nhds (hPm.pow N))
  refine ⟨E * BU * rhDiagonal wp⁻¹ wp * rhDiagonal (pp^N)⁻¹ (pp^N),
    E * BL * rhDiagonal wm⁻¹ wm * rhDiagonal (pm^N)⁻¹ (pm^N),
    ((hEU.mul (hBU.comp hUp)).mul hIwU).mul hIpU,
    ((hEL.mul (hBL.comp hLo)).mul hIwL).mul hIpL, ?_⟩
  rw [hBJ]
  simp only [mul_assoc]
  congr 1
  congr 1
  have hPow : pp^N * pm^N = 1 := by rw [← mul_pow,hP,one_pow]
  simpa only [mul_assoc] using right_middle_gauge_jump hwp hwm (pow_ne_zero N hpm) hW hPow

/-- The actual right parametrix has the full weighted Jacobi interval
jump on a single punctured left neighbourhood of one, for every positive
finite degree. No conformal side or trace hypotheses remain. -/
theorem eventually_jacobiRightPaper_interval_jump (a : ℝ) {b : ℝ} (hb : -1 < b) :
    ∀ᶠ x : ℝ in 𝓝[<] 1, ∀ N : ℕ, 0 < N →
      ∃ U L : RHMatrix,
        Tendsto (jacobiRightPaperParametrix a b N)
          (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 U) ∧
        Tendsto (jacobiRightPaperParametrix a b N)
          (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 L) ∧
        U = L * jacobiOuterJump (SymplecticOrthogonal.jacobiWeight a b x : ℂ) := by
  have hAt : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝 (1:ℂ)) := by
    exact_mod_cast (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have hReflect : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    have hC : Continuous (fun x : ℝ => 1-x) := by fun_prop
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [sub_self] using (hC.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr hx
  have hPositive : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x :=
    (lt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hAt.eventually analyticAt_jacobiConformalPhaseRight.eventually_analyticAt,
    hAt.eventually eventually_jacobiRightCoordinate_sides.eventually_nhds,
    hReflect.eventually jacobiConformalPhase_upperCut,self_mem_nhdsWithin,hPositive]
    with x hAnalytic hSides hCut hx hxPos N hN
  let r : ℝ := -(N:ℝ)^2 * jacobiHardEdgeCoordinate (1-x)
  have hr' : 0 < r := by
    dsimp [r]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (pow_pos (Nat.cast_pos.mpr hN) 2))
      (jacobiHardEdgeCoordinate_neg (sub_pos.mpr hx))
  apply jacobiRightPaper_interval_jump_of_coordinate a N hb ⟨hxPos,hx⟩ hr'
    (analyticAt_const.mul hAnalytic).continuousAt
  · dsimp [jacobiRightCoordinate,jacobiConformalPhaseRight]
    rw [show (1:ℂ)-(x:ℂ)=((1-x:ℝ):ℂ) by push_cast; rfl,hCut]
    dsimp [r]
    push_cast
    ring
  · filter_upwards [hSides] with z hz
    exact hz N hN

/-- The initial slit-domain right construction is genuinely holomorphic;
its only local contours are the pulled-back model rays and the Jacobi cut. -/
theorem analyticAt_jacobiRightPaperParametrix (a : ℝ) {b : ℝ} (hb : -1 < b)
    (N : ℕ) {z : ℂ} (hz : z.im ≠ 0 ∨ 1 < z.re)
    (hPhase : AnalyticAt ℂ jacobiConformalPhaseRight z)
    (hξ : jacobiRightCoordinate N z ∈ rhDomain) :
    AnalyticAt ℂ (jacobiRightPaperParametrix a b N) z := by
  have h₀ : z ∈ Complex.slitPlane := hz.elim Or.inr (fun h => Or.inl (lt_trans zero_lt_one h))
  have h₁ : z-1 ∈ Complex.slitPlane := by
    rcases hz with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl (by simpa using sub_pos.mpr h)
  have hOuter : z ∈ jacobiOuterDomain := hz.elim Or.inl (fun h => Or.inr (Or.inr h))
  have hW := analyticAt_jacobiRightSzegoRoot a b h₀ h₁
  have hW₀ := jacobiRightSzegoRoot_ne_zero a b (Complex.slitPlane_ne_zero h₀)
    (by simpa only [sub_ne_zero] using Complex.slitPlane_ne_zero h₁)
  have hC : AnalyticAt ℂ (jacobiRightCoordinate N) z := analyticAt_const.mul hPhase
  have hQ : AnalyticAt ℂ (fun w => (jacobiRightCoordinate N w)^(1/4:ℂ)) z :=
    hC.cpow analyticAt_const (slit_of_mem_rhDomain hξ)
  have hQ₀ : (jacobiRightCoordinate N z)^(1/4:ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hξ.1)
  have hE : AnalyticAt ℂ (jacobiRightPrefactor a b N) z :=
    (((analyticAt_jacobiOuterParametrix a b hOuter).mul
      (analyticAt_rhDiagonal_comp hW (hW.inv hW₀))).mul analyticAt_const).mul
      (analyticAt_rhDiagonal_comp hQ (hQ.inv hQ₀))
  have hP := (analyticAt_jacobiPhi hz).pow N
  exact ((hE.mul ((analyticOnNhd_jacobiRightBesselModel hb _ hξ).comp hC)).mul
    (analyticAt_rhDiagonal_comp (hW.inv hW₀) hW)).mul
      (analyticAt_rhDiagonal_comp (hP.inv (pow_ne_zero N (jacobiPhi_ne_zero z))) hP)

/-- Literal local lens sides: inverse images of the common model's oriented
sides under the actual conformal coordinate. -/
def jacobiRightSide (N : ℕ) (j : Fin 3) (z : ℂ) (plus : Bool) : Set ℂ :=
  jacobiRightCoordinate N ⁻¹' rhSide j (jacobiRightCoordinate N z) plus

private theorem right_lateral_gauge (c w p : ℂ) (hw : w ≠ 0) (hp : p ≠ 0) :
    rhLower c * rhDiagonal w⁻¹ w * rhDiagonal p⁻¹ p =
      rhDiagonal w⁻¹ w * rhDiagonal p⁻¹ p * rhLower (c * w⁻¹^2 * p⁻¹^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhLower,rhDiagonal,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp

/-- Exact lateral pullback jumps. Their coefficient is then reduced to the
analytic Jacobi weight by the signed branch identity for W below. -/
theorem jacobiRightPaper_lateral_jump (a : ℝ) {b : ℝ} (hb : -1 < b)
    (N : ℕ) (j : Fin 3) (hj : j ≠ 1) {z : ℂ}
    (hE : ContinuousAt (jacobiRightPrefactor a b N) z)
    (hW : ContinuousAt (jacobiRightSzegoRoot a b) z)
    (hP : ContinuousAt jacobiPhi z)
    (hC : ContinuousAt (jacobiRightCoordinate N) z)
    (hW₀ : jacobiRightSzegoRoot a b z ≠ 0)
    (hRay : jacobiRightCoordinate N z ∈ rhRay j) :
    ∃ U L : RHMatrix,
      Tendsto (jacobiRightPaperParametrix a b N) (𝓝[jacobiRightSide N j z true] z) (𝓝 U) ∧
      Tendsto (jacobiRightPaperParametrix a b N) (𝓝[jacobiRightSide N j z false] z) (𝓝 L) ∧
      U = L * rhLower ((if j = 0 then rhPhase b else rhPhase (-b)) *
        (jacobiRightSzegoRoot a b z)⁻¹^2 * ((jacobiPhi z)^N)⁻¹^2) := by
  have hMap (plus : Bool) : Tendsto (jacobiRightCoordinate N)
      (𝓝[jacobiRightSide N j z plus] z) (𝓝[rhSide j (jacobiRightCoordinate N z) plus] (jacobiRightCoordinate N z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hC.tendsto.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  obtain ⟨BL,BU,hBL,hBU,hJ⟩ := jacobiRightBesselModel_jumps hb j hRay
  have hDJ : rhJump b j = rhLower (if j=0 then rhPhase b else rhPhase (-b)) := by
    fin_cases j <;> simp_all [rhJump]
  rw [hDJ] at hJ
  have hWE (plus : Bool) : Tendsto (jacobiRightSzegoRoot a b)
      (𝓝[jacobiRightSide N j z plus] z) (𝓝 (jacobiRightSzegoRoot a b z)) :=
    hW.tendsto.mono_left nhdsWithin_le_nhds
  have hPE (plus : Bool) : Tendsto (fun w => jacobiPhi w ^ N)
      (𝓝[jacobiRightSide N j z plus] z) (𝓝 (jacobiPhi z ^ N)) :=
    (hP.tendsto.mono_left nhdsWithin_le_nhds).pow N
  have hEE (plus : Bool) : Tendsto (jacobiRightPrefactor a b N)
      (𝓝[jacobiRightSide N j z plus] z) (𝓝 (jacobiRightPrefactor a b N z)) :=
    hE.tendsto.mono_left nhdsWithin_le_nhds
  have hDW (plus : Bool) := (continuous_jacobiOuterDiagonal.tendsto
    ((jacobiRightSzegoRoot a b z)⁻¹,jacobiRightSzegoRoot a b z)).comp
      (((hWE plus).inv₀ hW₀).prodMk_nhds (hWE plus))
  have hDP (plus : Bool) := (continuous_jacobiOuterDiagonal.tendsto
    ((jacobiPhi z^N)⁻¹,jacobiPhi z^N)).comp
      (((hPE plus).inv₀ (pow_ne_zero N (jacobiPhi_ne_zero z))).prodMk_nhds (hPE plus))
  refine ⟨jacobiRightPrefactor a b N z * BU *
      rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
      rhDiagonal ((jacobiPhi z)^N)⁻¹ ((jacobiPhi z)^N),
    jacobiRightPrefactor a b N z * BL *
      rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
      rhDiagonal ((jacobiPhi z)^N)⁻¹ ((jacobiPhi z)^N),
    (((hEE true).mul (hBU.comp (hMap true))).mul (hDW true)).mul (hDP true),
    (((hEE false).mul (hBL.comp (hMap false))).mul (hDW false)).mul (hDP false), ?_⟩
  rw [hJ]
  simpa only [mul_assoc] using congrArg ((jacobiRightPrefactor a b N z * BL) * ·)
    (right_lateral_gauge (if j=0 then rhPhase b else rhPhase (-b))
      (jacobiRightSzegoRoot a b z) (jacobiPhi z^N) hW₀ (pow_ne_zero N (jacobiPhi_ne_zero z)))

/-- The analytic continuation of the undeformed Jacobi weight in a lens. -/
def jacobiRightAnalyticWeight (a b : ℝ) (z : ℂ) : ℂ := z^(a:ℂ)*(1-z)^(b:ℂ)

private theorem right_log_neg_upper {v : ℂ} (hv : v.im < 0) :
    Complex.log (-v) = Complex.log v + (Real.pi : ℂ)*Complex.I := by
  apply Complex.ext
  · simp only [Complex.log_re,norm_neg,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  · simp only [Complex.log_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
    exact Complex.arg_neg_eq_arg_add_pi_of_im_neg hv

private theorem right_log_neg_lower {v : ℂ} (hv : 0 < v.im) :
    Complex.log (-v) = Complex.log v - (Real.pi : ℂ)*Complex.I := by
  apply Complex.ext
  · simp only [Complex.log_re,norm_neg,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_zero]
  · simp only [Complex.log_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
    exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos hv

/-- The upper lens branch of (62): W²=e^{πib}w. -/
theorem jacobiRightSzegoRoot_sq_upper (a b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    jacobiRightSzegoRoot a b z ^ 2 = rhPhase b * jacobiRightAnalyticWeight a b z := by
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  have hz₁ : z ≠ 1 := by intro h; simp [h] at hz
  have hv : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz₁)
  rw [jacobiRightSzegoRoot_sq a b hz₀ hz₁,jacobiRightAnalyticWeight,
    Complex.cpow_def_of_ne_zero (sub_ne_zero.mpr hz₁),Complex.cpow_def_of_ne_zero hv,
    show z-1 = -(1-z) by ring,right_log_neg_upper (by simpa using neg_neg_of_pos hz)]
  rw [add_mul,Complex.exp_add]
  rw [rhPhase]
  push_cast
  ring_nf

/-- The lower lens branch of (62): W²=e^{-πib}w. -/
theorem jacobiRightSzegoRoot_sq_lower (a b : ℝ) {z : ℂ} (hz : z.im < 0) :
    jacobiRightSzegoRoot a b z ^ 2 = rhPhase (-b) * jacobiRightAnalyticWeight a b z := by
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  have hz₁ : z ≠ 1 := by intro h; simp [h] at hz
  have hv : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz₁)
  rw [jacobiRightSzegoRoot_sq a b hz₀ hz₁,jacobiRightAnalyticWeight,
    Complex.cpow_def_of_ne_zero (sub_ne_zero.mpr hz₁),Complex.cpow_def_of_ne_zero hv,
    show z-1 = -(1-z) by ring,right_log_neg_lower (by simpa using neg_pos.mpr hz)]
  rw [sub_mul,Complex.exp_sub]
  rw [rhPhase]
  push_cast
  rw [show (Real.pi : ℂ)*(-(b:ℂ))*Complex.I = -((Real.pi:ℂ)*Complex.I*(b:ℂ)) by ring,
    Complex.exp_neg]
  ring_nf

/-- Holomorphy of the literal analytic prefactor away from the real cut;
no Bessel-ray exclusion is needed for the prefactor. -/
theorem analyticAt_jacobiRightPrefactor (a b : ℝ) (N : ℕ) {z : ℂ}
    (hz : z.im ≠ 0 ∨ 1 < z.re)
    (hPhase : AnalyticAt ℂ jacobiConformalPhaseRight z)
    (hξ : jacobiRightCoordinate N z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (jacobiRightPrefactor a b N) z := by
  have h₀ : z ∈ Complex.slitPlane := hz.elim Or.inr (fun h => Or.inl (lt_trans zero_lt_one h))
  have h₁ : z-1 ∈ Complex.slitPlane := by
    rcases hz with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl (by simpa using sub_pos.mpr h)
  have hOuter : z ∈ jacobiOuterDomain := hz.elim Or.inl (fun h => Or.inr (Or.inr h))
  have hW := analyticAt_jacobiRightSzegoRoot a b h₀ h₁
  have hW₀ := jacobiRightSzegoRoot_ne_zero a b (Complex.slitPlane_ne_zero h₀)
    (by simpa only [sub_ne_zero] using Complex.slitPlane_ne_zero h₁)
  have hC : AnalyticAt ℂ (jacobiRightCoordinate N) z := analyticAt_const.mul hPhase
  have hQ : AnalyticAt ℂ (fun w => (jacobiRightCoordinate N w)^(1/4:ℂ)) z :=
    hC.cpow analyticAt_const hξ
  have hQ₀ : (jacobiRightCoordinate N z)^(1/4:ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hξ))
  exact (((analyticAt_jacobiOuterParametrix a b hOuter).mul
      (analyticAt_rhDiagonal_comp hW (hW.inv hW₀))).mul analyticAt_const).mul
      (analyticAt_rhDiagonal_comp hQ (hQ.inv hQ₀))

/-- On both actual conformal pullback lenses near one the displayed right
parametrix has exactly the undeformed finite Jacobi lower-triangular jump.
The neighbourhood is independent of N. -/
theorem eventually_jacobiRightPaper_lens_jumps (a : ℝ) {b : ℝ} (hb : -1 < b) :
    ∀ᶠ z in 𝓝 (1 : ℂ), ∀ N : ℕ, 0 < N → ∀ j : Fin 3,
      ((j=0 ∧ 0<z.im) ∨ (j=2 ∧ z.im<0)) →
      jacobiRightCoordinate N z ∈ rhRay j →
      ∃ U L : RHMatrix,
        Tendsto (jacobiRightPaperParametrix a b N) (𝓝[jacobiRightSide N j z true] z) (𝓝 U) ∧
        Tendsto (jacobiRightPaperParametrix a b N) (𝓝[jacobiRightSide N j z false] z) (𝓝 L) ∧
        U = L * rhLower ((jacobiRightAnalyticWeight a b z)⁻¹ * ((jacobiPhi z)^N)⁻¹^2) := by
  filter_upwards [analyticAt_jacobiConformalPhaseRight.eventually_analyticAt,
    eventually_jacobiRightCoordinate_sides] with z hPhase hSides N hN j hj hRay
  have hzIm : z.im ≠ 0 := hj.elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hzIm
  have hz₁ : z ≠ 1 := by intro h; simp [h] at hzIm
  have hS₀ : z ∈ Complex.slitPlane := Or.inr hzIm
  have hS₁ : z-1 ∈ Complex.slitPlane := Or.inr (by simpa using hzIm)
  have hξ : jacobiRightCoordinate N z ∈ Complex.slitPlane := Or.inr
    (hj.elim (fun h => ((hSides N hN).1 h.2).ne') (fun h => ((hSides N hN).2 h.2).ne))
  have hj₁ : j ≠ 1 := by rcases hj with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hW₀ := jacobiRightSzegoRoot_ne_zero a b hz₀ hz₁
  obtain ⟨U,L,hU,hL,hJ⟩ := jacobiRightPaper_lateral_jump a hb N j hj₁
    (analyticAt_jacobiRightPrefactor a b N (Or.inl hzIm) hPhase hξ).continuousAt
    (analyticAt_jacobiRightSzegoRoot a b hS₀ hS₁).continuousAt
    (analyticAt_jacobiPhi (Or.inl hzIm)).continuousAt
    (analyticAt_const.mul hPhase).continuousAt hW₀ hRay
  refine ⟨U,L,hU,hL,?_⟩
  have hWSq : jacobiRightSzegoRoot a b z ^ 2 =
      (if j=0 then rhPhase b else rhPhase (-b)) * jacobiRightAnalyticWeight a b z := by
    rcases hj with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · simpa using jacobiRightSzegoRoot_sq_upper a b h
    · simpa using jacobiRightSzegoRoot_sq_lower a b h
  have hc₀ : (if j=0 then rhPhase b else rhPhase (-b)) ≠ 0 := by
    split_ifs <;> exact Complex.exp_ne_zero _
  have hCoeff : (if j=0 then rhPhase b else rhPhase (-b)) *
      (jacobiRightSzegoRoot a b z)⁻¹^2 = (jacobiRightAnalyticWeight a b z)⁻¹ := by
    rw [inv_pow,hWSq,mul_inv_rev]
    simp only [mul_left_comm (if j=0 then rhPhase b else rhPhase (-b)),
      mul_inv_cancel₀ hc₀,mul_one]
  simpa only [← mul_assoc,hCoeff] using hJ

private theorem right_det_M : jacobiOuterM.det = 1 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hD : (!![(1:ℂ),Complex.I;Complex.I,1] : RHMatrix).det = 2 := by
    norm_num [Matrix.det_fin_two]
  rw [jacobiOuterM,Matrix.det_smul,hD]
  simp only [Fintype.card_fin,Complex.ofReal_inv,inv_pow,hs]
  norm_num

/-- Determinant one for the literal local Bessel construction. -/
theorem det_jacobiRightPaperParametrix (a : ℝ) {b : ℝ} (hb : -1 < b) (N : ℕ) {z : ℂ}
    (hz : z ∈ jacobiOuterDomain) (hξ : jacobiRightCoordinate N z ≠ 0) :
    (jacobiRightPaperParametrix a b N z).det = 1 := by
  have hW := jacobiRightSzegoRoot_ne_zero a b (jacobiOuterDomain_ne_zero hz) (jacobiOuterDomain_ne_one hz)
  have hQ : (jacobiRightCoordinate N z)^(1/4:ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  have hP := pow_ne_zero N (jacobiPhi_ne_zero z)
  simp only [jacobiRightPaperParametrix,jacobiRightPrefactor,Matrix.det_mul,
    det_jacobiOuterParametrix a b hz,Matrix.det_nonsing_inv,right_det_M,
    det_jacobiRightBesselModel hb hξ,det_rhDiagonal,mul_inv_cancel₀ hW,
    inv_mul_cancel₀ hW,mul_inv_cancel₀ hQ,inv_mul_cancel₀ hP,Ring.inverse_one,mul_one]

/-- Reflection matrix relating the two undeformed endpoint constructions. -/
def jacobiRightReflection : RHMatrix := rhDiagonal 1 (-1)

private theorem right_outer_reflect_domain {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    1-z ∈ jacobiOuterDomain := by
  rcases hz with h | h | h
  · exact Or.inl (by simpa using neg_ne_zero.mpr h)
  · exact Or.inr (Or.inr (by simpa using sub_lt_sub_left h 1))
  · exact Or.inr (Or.inl (by simpa using sub_neg.mpr h))

private theorem right_outer_reflect_ratio {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    jacobiOuterRatio (1-z) = (jacobiOuterRatio z)⁻¹ := by
  have h₀ := jacobiOuterDomain_ne_zero hz
  have h₁ := jacobiOuterDomain_ne_one hz
  unfold jacobiOuterRatio
  apply eq_inv_of_mul_eq_one_left
  field_simp
  ring

private theorem right_outer_reflect_core (u c d : ℂ) :
    jacobiRightReflection * (rhDiagonal c⁻¹ c * jacobiOuterCore u * rhDiagonal d d⁻¹) * jacobiRightReflection =
      rhDiagonal c⁻¹ c * jacobiOuterCore u⁻¹ * rhDiagonal d d⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiRightReflection,rhDiagonal,jacobiOuterCore,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;> simp

/-- Exact a↔b, z↦1−z reflection of the normalized outer solution. -/
theorem jacobiOuterParametrix_reflect (a b : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    jacobiOuterParametrix a b z = jacobiRightReflection *
      jacobiOuterParametrix b a (1-z) * jacobiRightReflection := by
  have hArg := Complex.slitPlane_arg_ne_pi (jacobiOuterRatio_mem_slit hz)
  have hRoot : jacobiOuterRoot (1-z) = (jacobiOuterRoot z)⁻¹ := by
    rw [jacobiOuterRoot,right_outer_reflect_ratio hz,Complex.inv_cpow _ _ hArg]
    rfl
  have hQ : jacobiOuterQuarter (1-z) = (jacobiOuterQuarter z)⁻¹ := by
    rw [jacobiOuterQuarter,right_outer_reflect_ratio hz,Complex.inv_cpow _ _ hArg]
    rfl
  have hD : jacobiInverseSzego b a (1-z) = jacobiInverseSzego a b z := by
    simp only [jacobiInverseSzego,hRoot,inv_inv,add_comm]
  have hDi : jacobiInverseSzegoInfinity b a = jacobiInverseSzegoInfinity a b := by
    simp only [jacobiInverseSzegoInfinity,add_comm]
  simp only [jacobiOuterParametrix,hQ,hD,hDi,right_outer_reflect_core,inv_inv]

private theorem right_prefactor_reflect_algebra (P : RHMatrix) {s w q : ℂ}
    (hs : s^2=1) (hw : w ≠ 0) (hq : q ≠ 0) :
    (jacobiRightReflection * P * jacobiRightReflection) * rhDiagonal w w⁻¹ * jacobiOuterM⁻¹ * rhDiagonal q q⁻¹ =
      (-s*Complex.I) • (jacobiRightReflection *
        (P * rhDiagonal (s*w*Complex.I) (s*w*Complex.I)⁻¹ * jacobiLocalMixMinus * rhDiagonal q q⁻¹)) := by
  have hs₀ : s ≠ 0 := by intro h; simp [h] at hs
  have hsInv : s⁻¹=s := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hs)
  rw [jacobiOuterM_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiRightReflection,rhDiagonal,jacobiOuterMInv,jacobiLocalMixMinus,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,hsInv]
  all_goals simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals simp
  all_goals field_simp
  all_goals try ring_nf
  all_goals try simp [Complex.I_sq,hs]
  all_goals ring

/-- The right prefactor is precisely the reflected checked left prefactor,
with its finite-degree phase removed. -/
theorem jacobiRightPrefactor_reflect (a b : ℝ) {N : ℕ} (_hN : 0 < N) {z : ℂ}
    (hz : z ∈ jacobiOuterDomain) (hξ : jacobiRightCoordinate N z ≠ 0) :
    jacobiRightPrefactor a b N z = (-(-1:ℂ)^N*Complex.I) •
      (jacobiRightReflection * jacobiLocalPrincipalPrefactor N b a (1-z)) := by
  have hs : ((-1:ℂ)^N)^2=1 := by
    rw [←pow_mul,show N*2=2*N by omega,pow_mul]
    norm_num
  have hw := jacobiRightSzegoRoot_ne_zero a b (jacobiOuterDomain_ne_zero hz) (jacobiOuterDomain_ne_one hz)
  have hq : (jacobiRightCoordinate N z)^(1/4:ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  have hW : jacobiLocalWeightRoot b a (1-z) = jacobiRightSzegoRoot a b z := by
    simp only [jacobiLocalWeightRoot,jacobiRightSzegoRoot,show -(1-z)=z-1 by ring,
      show (1:ℂ)-(1-z)=z by ring,mul_comm]
  have hC : jacobiLocalCoordinate N (1-z) = jacobiRightCoordinate N z := rfl
  rw [jacobiRightPrefactor,jacobiOuterParametrix_reflect a b hz]
  rw [jacobiLocalPrincipalPrefactor,hW,hC,jacobiLocalMatchingDiagonal]
  exact right_prefactor_reflect_algebra _ hs hw hq

/-- A concrete holomorphic extension of the right analytic prefactor. -/
def jacobiRightAnalyticPrefactor (a b : ℝ) (N : ℕ) (z : ℂ) : RHMatrix :=
  (-(-1:ℂ)^N*Complex.I) •
    (jacobiRightReflection * jacobiLocalAnalyticPrefactor N b a (1-z))

theorem analyticAt_jacobiRightAnalyticPrefactor_one (a b : ℝ) (N : ℕ) :
    AnalyticAt ℂ (jacobiRightAnalyticPrefactor a b N) 1 := by
  have hA := (analyticAt_jacobiLocalAnalyticPrefactor_zero N b a).comp_of_eq
    (analyticAt_const.sub analyticAt_id) (by norm_num : (1:ℂ)-1=0)
  simpa only [jacobiRightAnalyticPrefactor,Pi.smul_apply,Function.comp_def] using!
    (analyticAt_const (v := (-(-1:ℂ)^N*Complex.I))).smul
      ((analyticAt_const (v := jacobiRightReflection)).mul hA)

private theorem right_reflect_dist (z : ℂ) : dist (1-z) 0 = dist z 1 := by
  simp only [dist_eq_norm,sub_zero,norm_sub_rev]

/-- The literal right prefactor (67) extends holomorphically across the
whole local cut and its endpoint, with determinant one. -/
theorem exists_ball_jacobiRightPrefactor (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧
      AnalyticOnNhd ℂ (jacobiRightAnalyticPrefactor a b N) (Metric.ball 1 δ) ∧
      (∀ z ∈ Metric.ball (1:ℂ) δ, (jacobiRightAnalyticPrefactor a b N z).det=1) ∧
      ∀ z ∈ Metric.ball (1:ℂ) δ, z-1 ∈ Complex.slitPlane →
        jacobiRightAnalyticPrefactor a b N z = jacobiRightPrefactor a b N z := by
  obtain ⟨δL,hδL,hA,hDet,hEq⟩ := exists_ball_jacobiLocalPrefactor hN b a
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp eventually_jacobiLocalCoordinate_slit
  let δ := min δL δC
  have hδ : 0<δ := lt_min hδL hδC
  have hδLle : δ≤δL := min_le_left _ _
  have hδCle : δ≤δC := min_le_right _ _
  have hDist {z : ℂ} (hz : z ∈ Metric.ball 1 δ) : 1-z ∈ Metric.ball (0:ℂ) δL := by
    rw [Metric.mem_ball,right_reflect_dist]
    exact lt_of_lt_of_le hz hδLle
  refine ⟨δ,hδ,?_,?_,?_⟩
  · intro z hz
    have hComp := (hA (1-z) (hDist hz)).comp (analyticAt_const.sub analyticAt_id)
    simpa only [jacobiRightAnalyticPrefactor,Pi.smul_apply,Function.comp_def] using!
      (analyticAt_const (v := (-(-1:ℂ)^N*Complex.I))).smul
        ((analyticAt_const (v := jacobiRightReflection)).mul hComp)
  · intro z hz
    have hs : ((-1:ℂ)^N)^2=1 := by
      rw [←pow_mul,show N*2=2*N by omega,pow_mul]
      norm_num
    rw [jacobiRightAnalyticPrefactor,Matrix.det_smul,Matrix.det_mul,hDet _ (hDist hz)]
    norm_num only [Fintype.card_fin,jacobiRightReflection,det_rhDiagonal,one_mul]
    ring_nf
    simp only [Complex.I_sq]
    norm_num
  · intro z hz hSlit
    have hSlitL : -(1-z) ∈ Complex.slitPlane := by simpa only [neg_sub] using hSlit
    have hSlitDisk : 1-z ∈ jacobiLocalSlitDisk δL := ⟨hDist hz,hSlitL⟩
    have hξ : jacobiRightCoordinate N z ≠ 0 := by
      have hDistC : dist (1-z) 0 < δC := by
        rw [right_reflect_dist]
        exact lt_of_lt_of_le hz hδCle
      exact Complex.slitPlane_ne_zero (hC hDistC N hN hSlitL)
    have hzOuter : z ∈ jacobiOuterDomain := by
      rcases hSlit with h | h
      · exact Or.inr (Or.inr (by simpa using sub_pos.mp h))
      · exact Or.inl (by simpa using h)
    rw [jacobiRightAnalyticPrefactor,hEq _ hSlitDisk]
    exact (jacobiRightPrefactor_reflect a b hN hzOuter hξ).symm

/-- The right local solution with the analytic prefactor on the whole disk. -/
def jacobiRightLocalParametrix (a b : ℝ) (N : ℕ) (z : ℂ) : RHMatrix :=
  jacobiRightAnalyticPrefactor a b N z * jacobiRightBesselModel b (jacobiRightCoordinate N z) *
    rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
      rhDiagonal (jacobiPhi z ^ N)⁻¹ (jacobiPhi z ^ N)

/-- The holomorphic-prefactor construction agrees with literal (66) on its
initial slit neighbourhood. -/
theorem eventually_jacobiRightLocalParametrix_eq (a b : ℝ) {N : ℕ} (hN : 0<N) :
    ∀ᶠ z in 𝓝 (1:ℂ), z-1 ∈ Complex.slitPlane →
      jacobiRightLocalParametrix a b N z = jacobiRightPaperParametrix a b N z := by
  obtain ⟨δ,hδ,_,_,hEq⟩ := exists_ball_jacobiRightPrefactor a b hN
  filter_upwards [Metric.ball_mem_nhds (1:ℂ) hδ] with z hz hSlit
  simp only [jacobiRightLocalParametrix,jacobiRightPaperParametrix,hEq z hz hSlit]

/-- Exact endpoint factorization of the actual finite right solution through
the common zero-time origin factor. Its left factor is genuinely analytic
at one with determinant one, for the full Bessel range b>-1. -/
theorem jacobiRightPaper_origin_factorization (a : ℝ) {b : ℝ} (hb : -1<b)
    {N : ℕ} (hN : 0<N) :
    ∃ H : ℂ → RHMatrix, AnalyticAt ℂ H 1 ∧ (H 1).det=1 ∧
      ∀ᶠ z in 𝓝 (1:ℂ), z-1 ∈ Complex.slitPlane → jacobiRightCoordinate N z ∈ rhDomain →
        jacobiRightPaperParametrix a b N z =
          H z * rhOriginFactor b 0 (jacobiRightCoordinate N z) *
            rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
              rhDiagonal (jacobiPhi z^N)⁻¹ (jacobiPhi z^N) := by
  obtain ⟨A,hA,hDet,hEq⟩ := exists_besselThetaModel_eq_rhLocalTheta hb
  have hC : AnalyticAt ℂ (jacobiRightCoordinate N) 1 :=
    analyticAt_const.mul analyticAt_jacobiConformalPhaseRight
  have hT : Tendsto (jacobiRightCoordinate N) (𝓝 (1:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [jacobiRightCoordinate_one] using hC.continuousAt.tendsto
  have hCB : ∀ᶠ z in 𝓝 (1:ℂ), jacobiRightCoordinate N z ∈ Metric.ball (0:ℂ) 1 :=
    hT.eventually (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)
  have hAComp : AnalyticAt ℂ (fun z => A (jacobiRightCoordinate N z)) 1 := by
    exact (hA 0 (by simp)).comp_of_eq hC (jacobiRightCoordinate_one N)
  let H : ℂ → RHMatrix := fun z => jacobiRightAnalyticPrefactor a b N z *
    rhLower (-jacobiRightBesselShear b) * A (jacobiRightCoordinate N z)
  have hHA : AnalyticAt ℂ H 1 :=
    ((analyticAt_jacobiRightAnalyticPrefactor_one a b N).mul analyticAt_const).mul hAComp
  obtain ⟨δ,hδ,_,hEDet,_⟩ := exists_ball_jacobiRightPrefactor a b hN
  refine ⟨H,hHA,?_,?_⟩
  · simp only [H,Matrix.det_mul,det_rhLower,hEDet 1 (by simpa using hδ),
      jacobiRightCoordinate_one,hDet 0 (by simp),mul_one]
  · filter_upwards [hCB,eventually_jacobiRightLocalParametrix_eq a b hN]
      with z hz hLocal hSlit hzDomain
    rw [←hLocal hSlit,jacobiRightLocalParametrix,jacobiRightBesselModel,
      hEq ⟨hz,slit_of_mem_rhDomain hzDomain⟩]
    simp only [H,rhLocalTheta,mul_assoc]

private theorem right_cpow_positive_mul {r : ℝ} (hr : 0<r) {ξ : ℂ} (hξ : ξ ≠ 0) (c : ℂ) :
    ((r:ℂ)*ξ)^c = (r:ℂ)^c * ξ^c := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hξ),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),Complex.cpow_def_of_ne_zero hξ,
    Complex.log_ofReal_mul hr hξ,add_mul,Complex.exp_add,Complex.ofReal_log hr.le]

private theorem right_quarter_degree {N : ℕ} (hN : 0<N) {z : ℂ} (hξ : jacobiRightCoordinate 1 z ≠ 0) :
    (jacobiRightCoordinate N z)^(1/4:ℂ) = (Real.sqrt (N:ℝ):ℂ) *
      (jacobiRightCoordinate 1 z)^(1/4:ℂ) := by
  have hNreal : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hC : jacobiRightCoordinate N z = (((N:ℝ)^2:ℝ):ℂ)*jacobiRightCoordinate 1 z := by
    simp [jacobiRightCoordinate]
  rw [hC,right_cpow_positive_mul (pow_pos hNreal 2) hξ]
  congr 1
  rw [show (1/4:ℂ)=((1/4:ℝ):ℂ) by norm_num,←Complex.ofReal_cpow (sq_nonneg _)]
  congr 1
  rw [←Real.rpow_natCast,←Real.rpow_mul hNreal.le]
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*(1/4)=1/2 by norm_num,Real.sqrt_eq_rpow]

/-- All finite degrees share one literal prefactor, up to a constant
right diagonal. This makes its local continuation radius independent of N. -/
theorem jacobiRightPrefactor_degree (a b : ℝ) {N : ℕ} (hN : 0<N) {z : ℂ}
    (hξ : jacobiRightCoordinate 1 z ≠ 0) :
    jacobiRightPrefactor a b N z = jacobiRightPrefactor a b 1 z *
      rhDiagonal (Real.sqrt (N:ℝ):ℂ) (Real.sqrt (N:ℝ):ℂ)⁻¹ := by
  rw [jacobiRightPrefactor,right_quarter_degree hN hξ]
  simp only [jacobiRightPrefactor,mul_assoc]
  congr 1
  congr 1
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

private theorem right_regularInner_degree {N : ℕ} (_hN : 0<N) (γ : ℝ) (z : ℂ) :
    jacobiLocalRegularInner N γ z = jacobiLocalRegularInner 1 γ z *
      rhDiagonal (Real.sqrt (N:ℝ):ℂ) (Real.sqrt (N:ℝ):ℂ)⁻¹ := by
  have hR : Real.sqrt (2*(N:ℝ)) = Real.sqrt 2 * Real.sqrt (N:ℝ) := Real.sqrt_mul (by norm_num) _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiLocalRegularInner,rhDiagonal,Matrix.mul_apply,Fin.sum_univ_two,hR]
  all_goals ring

/-- The analytic right prefactor has the same exact degree scaling. -/
theorem jacobiRightAnalyticPrefactor_degree (a b : ℝ) {N : ℕ} (hN : 0<N) (z : ℂ) :
    jacobiRightAnalyticPrefactor a b N z = jacobiRightAnalyticPrefactor a b 1 z *
      rhDiagonal (Real.sqrt (N:ℝ):ℂ) (Real.sqrt (N:ℝ):ℂ)⁻¹ := by
  have hs : ((-1:ℂ)^N)^2=1 := by
    rw [←pow_mul,show N*2=2*N by omega,pow_mul]
    norm_num
  simp only [jacobiRightAnalyticPrefactor,jacobiLocalAnalyticPrefactor,
    right_regularInner_degree hN,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    ←mul_assoc,show (-(-1:ℂ)^N*Complex.I)*(-1:ℂ)^N = -Complex.I by
      calc _ = -Complex.I*((-1:ℂ)^N)^2 := by ring
           _ = -Complex.I := by rw [hs]; ring]
  norm_num only [pow_one,neg_neg,one_mul]
  congr 1
  ring

/-- One common disk supports the exact analytic prefactor continuation for
all positive finite degrees. -/
theorem exists_uniform_ball_jacobiRightPrefactor (a b : ℝ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ N : ℕ, 0<N →
      AnalyticOnNhd ℂ (jacobiRightAnalyticPrefactor a b N) (Metric.ball 1 δ) ∧
      (∀ z ∈ Metric.ball (1:ℂ) δ, (jacobiRightAnalyticPrefactor a b N z).det=1) ∧
      ∀ z ∈ Metric.ball (1:ℂ) δ, z-1 ∈ Complex.slitPlane →
        jacobiRightAnalyticPrefactor a b N z = jacobiRightPrefactor a b N z := by
  obtain ⟨δA,hδA,hA,hDet,hEq⟩ := exists_ball_jacobiRightPrefactor a b (by decide : 0<1)
  obtain ⟨δC,hδC,hC⟩ := Metric.eventually_nhds_iff.mp eventually_jacobiLocalCoordinate_slit
  refine ⟨min δA δC,lt_min hδA hδC,fun N hN => ⟨?_,?_,?_⟩⟩
  · intro z hz
    have hAN : AnalyticAt ℂ (fun w => jacobiRightAnalyticPrefactor a b 1 w *
        rhDiagonal (Real.sqrt (N:ℝ):ℂ) (Real.sqrt (N:ℝ):ℂ)⁻¹) z :=
      (hA z (Metric.ball_subset_ball (min_le_left _ _) hz)).mul analyticAt_const
    convert hAN using 1
    exact funext (jacobiRightAnalyticPrefactor_degree a b hN)
  · intro z hz
    have hR : (Real.sqrt (N:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
    rw [jacobiRightAnalyticPrefactor_degree a b hN,Matrix.det_mul,
      hDet z (Metric.ball_subset_ball (min_le_left _ _) hz),det_rhDiagonal,mul_inv_cancel₀ hR,mul_one]
  · intro z hz hSlit
    have hSlitL : -(1-z) ∈ Complex.slitPlane := by simpa only [neg_sub] using hSlit
    have hDistC : dist (1-z) 0 < δC := by
      rw [right_reflect_dist]
      exact lt_of_lt_of_le hz (min_le_right _ _)
    have hξ : jacobiRightCoordinate 1 z ≠ 0 :=
      Complex.slitPlane_ne_zero (hC hDistC 1 (by decide) hSlitL)
    rw [jacobiRightAnalyticPrefactor_degree a b hN,jacobiRightPrefactor_degree a b hN hξ,
      hEq z (Metric.ball_subset_ball (min_le_left _ _) hz) hSlit]

/-- Uniform O(1/N) circle matching for the actual analytic-prefactor local
solution, with its continuation radius independent of N. -/
theorem exists_jacobiRightLocal_circle_matching (a : ℝ) {b : ℝ} (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r : ℝ, 0<r → r≤δ →
      ∃ N₀ : ℕ, ∃ C>(0:ℝ), ∀ N : ℕ, N₀≤N → ∀ z ∈ jacobiOuterDomain,
        ‖z-1‖=r → jacobiRightCoordinate N z ∈ rhDomain →
          ‖jacobiRightLocalParametrix a b N z * (jacobiOuterParametrix a b z)⁻¹-1‖ ≤ C/(N:ℝ) := by
  obtain ⟨δM,hδM,hδMhalf,hMatch⟩ := exists_jacobiRightPaper_circle_matching a hb
  obtain ⟨δA,hδA,hA⟩ := exists_uniform_ball_jacobiRightPrefactor a b
  refine ⟨min δM (δA/2),by positivity,(min_le_left _ _).trans hδMhalf,fun r hr hrδ => ?_⟩
  obtain ⟨N₀,C,hC,hMatch⟩ := hMatch r hr (hrδ.trans (min_le_left _ _))
  refine ⟨max 1 N₀,C,hC,fun N hN z hz hzr hξ => ?_⟩
  have hNP : 0<N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN)
  have hzBall : z ∈ Metric.ball (1:ℂ) δA := by
    rw [Metric.mem_ball,dist_eq_norm,hzr]
    linarith [hrδ.trans (min_le_right δM (δA/2))]
  have hzRe : 0<z.re := by
    have hBound := (abs_le.mp (Complex.abs_re_le_norm (z-1))).1
    simp only [Complex.sub_re,Complex.one_re] at hBound
    rw [hzr] at hBound
    linarith [hrδ.trans ((min_le_left _ _).trans hδMhalf)]
  have hzSlit : z-1 ∈ Complex.slitPlane := by
    rcases hz with h | h | h
    · exact Or.inr (by simpa using h)
    · exact False.elim (by linarith)
    · exact Or.inl (by simpa using sub_pos.mpr h)
  have hP : jacobiRightLocalParametrix a b N z = jacobiRightPaperParametrix a b N z := by
    simp only [jacobiRightLocalParametrix,jacobiRightPaperParametrix,(hA N hNP).2.2 z hzBall hzSlit]
  rw [hP]
  exact hMatch N ((le_max_right _ _).trans hN) z hz hzr hξ

/-- The literal and analytic-prefactor constructions agree on one common
slit disk for all positive finite degrees. -/
theorem eventually_jacobiRightLocal_eq_paper_uniform (a b : ℝ) :
    ∀ᶠ z in 𝓝 (1:ℂ), ∀ N : ℕ, 0<N → z-1 ∈ Complex.slitPlane →
      jacobiRightLocalParametrix a b N z = jacobiRightPaperParametrix a b N z := by
  obtain ⟨δ,hδ,hA⟩ := exists_uniform_ball_jacobiRightPrefactor a b
  filter_upwards [Metric.ball_mem_nhds (1:ℂ) hδ] with z hz N hN hSlit
  simp only [jacobiRightLocalParametrix,jacobiRightPaperParametrix,(hA N hN).2.2 z hz hSlit]

/-- Actual full interval traces of the local right Bessel solution. -/
theorem eventually_jacobiRightLocal_interval_jump (a : ℝ) {b : ℝ} (hb : -1<b) :
    ∀ᶠ x : ℝ in 𝓝[<] 1, ∀ N : ℕ, 0<N →
      ∃ U L : RHMatrix,
        Tendsto (jacobiRightLocalParametrix a b N)
          (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 U) ∧
        Tendsto (jacobiRightLocalParametrix a b N)
          (𝓝[{z : ℂ | z.im<0}] (x:ℂ)) (𝓝 L) ∧
        U = L * jacobiOuterJump (SymplecticOrthogonal.jacobiWeight a b x : ℂ) := by
  have hAt : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[<] 1) (𝓝 (1:ℂ)) := by
    exact_mod_cast (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_jacobiRightPaper_interval_jump a hb,
    hAt.eventually (eventually_jacobiRightLocal_eq_paper_uniform a b).eventually_nhds]
    with x hJ hEq N hN
  obtain ⟨U,L,hU,hL,hJ⟩ := hJ N hN
  refine ⟨U,L,hU.congr' ?_,hL.congr' ?_,hJ⟩
  · filter_upwards [hEq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hIm
    exact (hz N hN (Or.inr (by simpa using hIm.ne'))).symm
  · filter_upwards [hEq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hIm
    exact (hz N hN (Or.inr (by simpa using hIm.ne))).symm

/-- Actual full pullback-lens traces of the local right Bessel solution. -/
theorem eventually_jacobiRightLocal_lens_jumps (a : ℝ) {b : ℝ} (hb : -1<b) :
    ∀ᶠ z in 𝓝 (1:ℂ), ∀ N : ℕ, 0<N → ∀ j : Fin 3,
      ((j=0 ∧ 0<z.im) ∨ (j=2 ∧ z.im<0)) →
      jacobiRightCoordinate N z ∈ rhRay j →
      ∃ U L : RHMatrix,
        Tendsto (jacobiRightLocalParametrix a b N) (𝓝[jacobiRightSide N j z true] z) (𝓝 U) ∧
        Tendsto (jacobiRightLocalParametrix a b N) (𝓝[jacobiRightSide N j z false] z) (𝓝 L) ∧
        U = L * rhLower ((jacobiRightAnalyticWeight a b z)⁻¹ * ((jacobiPhi z)^N)⁻¹^2) := by
  filter_upwards [eventually_jacobiRightPaper_lens_jumps a hb,
    (eventually_jacobiRightLocal_eq_paper_uniform a b).eventually_nhds]
    with z hJ hEq N hN j hj hRay
  have hzIm : z.im ≠ 0 := hj.elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hImNear : ∀ᶠ w : ℂ in 𝓝 z, w.im ≠ 0 :=
    Complex.continuous_im.continuousAt.eventually_ne hzIm
  have hEqNear : jacobiRightPaperParametrix a b N =ᶠ[𝓝 z] jacobiRightLocalParametrix a b N := by
    filter_upwards [hEq,hImNear] with w hw hIm
    exact (hw N hN (Or.inr (by simpa using hIm))).symm
  obtain ⟨U,L,hU,hL,hJ⟩ := hJ N hN j hj hRay
  exact ⟨U,L,hU.congr' (hEqNear.filter_mono nhdsWithin_le_nhds),
    hL.congr' (hEqNear.filter_mono nhdsWithin_le_nhds),hJ⟩

/-- Holomorphy of the actual local solution on its initial cut domain,
uniformly in the finite degree. -/
theorem eventually_analyticAt_jacobiRightLocal (a : ℝ) {b : ℝ} (hb : -1<b) :
    ∀ᶠ z in 𝓝 (1:ℂ), ∀ N : ℕ, 0<N → (z.im ≠ 0 ∨ 1<z.re) →
      jacobiRightCoordinate N z ∈ rhDomain → AnalyticAt ℂ (jacobiRightLocalParametrix a b N) z := by
  obtain ⟨δ,hδ,hA⟩ := exists_uniform_ball_jacobiRightPrefactor a b
  filter_upwards [Metric.ball_mem_nhds (1:ℂ) hδ,
    analyticAt_jacobiConformalPhaseRight.eventually_analyticAt] with z hz hPhase N hN hSide hξ
  have h₀ : z ∈ Complex.slitPlane := hSide.elim Or.inr (fun h => Or.inl (lt_trans zero_lt_one h))
  have h₁ : z-1 ∈ Complex.slitPlane := by
    rcases hSide with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl (by simpa using sub_pos.mpr h)
  have hW := analyticAt_jacobiRightSzegoRoot a b h₀ h₁
  have hW₀ := jacobiRightSzegoRoot_ne_zero a b (Complex.slitPlane_ne_zero h₀)
    (by simpa only [sub_ne_zero] using Complex.slitPlane_ne_zero h₁)
  have hC : AnalyticAt ℂ (jacobiRightCoordinate N) z := analyticAt_const.mul hPhase
  have hP := (analyticAt_jacobiPhi hSide).pow N
  exact ((((hA N hN).1 z hz).mul ((analyticOnNhd_jacobiRightBesselModel hb _ hξ).comp hC)).mul
    (analyticAt_rhDiagonal_comp (hW.inv hW₀) hW)).mul
      (analyticAt_rhDiagonal_comp (hP.inv (pow_ne_zero N (jacobiPhi_ne_zero z))) hP)

/-- Exact origin factorization on the entire off-ray local domain; no
cut-side assumption or endpoint-growth assertion is supplied. -/
theorem jacobiRightLocal_origin_factorization (a : ℝ) {b : ℝ} (hb : -1<b) {N : ℕ} (hN : 0<N) :
    ∃ H : ℂ → RHMatrix, AnalyticAt ℂ H 1 ∧ (H 1).det=1 ∧
      ∀ᶠ z in 𝓝 (1:ℂ), jacobiRightCoordinate N z ∈ rhDomain →
        jacobiRightLocalParametrix a b N z =
          H z * rhOriginFactor b 0 (jacobiRightCoordinate N z) *
            rhDiagonal (jacobiRightSzegoRoot a b z)⁻¹ (jacobiRightSzegoRoot a b z) *
              rhDiagonal (jacobiPhi z^N)⁻¹ (jacobiPhi z^N) := by
  obtain ⟨A,hA,hDet,hEq⟩ := exists_besselThetaModel_eq_rhLocalTheta hb
  have hC : AnalyticAt ℂ (jacobiRightCoordinate N) 1 :=
    analyticAt_const.mul analyticAt_jacobiConformalPhaseRight
  have hT : Tendsto (jacobiRightCoordinate N) (𝓝 (1:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [jacobiRightCoordinate_one] using hC.continuousAt.tendsto
  have hCB := hT.eventually (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)
  have hAComp : AnalyticAt ℂ (fun z => A (jacobiRightCoordinate N z)) 1 :=
    (hA 0 (by simp)).comp_of_eq hC (jacobiRightCoordinate_one N)
  let H : ℂ → RHMatrix := fun z => jacobiRightAnalyticPrefactor a b N z *
    rhLower (-jacobiRightBesselShear b) * A (jacobiRightCoordinate N z)
  have hHA : AnalyticAt ℂ H 1 :=
    ((analyticAt_jacobiRightAnalyticPrefactor_one a b N).mul analyticAt_const).mul hAComp
  obtain ⟨δ,hδ,_,hEDet,_⟩ := exists_ball_jacobiRightPrefactor a b hN
  refine ⟨H,hHA,?_,?_⟩
  · simp only [H,Matrix.det_mul,det_rhLower,hEDet 1 (by simpa using hδ),
      jacobiRightCoordinate_one,hDet 0 (by simp),mul_one]
  · filter_upwards [hCB] with z hz hzDomain
    rw [jacobiRightLocalParametrix,jacobiRightBesselModel,hEq ⟨hz,slit_of_mem_rhDomain hzDomain⟩]
    simp only [H,rhLocalTheta,mul_assoc]

/-- Determinant one of the actual local solution throughout its off-ray
slit domain, with one common neighbourhood for every finite degree. -/
theorem eventually_det_jacobiRightLocal (a : ℝ) {b : ℝ} (hb : -1<b) :
    ∀ᶠ z in 𝓝 (1:ℂ), ∀ N : ℕ, 0<N → z ∈ jacobiOuterDomain →
      jacobiRightCoordinate N z ≠ 0 → (jacobiRightLocalParametrix a b N z).det=1 := by
  obtain ⟨δ,hδ,hA⟩ := exists_uniform_ball_jacobiRightPrefactor a b
  filter_upwards [Metric.ball_mem_nhds (1:ℂ) hδ] with z hz N hN hzOuter hξ
  have hW := jacobiRightSzegoRoot_ne_zero a b (jacobiOuterDomain_ne_zero hzOuter) (jacobiOuterDomain_ne_one hzOuter)
  have hP := pow_ne_zero N (jacobiPhi_ne_zero z)
  simp only [jacobiRightLocalParametrix,Matrix.det_mul,(hA N hN).2.1 z hz,
    det_jacobiRightBesselModel hb hξ,det_rhDiagonal,inv_mul_cancel₀ hW,inv_mul_cancel₀ hP,mul_one]

/-- The explicit inverse conformal map at the right endpoint. -/
def jacobiRightPhaseInverse (ξ : ℂ) : ℂ := 1-jacobiPhaseInverse ξ

theorem analyticAt_jacobiRightPhaseInverse (ξ : ℂ) : AnalyticAt ℂ jacobiRightPhaseInverse ξ :=
  analyticAt_const.sub (analyticAt_jacobiPhaseInverse ξ)

@[simp] theorem jacobiRightPhaseInverse_zero : jacobiRightPhaseInverse 0=1 := by
  simp [jacobiRightPhaseInverse]

theorem hasDerivAt_jacobiRightPhaseInverse_zero : HasDerivAt jacobiRightPhaseInverse (1/4) 0 := by
  convert hasDerivAt_jacobiPhaseInverse_zero.const_sub (1:ℂ) using 1 <;> norm_num
  rfl

/-- Exact right conformal coordinate on its analytic inverse germ. -/
theorem jacobiRightPhaseInverse_conformal :
    ∀ᶠ ξ in 𝓝 (0:ℂ), jacobiConformalPhaseRight (jacobiRightPhaseInverse ξ)=ξ := by
  have hInv := (analyticAt_jacobiPhaseInverse 0).hasStrictDerivAt.eventually_left_inverse
    jacobiPhaseInverse_deriv_ne
  filter_upwards [hInv] with ξ hξ
  simpa only [jacobiConformalPhaseRight,jacobiRightPhaseInverse,sub_sub_cancel,
    jacobiConformalPhase,jacobiPhaseInverse_zero] using hξ

/-- The model's two lens rays pull back to concrete analytic arcs at one. -/
def jacobiRightLensArc (N : ℕ) (j : Fin 3) (r : ℂ) : ℂ :=
  jacobiRightPhaseInverse (r*rhRayDir j/(N:ℂ)^2)

theorem analyticAt_jacobiRightLensArc (N : ℕ) (j : Fin 3) (r : ℂ) :
    AnalyticAt ℂ (jacobiRightLensArc N j) r :=
  (analyticAt_jacobiRightPhaseInverse _).comp ((analyticAt_id.mul analyticAt_const).div_const)

@[simp] theorem jacobiRightLensArc_zero (N : ℕ) (j : Fin 3) : jacobiRightLensArc N j 0=1 := by
  simp [jacobiRightLensArc]

/-- The explicit arcs have the exact model argument, rather than an
asymptotic approximation of that argument. -/
theorem jacobiRightCoordinate_lensArc {N : ℕ} (hN : 0<N) (j : Fin 3) :
    ∀ᶠ r in 𝓝 (0:ℂ), jacobiRightCoordinate N (jacobiRightLensArc N j r)=r*rhRayDir j := by
  have hN₀ : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  have hT : Tendsto (fun r : ℂ => r*rhRayDir j/(N:ℂ)^2) (𝓝 0) (𝓝 0) := by
    have hC : Continuous (fun r : ℂ => r*rhRayDir j/(N:ℂ)^2) := by fun_prop
    simpa using hC.tendsto 0
  filter_upwards [hT.eventually jacobiRightPhaseInverse_conformal] with r hr
  rw [jacobiRightCoordinate,jacobiRightLensArc,hr]
  field_simp

end PainleveOrthogonalSymplectic
