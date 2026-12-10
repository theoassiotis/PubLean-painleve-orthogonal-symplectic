module

public import PainleveOrthogonalSymplectic.JacobiLocalParametrix
import all PainleveOrthogonalSymplectic.JacobiRightBesselParametrix
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The analytic part of the left matching disk can be chosen once for all
positive ranks. Scaling the branch by `N²` only produces constant factors. -/

open Set Filter Complex
open scoped Matrix Matrix.Norms.Operator Topology

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

open private right_cpow_positive_mul right_regularInner_degree
  from PainleveOrthogonalSymplectic.JacobiRightBesselParametrix

private theorem jacobiLocalCoordinate_cpow_rank {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz : jacobiLocalCoordinate 1 z ≠ 0) (c : ℂ) :
    jacobiLocalCoordinate N z ^ c = (((N : ℝ)^2 : ℝ) : ℂ)^c * jacobiLocalCoordinate 1 z ^ c := by
  have hC : jacobiLocalCoordinate N z = (((N : ℝ)^2 : ℝ) : ℂ) * jacobiLocalCoordinate 1 z := by
    simp [jacobiLocalCoordinate]
  rw [hC, right_cpow_positive_mul (pow_pos (Nat.cast_pos.mpr hN) 2) hz]

private theorem jacobiLocalCoordinate_quarter_rank {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz : jacobiLocalCoordinate 1 z ≠ 0) :
    jacobiLocalCoordinate N z ^ (1/4 : ℂ) =
      (Real.sqrt (N : ℝ) : ℂ) * jacobiLocalCoordinate 1 z ^ (1/4 : ℂ) := by
  rw [jacobiLocalCoordinate_cpow_rank hN hz]
  congr 1
  rw [show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (sq_nonneg _)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num only [Nat.cast_ofNat, show (2 : ℝ)*(1/4) = 1/2 by norm_num, Real.sqrt_eq_rpow]

private theorem jacobiLocalCoordinate_half_rank {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz : jacobiLocalCoordinate 1 z ≠ 0) :
    jacobiLocalCoordinate N z ^ (1/2 : ℂ) = (N : ℂ) * jacobiLocalCoordinate 1 z ^ (1/2 : ℂ) := by
  rw [jacobiLocalCoordinate_cpow_rank hN hz]
  congr 1
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (sq_nonneg _),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg N)]
  norm_cast

private def jacobiLeftRankDiagonal (N : ℕ) : RHMatrix :=
  rhDiagonal (Real.sqrt (N : ℝ) : ℂ) (Real.sqrt (N : ℝ) : ℂ)⁻¹

private theorem det_jacobiLeftRankDiagonal {N : ℕ} (hN : 0 < N) :
    (jacobiLeftRankDiagonal N).det = 1 := by
  rw [jacobiLeftRankDiagonal, det_rhDiagonal, mul_inv_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'

private theorem jacobiLocalAnalyticPrefactor_rank {N : ℕ} (hN : 0 < N) (a b : ℝ) (z : ℂ) :
    jacobiLocalAnalyticPrefactor N a b z =
      (-(-1 : ℂ)^N) • (jacobiLocalAnalyticPrefactor 1 a b z * jacobiLeftRankDiagonal N) := by
  unfold jacobiLocalAnalyticPrefactor
  rw [right_regularInner_degree hN]
  simp [jacobiLeftRankDiagonal, Matrix.smul_mul, Matrix.mul_smul, mul_assoc, smul_smul]

private theorem jacobiLocalMatchingDiagonal_rank (N : ℕ) (W : ℂ) :
    jacobiLocalMatchingDiagonal N W = (-(-1 : ℂ)^N) • jacobiLocalMatchingDiagonal 1 W := by
  have hp : ((-1 : ℂ)^N)⁻¹ = (-1 : ℂ)^N := by rw [← inv_pow, inv_neg, inv_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiLocalMatchingDiagonal, rhDiagonal, hp] <;> ring

private theorem jacobiLocalPrincipalPrefactor_rank
    {N : ℕ} (hN : 0 < N) (a b : ℝ) {z : ℂ} (hz : jacobiLocalCoordinate 1 z ≠ 0) :
    jacobiLocalPrincipalPrefactor N a b z =
      (-(-1 : ℂ)^N) • (jacobiLocalPrincipalPrefactor 1 a b z * jacobiLeftRankDiagonal N) := by
  let q := jacobiLocalCoordinate 1 z ^ (1/4 : ℂ)
  let c := (Real.sqrt (N : ℝ) : ℂ)
  have hD : rhDiagonal (c*q) (c*q)⁻¹ = rhDiagonal q q⁻¹ * jacobiLeftRankDiagonal N := by
    rw [jacobiLeftRankDiagonal, rhDiagonal_mul_diagonal]
    congr 1 <;> simp [c, mul_comm]
  unfold jacobiLocalPrincipalPrefactor
  rw [jacobiLocalMatchingDiagonal_rank N, jacobiLocalCoordinate_quarter_rank hN hz, hD]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  rfl

/-- One determinant-one analytic prefactor disk and one square-root
branch work simultaneously for every positive Jacobi rank. -/
theorem exists_uniform_ball_jacobiLeftPrefactor (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ N : ℕ, 0 < N →
      AnalyticOnNhd ℂ (jacobiLocalAnalyticPrefactor N a b) (Metric.ball 0 δ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) δ, (jacobiLocalAnalyticPrefactor N a b z).det = 1) ∧
      ∀ z ∈ jacobiLocalSlitDisk δ,
        jacobiLocalAnalyticPrefactor N a b z = jacobiLocalPrincipalPrefactor N a b z ∧
        jacobiLocalLogRoot N z = jacobiLocalCoordinate N z ^ (1/2 : ℂ) := by
  obtain ⟨d₁, hd₁, hA, hDet, hEq⟩ := exists_ball_jacobiLocalPrefactor (by decide : 0 < 1) a b
  obtain ⟨d₂, hd₂, hRoot⟩ := exists_ball_jacobiLocalLogRoot_principal (by decide : 0 < 1)
  obtain ⟨d₃, hd₃, hSlit⟩ := Metric.eventually_nhds_iff.mp eventually_jacobiLocalCoordinate_slit
  let δ := min d₁ (min d₂ (min d₃ (1/2)))
  have hδ : 0 < δ := lt_min hd₁ (lt_min hd₂ (lt_min hd₃ (by norm_num)))
  have hδ₁ : δ ≤ d₁ := min_le_left _ _
  have hδ₂ : δ ≤ d₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ d₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨δ, hδ, (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
    fun N hN => ⟨?_, ?_, ?_⟩⟩
  · intro z hz
    have ha := (analyticAt_const (v := (-(-1 : ℂ)^N))).smul
      ((hA z (Metric.ball_subset_ball hδ₁ hz)).mul
        (analyticAt_const (v := jacobiLeftRankDiagonal N)))
    convert ha using 1
    exact funext (jacobiLocalAnalyticPrefactor_rank hN a b)
  · intro z hz
    have hp : (-(-1 : ℂ)^N)^2 = 1 := by
      rw [neg_sq, ← pow_mul, mul_comm N 2, pow_mul]
      norm_num
    rw [jacobiLocalAnalyticPrefactor_rank hN, Matrix.det_smul, Fintype.card_fin, hp,
      Matrix.det_mul, hDet z (Metric.ball_subset_ball hδ₁ hz), det_jacobiLeftRankDiagonal hN]
    simp
  · intro z hz
    have hξ := Complex.slitPlane_ne_zero (hSlit (Metric.ball_subset_ball hδ₃ hz.1)
      1 (by decide) hz.2)
    refine ⟨?_, ?_⟩
    · rw [jacobiLocalAnalyticPrefactor_rank hN, jacobiLocalPrincipalPrefactor_rank hN a b hξ,
        hEq z ⟨Metric.ball_subset_ball hδ₁ hz.1, hz.2⟩]
    · rw [jacobiLocalCoordinate_half_rank hN hξ, ← hRoot z ⟨Metric.ball_subset_ball hδ₂ hz.1, hz.2⟩]
      simp [jacobiLocalLogRoot]

/-- The actual finite left matching relation (103) holds on a fixed disk
at every positive rank. This disk can therefore be used for the estimates
on the fixed matching circle. -/
theorem exists_uniform_ball_jacobiLeftMatching (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, 0 < N → ∀ (Ψ : ℝ → ℂ → RHMatrix) (x : ℝ),
        ∀ z ∈ jacobiLocalSlitDisk δ,
      jacobiLocalParametrix N a b (Ψ x) z * (jacobiOuterParametrix a b z)⁻¹ =
        jacobiLeftMatchingJump N a b Ψ x z := by
  obtain ⟨δ, hδ, hδ₁, h⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  refine ⟨δ, hδ, fun N hN Ψ x z hz => ?_⟩
  obtain ⟨_, hEd, hData⟩ := h N hN
  have hz₀ : z ≠ 0 := fun he => Complex.zero_notMem_slitPlane (by simpa [he] using hz.2)
  have hnorm : ‖z‖ < 1/2 := lt_of_lt_of_le
    (by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz.1) hδ₁
  have hz₁ : z ≠ 1 := by intro he; subst z; norm_num at hnorm
  have hdom : z ∈ jacobiOuterDomain := by
    rcases hz.2 with hp | hp
    · exact Or.inr (Or.inl (by simpa only [Complex.neg_re] using neg_pos.mp hp))
    · exact Or.inl (by simpa only [Complex.neg_im] using neg_ne_zero.mp hp)
  exact jacobiLocalParametrix_matching_of_branches N a b (Ψ x) hz₀ hz₁ hdom
    (hData z hz).1 (hEd z hz.1) (hData z hz).2

end PainleveOrthogonalSymplectic
