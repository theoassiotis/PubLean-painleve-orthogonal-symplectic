module

public import PainleveOrthogonalSymplectic.RHMatchingDifferentiatedNeumann
public import PainleveOrthogonalSymplectic.RHModelRealSymmetry
import all PainleveOrthogonalSymplectic.RHMatchingDifferentiatedNeumann
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The two scalar variables and coefficient projection in the higher
small-time expansion of the model sigma. -/

open Filter MeasureTheory Set
open scoped Classical Matrix Matrix.Norms.Operator Topology

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

open private abs_log_le_inv_of_le_one from PainleveOrthogonalSymplectic.RHMatchingDifferentiatedNeumann

/-- The fractional or logarithmic variable has degree one in the finite
Neumann expansion. -/
def sigmaExpansionVariable (a x : ℝ) : ℝ :=
  x ^ (a + 1) * if isNonnegativeInteger a then Real.log x else 1

private theorem abs_sigmaExpansionVariable (a : ℝ) {x : ℝ} (hx : 0 < x) :
    |sigmaExpansionVariable a x| = x ^ (a+1) *
      (if isNonnegativeInteger a then |Real.log x| else 1) := by
  unfold sigmaExpansionVariable
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
  split_ifs <;> simp

private theorem abs_sigmaExpansionVariable_integer_le {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) : |sigmaExpansionVariable m x| ≤ x := by
  have hnat : isNonnegativeInteger (m : ℝ) := ⟨m, rfl⟩
  rw [abs_sigmaExpansionVariable _ hx, ite_eq_left hnat]
  calc
    _ ≤ x ^ ((m : ℝ)+1) * x⁻¹ :=
      mul_le_mul_of_nonneg_left (abs_log_le_inv_of_le_one hx hx₁) (Real.rpow_nonneg hx.le _)
    _ = x ^ (m : ℝ) := by
      rw [Real.rpow_add hx, Real.rpow_one, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
    _ ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by exact_mod_cast hm)
    _ = x := Real.rpow_one x

theorem sigmaExpansionVariable_radius_le_one {a x : ℝ} (ha : -1 < a)
    (hx : 0 < x) (hx₁ : x ≤ 1) :
    max |x| |sigmaExpansionVariable a x| ≤ 1 := by
  rw [abs_of_pos hx, max_le_iff]
  refine ⟨hx₁, ?_⟩
  by_cases hnat : isNonnegativeInteger a
  · obtain ⟨m,rfl⟩ := hnat
    by_cases hm : m = 0
    · subst m
      have hzero : isNonnegativeInteger 0 := ⟨0, by norm_num⟩
      rw [Nat.cast_zero, abs_sigmaExpansionVariable _ hx, ite_eq_left hzero, zero_add, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left (abs_log_le_inv_of_le_one hx hx₁) hx.le).trans_eq
        (mul_inv_cancel₀ hx.ne')
    · exact (abs_sigmaExpansionVariable_integer_le (Nat.pos_of_ne_zero hm) hx hx₁).trans hx₁
  · rw [abs_sigmaExpansionVariable _ hx, ite_eq_right hnat, mul_one]
    exact Real.rpow_le_one hx.le hx₁ (by linarith)

theorem sigmaExpansionVariable_radius_pow_le_error {a x : ℝ}
    (hx : 0 < x) (hx₁ : x ≤ 1) (M : ℕ) :
    max |x| |sigmaExpansionVariable a x| ^ (M+2) ≤ sigmaExpansionError a M x := by
  rw [abs_of_pos hx]
  by_cases hnat : isNonnegativeInteger a
  · obtain ⟨m,rfl⟩ := hnat
    by_cases hm : m = 0
    · subst m
      have hzero : isNonnegativeInteger 0 := ⟨0, by norm_num⟩
      rw [Nat.cast_zero, abs_sigmaExpansionVariable _ hx, ite_eq_left hzero, zero_add, Real.rpow_one,
        sigmaExpansionError, ite_eq_left hzero, zero_add]
      change _ ≤ max (|Real.log x| ^ (M+2) * x ^ ((M:ℝ)+2)) (x ^ (M+2))
      rw [show (M:ℝ)+2 = ((M+2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      rcases le_total x (x * |Real.log x|) with h | h
      · rw [max_eq_right h, mul_pow, mul_comm]
        exact le_max_left _ _
      · rw [max_eq_left h]
        exact le_max_right _ _
    · rw [max_eq_left (abs_sigmaExpansionVariable_integer_le (Nat.pos_of_ne_zero hm) hx hx₁),
        sigmaExpansionError, ite_eq_left ⟨m,rfl⟩]
      exact le_max_right _ _
  · rw [abs_sigmaExpansionVariable _ hx, ite_eq_right hnat, mul_one, sigmaExpansionError, ite_eq_right hnat]
    rcases le_total x (x ^ (a+1)) with h | h
    · rw [max_eq_right h, ← Real.rpow_natCast (x ^ (a+1)), ← Real.rpow_mul hx.le]
      push_cast
      exact le_max_left _ _
    · rw [max_eq_left h]
      exact le_max_right _ _

theorem matchingRate_le_sigmaExpansionVariable_radius (a : ℝ) {x : ℝ} (hx : 0 < x) :
    matchingRate a x ≤ 2 * max |x| |sigmaExpansionVariable a x| := by
  simpa only [abs_of_pos hx, abs_sigmaExpansionVariable a hx, mul_ite, mul_one] using
    matchingRate_le_paper a hx

private theorem sigmaExpansionVariable_monomial (a : ℝ) {x : ℝ} (hx : 0 < x)
    {k l : ℕ} (hl : l ≤ k) :
    x ^ (k-l) * sigmaExpansionVariable a x ^ l =
      (if isNonnegativeInteger a then Real.log x ^ l else 1) *
        Real.rpow x ((k:ℝ) + l*a) := by
  unfold sigmaExpansionVariable
  rw [mul_pow, ← mul_assoc]
  have hr : x ^ (k-l) * (x ^ (a+1)) ^ l = x ^ ((k:ℝ) + l*a) := by
    rw [← Real.rpow_natCast (x ^ (a+1)), ← Real.rpow_mul hx.le,
      ← Real.rpow_natCast x (k-l), ← Real.rpow_add hx]
    rw [Nat.cast_sub hl, show ((k:ℝ)-l)+(a+1)*l = k+l*a by ring]
  rw [hr]
  split_ifs <;> simp [mul_comm]

/-- The real linear part of (53) as a map on the normalized coefficient. -/
def rhSigmaProjectionCLM : RHMatrix →L[ℝ] ℝ :=
  (1/2 : ℝ) • Complex.imCLM.comp ((rhEntryCLM 0 1).restrictScalars ℝ)

theorem rhSigmaProjectionCLM_apply (Q : RHMatrix) :
    rhSigmaProjectionCLM Q = (Q 0 1).im / 2 := by
  change (1/2 : ℝ) * (Q 0 1).im = _
  ring

theorem abs_rhSigmaProjectionCLM_le (Q : RHMatrix) :
    |rhSigmaProjectionCLM Q| ≤ ‖Q‖ := by
  rw [rhSigmaProjectionCLM_apply, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans
    ((Complex.abs_im_le_norm _).trans (norm_rhEntry_le Q 0 1))

theorem rhModelSigmaValue_eq_projection_sub_zero (a x : ℝ) (C : RHMatrix) :
    rhModelSigmaValue a x C =
      rhSigmaProjectionCLM (C - besselZeroFirstCoefficient a) - x := by
  have h := congrArg Complex.re (rhModelV_besselZeroFirstCoefficient a)
  simp only [rhModelV, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.ofReal_re] at h
  rw [rhSigmaProjectionCLM_apply]
  simp only [rhModelSigmaValue, rhModelV, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, Matrix.sub_apply, Complex.sub_im, neg_neg]
  linarith

private theorem range_succ_eq_insert_Icc (n : ℕ) :
    Finset.range (n+1) = insert 0 (Finset.Icc 1 n) := by
  ext k
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

private theorem sum_triangular_swap (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 k, f k l) =
      ∑ l ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc l n, f k l := by
  calc
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n, if l ≤ k then f k l else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.sum_filter]
      congr 1
      ext l
      simp only [Finset.mem_Icc, Finset.mem_filter] at *
      omega
    _ = ∑ l ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, if l ≤ k then f k l else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter] at *
      omega

theorem sigmaExpansion_eq_projected_gradedPolynomial {a x : ℝ} (hx : 0 < x)
    (T : ℕ → ℕ → RHMatrix) (hT : T 0 0 = 0) (M : ℕ) :
    sigmaExpansion a
      (fun k => rhSigmaProjectionCLM (T k 0) - if k = 1 then 1 else 0)
      (fun k l => rhSigmaProjectionCLM (T k l)) M x =
    rhSigmaProjectionCLM
      (∑ k ∈ Finset.range (M+1+1), ∑ l ∈ Finset.range (k+1),
        (x^(k-l)*sigmaExpansionVariable a x^l) • T k l) - x := by
  let L := rhSigmaProjectionCLM
  change _ = L _ - _
  rw [map_sum, range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
  have h0 : L (∑ l ∈ Finset.range (0+1), (x^(0-l)*sigmaExpansionVariable a x^l) • T 0 l) = 0 := by
    simp [hT]
  rw [h0, zero_add]
  unfold sigmaExpansion
  change (∑ k ∈ Finset.Icc 1 (M+1), (L (T k 0)-(if k=1 then 1 else 0))*x^k) + _ = _
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hSingle : (∑ k ∈ Finset.Icc 1 (M+1), (if k=1 then (1:ℝ) else 0)*x^k) = x := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k hk hk'
      simp [hk']
    · intro h
      exact (h (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim
  rw [hSingle]
  have hsum : (∑ k ∈ Finset.Icc 1 (M+1),
      L (∑ l ∈ Finset.range (k+1), (x^(k-l)*sigmaExpansionVariable a x^l) • T k l)) =
      (∑ k ∈ Finset.Icc 1 (M+1), L (T k 0)*x^k) +
      ∑ k ∈ Finset.Icc 1 (M+1), ∑ l ∈ Finset.Icc 1 k,
        L (T k l) * (if isNonnegativeInteger a then Real.log x ^ l else 1) *
          Real.rpow x ((k:ℝ)+l*a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_sum, range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
    congr 1
    · simp [mul_comm]
    · apply Finset.sum_congr rfl
      intro l hl
      rw [map_smul, smul_eq_mul, sigmaExpansionVariable_monomial a hx (Finset.mem_Icc.mp hl).2]
      ring
  rw [hsum, sum_triangular_swap]
  abel



 
theorem exists_sigmaExpansion_of_graded_matching_polynomial
    {T a R δ : ℝ} [Fact (0 < T)] {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) (hAdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1)
    (hAMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (Metric.ball 0 1 ∩ Complex.slitPlane))
    (Δ : ℝ → MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j)
    {σ : ℝ → ℝ} (hσ : IsModelSigma a σ)
    (b : ℕ → ℕ → RHMatrix) (h0 : b 0 0 = 0)
    (hPoly : ∀ M : ℕ, ∃ K ≥ (0:ℝ), ∀ x ∈ Ioc 0 δ,
      ‖matrixCircleTruncatedTimeCoefficient R (Δ x) M -
        ∑ k ∈ Finset.range (M+1+1), ∑ l ∈ Finset.range (k+1),
          (x^(k-l)*sigmaExpansionVariable a x^l) • b k l‖ ≤
        K * max |x| |sigmaExpansionVariable a x| ^ (M+2)) :
    ∃ ε ∈ Ioo (0:ℝ) 1, ∃ c d, ∀ M : ℕ, ∃ K > (0:ℝ), ∀ x ∈ Ioc 0 ε,
      |σ x - sigmaExpansion a c d M x| ≤ K * sigmaExpansionError a M x := by
  obtain ⟨B,hB,hNear⟩ := exists_norm_localThetaCircleError (T := T) ha hR hR₁ hA hAdet
  have hRate := (tendsto_matchingRate_zero ha).const_mul (2 * B)
  have hLt := hRate.eventually (Iio_mem_nhds (show (2 * B) * 0 < (1 / 2 : ℝ) by norm_num))
  have hEv : ∀ᶠ x in 𝓝[>] (0:ℝ),
      2 * ‖Δ x‖ ≤ 1/2 ∧ 2 * ‖Δ x‖ ≤ (4*B)*max |x| |sigmaExpansionVariable a x| := by
    filter_upwards [self_mem_nhdsWithin,hNear,hLt] with x hx hN hL
    have hx' : 0 < x := hx
    obtain ⟨D,hD,hNorm,_,_⟩ := hN
    have hEq : Δ x = D := by
      funext i j
      apply Lp.ext
      exact (hRep x hx' i j).trans (((hD i j).trans
        (relativeCircleJump_ae_eq_rhMatchingExtension_entry ha hx'.le hR hR₁ hA i j)).symm)
    have hBound : 2 * ‖Δ x‖ ≤ (2*B) * matchingRate a x := by
      rw [hEq]
      exact (mul_le_mul_of_nonneg_left hNorm (by norm_num)).trans_eq (by ring)
    exact ⟨hBound.trans hL.le, hBound.trans <|
      (mul_le_mul_of_nonneg_left (matchingRate_le_sigmaExpansionVariable_radius a hx') (by positivity)).trans_eq
        (by ring)⟩
  obtain ⟨η,hη,hBounds⟩ := (nhdsGT_basis_Ioc (0:ℝ)).mem_iff.mp hEv
  let ε := min η δ
  have hεδ : ε ≤ δ := min_le_right _ _
  have hεη : ε ≤ η := min_le_left _ _
  let L := rhSigmaProjectionCLM
  refine ⟨ε,⟨lt_min hη hδ.1,hεδ.trans_lt hδ.2⟩,
    fun k => L (b k 0) - if k=1 then 1 else 0,
    fun k l => L (b k l),fun M => ?_⟩
  obtain ⟨K,hK,hMP⟩ := hPoly M
  let D := 4 * |R| * ‖matrixCircleIdentity (Fin 2) T‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D*(4*B)^(M+2)+K+1, by positivity,fun x hx => ?_⟩
  have hδx : x ∈ Ioc 0 δ := ⟨hx.1,hx.2.trans hεδ⟩
  have ⟨hSmall,hNorm⟩ := hBounds ⟨hx.1,hx.2.trans hεη⟩
  obtain ⟨Ψ,hΨ⟩ := exists_modelRH_of_matching_defect ha hR hR₁ hA hAdet hAMatch Δ hRep x hx.1
  obtain ⟨Φ,C,hΦ,hC⟩ := hσ x hx.1
  have hCeq := hΦ.coefficient_unique hΨ
  have hScalar : σ x = L (matrixCircleTimeCoefficient R (Δ x)) - x := by
    have h := Complex.ofReal_injective (hC.trans hΦ.sigmaValue_eq.symm)
    rw [h,hCeq,rhModelSigmaValue_eq_projection_sub_zero,add_sub_cancel_right]
  let P : RHMatrix := ∑ k ∈ Finset.range (M+1+1), ∑ l ∈ Finset.range (k+1),
    (x^(k-l)*sigmaExpansionVariable a x^l) • b k l
  rw [hScalar,sigmaExpansion_eq_projected_gradedPolynomial hx.1 b h0]
  change |L (matrixCircleTimeCoefficient R (Δ x)) - x - (L P - x)| ≤ _
  rw [sub_sub_sub_cancel_right, ← map_sub]
  let ρ := max |x| |sigmaExpansionVariable a x|
  have hρ : 0 ≤ ρ := (abs_nonneg x).trans (le_max_left _ _)
  have hTail : ‖matrixCircleTimeCoefficient R (Δ x) -
      matrixCircleTruncatedTimeCoefficient R (Δ x) M‖ ≤ D * ((4*B)*ρ)^(M+2) := by
    refine (norm_matrixCircleTimeCoefficient_sub_truncation_le R (Δ x) M hSmall).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNorm _) hD
  have hErr := sigmaExpansionVariable_radius_pow_le_error (a := a) hx.1 (hδx.2.trans hδ.2.le) M
  calc
    _ ≤ ‖matrixCircleTimeCoefficient R (Δ x) - P‖ := abs_rhSigmaProjectionCLM_le _
    _ ≤ ‖matrixCircleTimeCoefficient R (Δ x) - matrixCircleTruncatedTimeCoefficient R (Δ x) M‖ +
        ‖matrixCircleTruncatedTimeCoefficient R (Δ x) M-P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ D*((4*B)*ρ)^(M+2)+K*ρ^(M+2) := add_le_add hTail (hMP x hδx)
    _ = (D*(4*B)^(M+2)+K)*ρ^(M+2) := by rw [mul_pow]; ring
    _ ≤ (D*(4*B)^(M+2)+K)*sigmaExpansionError a M x :=
      mul_le_mul_of_nonneg_left hErr (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (le_trans (pow_nonneg hρ _) hErr)

end PainleveOrthogonalSymplectic
