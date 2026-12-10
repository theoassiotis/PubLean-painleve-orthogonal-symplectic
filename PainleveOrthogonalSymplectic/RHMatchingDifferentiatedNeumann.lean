module

public import PainleveOrthogonalSymplectic.RHMatchingNeumannExpansion
public import PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient
import all PainleveOrthogonalSymplectic.RHMatchingBounds
import all PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Real-time derivatives of the exact finite Neumann remainder in the
actual clockwise model coefficient. A matching rate is retained for each
occurrence of the multiplier. -/

open Filter MeasureTheory Set
open scoped Classical ContDiff Matrix Matrix.Norms.Operator Topology

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

open private le_matchingRate from PainleveOrthogonalSymplectic.RHMatchingBounds
open private iteratedDeriv_clm_comp from PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient

variable {T : ℝ} [Fact (0 < T)]

/-- The tail in the literal first contour coefficient is the right-jump
operator applied to the exact Neumann tail of the inside solution. -/
theorem matrixCircleTimeCoefficient_sub_truncation_eq (R : ℝ)
    (Δ : MatrixCircleLInf (Fin 2) T) (m : ℕ) (hΔ : 2 * ‖Δ‖ < 1) :
    matrixCircleTimeCoefficient R Δ - matrixCircleTruncatedTimeCoefficient R Δ m =
      matrixCircleCoefficientOpCLM R (matrixCircleRightJump Δ
        ((matrixCircleRealSmallNormOperator Δ ^ (m+1))
          (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError Δ))) := by
  let K := matrixCircleRealSmallNormOperator Δ
  let I := matrixCircleIdentity (Fin 2) T
  let C := matrixCircleCoefficientOpCLM (T := T) R
  let J := matrixCircleRightJump Δ
  have hK : ‖K‖ < 1 := (norm_matrixCircleRealSmallNormOperator_le Δ).trans_lt hΔ
  have hI : I + matrixCircleTimeError Δ = smallNormSolution K I := by
    change I + smallNormSolution K (K I) = _
    rw [← smallNormSolution_sub_eq K hK I]
    abel
  change C (J (I + matrixCircleTimeError Δ)) - C (J (∑ k ∈ Finset.range (m+1), (K^k) I)) =
    C (J ((K^(m+1)) (I + matrixCircleTimeError Δ)))
  rw [hI, ← map_sub, ← map_sub]
  congr 2
  exact sub_eq_iff_eq_add'.mpr (smallNormSolution_neumann_remainder K hK I (m+1))

private theorem abs_log_le_inv_of_le_one {x : ℝ} (hx : 0 < x) (h₁ : x ≤ 1) :
    |Real.log x| ≤ x⁻¹ := by
  rw [abs_of_nonpos (Real.log_nonpos hx.le h₁),← Real.log_inv]
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hx)).trans (sub_le_self _ zero_le_one)

private theorem rpow_sub_natCast_eq_mul_inv_pow {x p : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.rpow x (p - (n : ℝ)) = x ^ p * x⁻¹ ^ n := by
  change x ^ (p - (n : ℝ)) = _
  rw [Real.rpow_sub hx,Real.rpow_natCast,div_eq_mul_inv,inv_pow]

private theorem rho_le_two_mul_inv_pow {a x : ℝ} (ha : -1 < a) (hx : 0 < x) (h₁ : x ≤ 1)
    (k : ℕ) : rho a k x ≤ 2 * x⁻¹ ^ k := by
  have hk : 1 ≤ x⁻¹ ^ k := one_le_pow₀ ((one_le_inv₀ hx).mpr h₁)
  unfold rho
  rw [rpow_sub_natCast_eq_mul_inv_pow hx]
  suffices h : x ^ (a + 1) * (if isNonnegativeInteger a then |Real.log x| else 1) ≤ 1 by
    calc
      _ = 1 + (x ^ (a+1) * (if isNonnegativeInteger a then |Real.log x| else 1)) * x⁻¹ ^ k := by ring
      _ ≤ x⁻¹ ^ k + 1 * x⁻¹ ^ k := add_le_add hk (mul_le_mul_of_nonneg_right h (by positivity))
      _ = _ := by ring
  split_ifs with hInt
  · obtain ⟨m,rfl⟩ := hInt
    calc
      _ ≤ x ^ ((m : ℝ)+1) * x⁻¹ := mul_le_mul_of_nonneg_left (abs_log_le_inv_of_le_one hx h₁) (by positivity)
      _ = x ^ (m : ℝ) := by
        rw [Real.rpow_add hx,Real.rpow_one,mul_assoc,mul_inv_cancel₀ hx.ne',mul_one]
      _ ≤ 1 := Real.rpow_le_one hx.le h₁ (Nat.cast_nonneg _)
  · simpa only [mul_one] using Real.rpow_le_one hx.le h₁ (by linarith : 0 ≤ a+1)

/-- Each positive-order multiplier derivative costs at most one inverse
power of time per order, while retaining the zeroth matching scale. -/
theorem rho_succ_le_two_mul_matchingRate_inv_pow {a x : ℝ} (hx : 0 < x) (h₁ : x ≤ 1)
    (k : ℕ) : rho a (k+1) x ≤ 2 * matchingRate a x * x⁻¹ ^ (k+1) := by
  have hp : 0 ≤ x⁻¹ ^ (k+1) := by positivity
  have hOne : 1 ≤ matchingRate a x * x⁻¹ ^ (k+1) := by
    calc
      _ ≤ x⁻¹ ^ k := one_le_pow₀ ((one_le_inv₀ hx).mpr h₁)
      _ = x * x⁻¹ ^ (k+1) := by rw [pow_succ',← mul_assoc,mul_inv_cancel₀ hx.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_matchingRate a hx h₁) hp
  have hTerm : x ^ (a+1) * (if isNonnegativeInteger a then |Real.log x| else 1) ≤ matchingRate a x := by
    split_ifs with hInt
    · obtain ⟨m,rfl⟩ := hInt
      cases m with
      | zero =>
        rw [Nat.cast_zero,zero_add,Real.rpow_one,matchingRate,ite_eq_left rfl]
        linarith [hx.le]
      | succ m =>
        calc
          _ ≤ x ^ (((m+1:ℕ):ℝ)+1) * x⁻¹ :=
            mul_le_mul_of_nonneg_left (abs_log_le_inv_of_le_one hx h₁) (by positivity)
          _ = x ^ ((m+1:ℕ):ℝ) := by
            rw [Real.rpow_add hx,Real.rpow_one,mul_assoc,mul_inv_cancel₀ hx.ne',mul_one]
          _ ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hx h₁ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
          _ = x := Real.rpow_one _
          _ ≤ _ := le_matchingRate _ hx h₁
    · have ha0 : a ≠ 0 := fun h => hInt ⟨0,by simpa using h⟩
      rw [mul_one,matchingRate,ite_eq_right ha0]
      exact Real.rpow_le_rpow_of_exponent_ge hx h₁ (min_le_right _ _)
  unfold rho
  rw [rpow_sub_natCast_eq_mul_inv_pow hx]
  calc
    _ = 1 + (x ^ (a+1) * (if isNonnegativeInteger a then |Real.log x| else 1)) * x⁻¹ ^ (k+1) := by ring
    _ ≤ matchingRate a x * x⁻¹ ^ (k+1) + matchingRate a x * x⁻¹ ^ (k+1) :=
      add_le_add hOne (mul_le_mul_of_nonneg_right hTerm hp)
    _ = _ := by ring

private theorem exists_iteratedDeriv_clm_apply_weight_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {Q : ℝ → E →L[ℝ] E} {v : ℝ → E} {p q : ℝ → ℝ}
    (hx : ∀ x ∈ s, 0 < x) (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hQs : ∀ x ∈ s, ContDiffAt ℝ ∞ Q x) (hvs : ∀ x ∈ s, ContDiffAt ℝ ∞ v x)
    (hQ : ∀ k, ∃ C > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k Q x‖ ≤ C * (p x * x⁻¹ ^ k))
    (hv : ∀ k, ∃ C > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k v x‖ ≤ C * (q x * x⁻¹ ^ k)) :
    ∀ n, ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv n (fun y => Q y (v y)) x‖ ≤ C * ((p x * q x) * x⁻¹ ^ n) := by
  choose A hA hAB using hQ
  choose B hB hBB using hv
  intro n
  let C := ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * A k * B (n-k)
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA _).le) (hB _).le
  refine ⟨C+1,by positivity,fun x hxs => ?_⟩
  rw [iteratedDeriv_clm_apply ((hQs x hxs).of_le (by simp)) ((hvs x hxs).of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  have hScale : 0 ≤ (p x * q x) * x⁻¹ ^ n :=
    mul_nonneg (mul_nonneg (hp x hxs) (hq x hxs)) (pow_nonneg (inv_nonneg.mpr (hx x hxs).le) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hScale)
  dsimp only [C]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have hIdx : k + (n-k) = n := by omega
  have hik : 0 ≤ x⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr (hx x hxs).le) _
  calc
    _ ≤ (n.choose k : ℝ) * (‖iteratedDeriv k Q x‖ * ‖iteratedDeriv (n-k) v x‖) :=
      norm_nsmul_le.trans (mul_le_mul_of_nonneg_left ((iteratedDeriv k Q x).le_opNorm _) (Nat.cast_nonneg _))
    _ ≤ (n.choose k : ℝ) * ((A k * (p x * x⁻¹ ^ k)) * (B (n-k) * (q x * x⁻¹ ^ (n-k)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hAB k x hxs) (hBB (n-k) x hxs) (norm_nonneg _)
          (mul_nonneg (hA k).le (mul_nonneg (hp x hxs) hik))) (Nat.cast_nonneg _)
    _ = _ := by
      calc
        _ = ((n.choose k : ℝ) * A k * B (n-k)) * ((p x * q x) * (x⁻¹ ^ k * x⁻¹ ^ (n-k))) := by ring
        _ = _ := by rw [← pow_add,hIdx]

/-- All jets of the actual finite Neumann remainder retain its `m+2`
matching-rate factors. The bound costs at most `x⁻ʲ` for `j` derivatives. -/
theorem exists_iteratedDeriv_matrixCircleTimeCoefficient_sub_truncation_le
    {a R : ℝ} {s : Set ℝ} (ha : -1 < a) (hs : IsOpen s)
    (hx : ∀ x ∈ s, 0 < x ∧ x ≤ 1) {Δ : ℝ → MatrixCircleLInf (Fin 2) T}
    (hΔ : ∀ x ∈ s, ContDiffAt ℝ ∞ Δ x)
    (hsmall : ∀ x ∈ s, 2 * ‖Δ x‖ ≤ 1 / 2)
    (hzero : ∃ C > (0 : ℝ), ∀ x ∈ s, ‖Δ x‖ ≤ C * matchingRate a x)
    (hHigh : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv (k+1) Δ x‖ ≤ C * rho a (k+1) x)
    (m j : ℕ) : ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv j (fun y => matrixCircleTimeCoefficient R (Δ y) -
          matrixCircleTruncatedTimeCoefficient R (Δ y) m) x‖ ≤
        C * (matchingRate a x ^ (m+2) * x⁻¹ ^ j) := by
  let I := matrixCircleIdentity (Fin 2) T
  let K (x : ℝ) := matrixCircleRealSmallNormOperator (Δ x)
  let J (x : ℝ) := (matrixCircleRightJump (Δ x)).restrictScalars ℝ
  let U (x : ℝ) := I + matrixCircleTimeError (Δ x)
  let C := (matrixCircleCoefficientOpCLM (T := T) R).restrictScalars ℝ
  let rate : ℝ → ℝ := matchingRate a
  have hx₀ (x : ℝ) (hxs : x ∈ s) : 0 < x := (hx x hxs).1
  have hr (x : ℝ) (hxs : x ∈ s) : 0 ≤ rate x :=
    (hx₀ x hxs).le.trans (le_matchingRate a (hx₀ x hxs) (hx x hxs).2)
  have hΔrho (k : ℕ) : ∃ B > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k Δ x‖ ≤ B * rho a k x := by
    cases k with
    | zero =>
      refine ⟨1,zero_lt_one,fun x hxs => ?_⟩
      simp only [iteratedDeriv_zero,one_mul]
      linarith [hsmall x hxs,rho_one_le a 0 (hx₀ x hxs).le]
    | succ k => exact hHigh k
  have hΔB (k : ℕ) : ∃ B > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k Δ x‖ ≤ B * (rate x * x⁻¹ ^ k) := by
    cases k with
    | zero => simpa only [iteratedDeriv_zero,pow_zero,mul_one,rate] using hzero
    | succ k =>
      obtain ⟨B,hB,hBound⟩ := hHigh k
      refine ⟨2*B,by positivity,fun x hxs => (hBound x hxs).trans ?_⟩
      have h := mul_le_mul_of_nonneg_left (rho_succ_le_two_mul_matchingRate_inv_pow (a := a)
        (hx₀ x hxs) (hx x hxs).2 k) hB.le
      exact h.trans_eq (by dsimp only [rate]; ring)
  have hKs (x : ℝ) (hxs : x ∈ s) : ContDiffAt ℝ ∞ K x := by
    simpa only [K,Function.comp_def,matrixCircleRealSmallNormOperatorJetCLM_apply] using
      matrixCircleRealSmallNormOperatorJetCLM.contDiff.contDiffAt.comp x (hΔ x hxs)
  have hJs (x : ℝ) (hxs : x ∈ s) : ContDiffAt ℝ ∞ J x := by
    let L : MatrixCircleLInf (Fin 2) T →L[ℝ]
        (MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T) :=
      (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).comp
        (matrixCircleRightJumpCLM.restrictScalars ℝ)
    exact L.contDiff.contDiffAt.comp x (hΔ x hxs)
  have hKB (k : ℕ) : ∃ B > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k K x‖ ≤ B * (rate x * x⁻¹ ^ k) := by
    obtain ⟨B,hB,hBound⟩ := hΔB k
    refine ⟨2*B,by positivity,fun x hxs => ?_⟩
    rw [show K = (fun y => matrixCircleRealSmallNormOperator (Δ y)) from rfl,
      iteratedDeriv_matrixCircleRealSmallNormOperator ((hΔ x hxs).of_le (by simp))]
    exact (norm_matrixCircleRealSmallNormOperator_le _).trans
      ((mul_le_mul_of_nonneg_left (hBound x hxs) (by norm_num)).trans_eq (by ring))
  have hJB (k : ℕ) : ∃ B > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k J x‖ ≤ B * (rate x * x⁻¹ ^ k) := by
    obtain ⟨B,hB,hBound⟩ := hΔB k
    refine ⟨2*B,by positivity,fun x hxs => ?_⟩
    rw [show J = (fun y => (matrixCircleRightJump (Δ y)).restrictScalars ℝ) from rfl,
      iteratedDeriv_matrixCircleRightJump ((hΔ x hxs).of_le (by simp)),ContinuousLinearMap.norm_restrictScalars]
    have hJ := norm_matrixCircleRightJump_le (iteratedDeriv k Δ x)
    simp only [Fintype.card_fin,Nat.cast_ofNat] at hJ
    exact hJ.trans ((mul_le_mul_of_nonneg_left (hBound x hxs) (by norm_num)).trans_eq (by ring))
  have hUs (x : ℝ) (hxs : x ∈ s) : ContDiffAt ℝ ∞ U x :=
    contDiffAt_const.add (contDiffAt_matrixCircleTimeError (hΔ x hxs)
      ((hsmall x hxs).trans_lt (by norm_num)))
  have hu := (exists_matrixCircleTimeCoefficient_higher_rho_bounds (R := R) ha hx hΔ hsmall hΔrho).1
  have hUrho := exists_iteratedDeriv_const_add_rho_bound I (fun x hxs => (hx₀ x hxs).le) hu
  have hUB (k : ℕ) : ∃ B > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k U x‖ ≤ B * (1 * x⁻¹ ^ k) := by
    obtain ⟨B,hB,hBound⟩ := hUrho k
    refine ⟨2*B,by positivity,fun x hxs => (hBound x hxs).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (rho_le_two_mul_inv_pow ha (hx₀ x hxs) (hx x hxs).2 k) hB.le).trans_eq
      (by ring)
  let V (k : ℕ) (x : ℝ) := (K x ^ k) (U x)
  have hVs (k : ℕ) (x : ℝ) (hxs : x ∈ s) : ContDiffAt ℝ ∞ (V k) x :=
    ((hKs x hxs).pow k).clm_apply (hUs x hxs)
  have hVB (l k : ℕ) : ∃ B > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k (V l) x‖ ≤ B * (rate x ^ l * x⁻¹ ^ k) := by
    induction l generalizing k with
    | zero => simpa only [V,pow_zero,one_apply_eq_self] using hUB k
    | succ l ih =>
      have he : (fun y => K y (V l y)) = V (l+1) := by
        funext y
        change K y ((K y^l) (U y)) = (K y^(l+1)) (U y)
        rw [pow_succ']
        rfl
      have h := exists_iteratedDeriv_clm_apply_weight_bound hx₀ hr
        (fun x hxs => pow_nonneg (hr x hxs) l) hKs (hVs l) hKB ih k
      rw [he] at h
      simpa only [pow_succ'] using h
  let W (x : ℝ) := J x (V (m+1) x)
  have hWs (x : ℝ) (hxs : x ∈ s) : ContDiffAt ℝ ∞ W x :=
    (hJs x hxs).clm_apply (hVs (m+1) x hxs)
  have hWB (k : ℕ) : ∃ B > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv k W x‖ ≤ B * (rate x ^ (m+2) * x⁻¹ ^ k) := by
    have h := exists_iteratedDeriv_clm_apply_weight_bound hx₀ hr
      (fun x hxs => pow_nonneg (hr x hxs) (m+1)) hJs (hVs (m+1)) hJB (hVB (m+1)) k
    simpa only [W,show m+2 = (m+1)+1 by omega,pow_succ'] using h
  obtain ⟨B,hB,hBound⟩ := hWB j
  refine ⟨2 * |R| * B + 1,by positivity,fun x hxs => ?_⟩
  have he : (fun y => matrixCircleTimeCoefficient R (Δ y) - matrixCircleTruncatedTimeCoefficient R (Δ y) m)
      =ᶠ[𝓝 x] fun y => C (W y) := by
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hxs
    filter_upwards [hNear] with y hy
    exact matrixCircleTimeCoefficient_sub_truncation_eq R (Δ y) m ((hsmall y hy).trans_lt (by norm_num))
  have hDiff : ContDiffAt ℝ j W x := (hWs x hxs).of_le (by simp)
  have hDer : iteratedDeriv j (fun y => C (W y)) x = C (iteratedDeriv j W x) :=
    iteratedDeriv_clm_comp C hDiff
  rw [he.iteratedDeriv_eq j,hDer]
  have hScale : 0 ≤ rate x ^ (m+2) * x⁻¹ ^ j :=
    mul_nonneg (pow_nonneg (hr x hxs) _) (pow_nonneg (inv_nonneg.mpr (hx₀ x hxs).le) _)
  have hC (w : MatrixCircleL2 (Fin 2) T) : ‖C w‖ ≤ (2 * |R|) * ‖w‖ := by
    change ‖matrixCircleCoefficientOpCLM R w‖ ≤ _
    exact ((matrixCircleCoefficientOpCLM R).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (norm_matrixCircleCoefficientOpCLM_le (T := T) R) (norm_nonneg _))
  calc
    _ ≤ (2 * |R|) * ‖iteratedDeriv j W x‖ := hC _
    _ ≤ (2 * |R|) * (B * (rate x ^ (m+2) * x⁻¹ ^ j)) :=
      mul_le_mul_of_nonneg_left (hBound x hxs) (by positivity)
    _ ≤ _ := by nlinarith [hScale]

/-- The actual model coefficient can be differentiated through the finite
Neumann truncation (54). The proof identifies its circle multiplier by its
literal angular representative, and its model coefficient by RH uniqueness. -/
theorem eventually_modelRH_neumann_coefficient_higher_remainder_bound {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) (hAdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1)
    (hAMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (Metric.ball 0 1 ∩ Complex.slitPlane))
    (Δ : ℝ → MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > 0, ModelRH a x (Ψ x) (C x)) (m j : ℕ) :
    ∃ K > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ),
      ‖iteratedDeriv j (fun y => C y - besselZeroFirstCoefficient a -
        matrixCircleTruncatedTimeCoefficient R (Δ y) m) x‖ ≤
        K * (matchingRate a x ^ (m+2) * x⁻¹ ^ j) := by
  obtain ⟨D,B,hB,hDRep,hDNorm,hDSmooth,_,hDHigher⟩ :=
    exists_matchingCircleHigherTimeFamily (T := T) ha hR hR₁ hA hAdet
  have hEq (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) R) : Δ x = D x := by
    funext i j
    apply Lp.ext
    exact (hRep x hx.1 i j).trans ((hDRep x hx i j).trans
      (relativeCircleJump_ae_eq_rhMatchingExtension_entry ha hx.1.le hR hR₁ hA i j)).symm
  have hRate : Tendsto (fun x => B * matchingRate a x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_matchingRate_zero ha).const_mul B
  have hSmallRate : ∀ᶠ x in 𝓝[>] (0 : ℝ), B * matchingRate a x < 1/4 :=
    hRate.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  obtain ⟨δ,hδ,hδsmall⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hSmallRate
  let ε := min δ (min R (Real.exp (-1)))
  let s := Ioo (0 : ℝ) ε
  have hε : 0 < ε := lt_min hδ (lt_min hR (Real.exp_pos _))
  have hs : IsOpen s := isOpen_Ioo
  have hwin (x : ℝ) (hx : x ∈ s) : x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))) :=
    ⟨hx.1,hx.2.trans_le (min_le_right _ _)⟩
  have hxR (x : ℝ) (hx : x ∈ s) : x ∈ Ioc (0 : ℝ) R :=
    ⟨hx.1,(hwin x hx).2.le.trans (min_le_left _ _)⟩
  have hx01 (x : ℝ) (hx : x ∈ s) : 0 < x ∧ x ≤ 1 :=
    ⟨hx.1,(hxR x hx).2.trans hR₁.le⟩
  have hEqEv (x : ℝ) (hx : x ∈ s) : Δ =ᶠ[𝓝 x] D := by
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
    exact hNear.mono (fun y hy => hEq y (hxR y hy))
  have hΔ (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ Δ x :=
    (hDSmooth.contDiffAt (isOpen_Ioo.mem_nhds (hwin x hx))).congr_of_eventuallyEq (hEqEv x hx)
  have hBound (x : ℝ) (hx : x ∈ s) : ‖Δ x‖ ≤ B * matchingRate a x := by
    rw [hEq x (hxR x hx)]
    exact hDNorm x (hxR x hx)
  have hSmall (x : ℝ) (hx : x ∈ s) : 2 * ‖Δ x‖ ≤ 1/2 := by
    have h := hδsmall ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
    change B * matchingRate a x < 1/4 at h
    linarith [hBound x hx]
  have hHigh (k : ℕ) : ∃ B > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv (k+1) Δ x‖ ≤ B * rho a (k+1) x := by
    obtain ⟨L,hL,hJet⟩ := hDHigher k
    refine ⟨L,hL,fun x hx => ?_⟩
    rw [(hEqEv x hx).iteratedDeriv_eq (k+1)]
    exact (hJet x (hwin x hx)).2
  obtain ⟨K,hK,hTail⟩ := exists_iteratedDeriv_matrixCircleTimeCoefficient_sub_truncation_le (R := R)
    ha hs hx01 hΔ hSmall ⟨B,hB,hBound⟩ hHigh m j
  refine ⟨K,hK,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with x hx
  have hCEq : (fun y => C y - besselZeroFirstCoefficient a - matrixCircleTruncatedTimeCoefficient R (Δ y) m)
      =ᶠ[𝓝 x] fun y => matrixCircleTimeCoefficient R (Δ y) - matrixCircleTruncatedTimeCoefficient R (Δ y) m := by
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
    filter_upwards [hNear] with y hy
    obtain ⟨Φ,hΦ⟩ := exists_modelRH_of_matching_defect ha hR hR₁ hA hAdet hAMatch Δ hRep y (hx01 y hy).1
    rw [(hModel y (hx01 y hy).1).coefficient_unique hΦ,add_sub_cancel_right]
  rw [hCEq.iteratedDeriv_eq j]
  exact hTail x hx

private theorem matchingRate_le_three_mul_rpow {a x : ℝ} (hx : 0 < x) (h₁ : x ≤ 1) :
    matchingRate a x ≤ 3 * x ^ (min (1/2) (a+1) : ℝ) := by
  by_cases ha : a = 0
  · subst a
    rw [matchingRate,ite_eq_left rfl,zero_add,min_eq_left (by norm_num : (1/2 : ℝ) ≤ 1)]
    let y := x ^ (1/2 : ℝ)
    have hyy : y*y = x := by
      dsimp only [y]
      rw [← Real.rpow_add hx,show (1/2 : ℝ)+(1/2) = 1 by norm_num,Real.rpow_one]
    have hy : 0 ≤ y := Real.rpow_nonneg hx.le _
    have hy₁ : y ≤ 1 := Real.rpow_le_one hx.le h₁ (by norm_num)
    have hLog := Real.abs_log_mul_self_rpow_lt x (1/2) hx h₁ (by norm_num)
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hx.le _),show (1 : ℝ)/(1/2) = 2 by norm_num] at hLog
    calc
      _ = y * (y + |Real.log x| * y) := by rw [← hyy]; ring
      _ ≤ y * 3 := mul_le_mul_of_nonneg_left (by linarith) hy
      _ = _ := by dsimp only [y]; ring
  · rw [matchingRate,ite_eq_right ha]
    calc
      _ ≤ x ^ (min (1/2) (a+1) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx h₁
        (min_le_min_right _ (by norm_num))
      _ ≤ _ := by nlinarith [Real.rpow_nonneg hx.le (min (1/2) (a+1))]

/-- A single Neumann cutoff gives any prescribed power decay simultaneously
for all derivative orders at most `J`, including the logarithmic shape zero. -/
theorem exists_matchingRate_pow_mul_invPow_le_rpow {a : ℝ} (ha : -1 < a) (p : ℝ) (J : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ j ≤ J, ∀ x ∈ Ioc (0 : ℝ) 1,
      matchingRate a x ^ (m+2) * x⁻¹ ^ j ≤ 3 ^ (m+2) * x ^ p := by
  let α := min (1/2 : ℝ) (a+1)
  have hα : 0 < α := lt_min (by norm_num) (by linarith)
  obtain ⟨M,hM⟩ := exists_nat_gt ((p + (J : ℝ))/α)
  refine ⟨M,fun m hm j hj x hx => ?_⟩
  have hMp := (div_lt_iff₀ hα).mp hM
  have hMm : (M : ℝ) ≤ ((m+2:ℕ):ℝ) := by exact_mod_cast hm.trans (Nat.le_add_right m 2)
  have hJj : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj
  have hExp : p ≤ α * ((m+2:ℕ):ℝ) - (j : ℝ) := by nlinarith
  have hRate : 0 ≤ matchingRate a x := hx.1.le.trans (le_matchingRate a hx.1 hx.2)
  have hPow := pow_le_pow_left₀ hRate (matchingRate_le_three_mul_rpow hx.1 hx.2) (m+2)
  have hPowEq : (x ^ α) ^ (m+2) * x⁻¹ ^ j = Real.rpow x (α * ((m+2:ℕ):ℝ) - (j : ℝ)) := by
    rw [← Real.rpow_natCast (x ^ α),← Real.rpow_mul hx.1.le]
    exact (rpow_sub_natCast_eq_mul_inv_pow hx.1 j).symm
  calc
    _ ≤ (3 * x ^ α) ^ (m+2) * x⁻¹ ^ j :=
      mul_le_mul_of_nonneg_right hPow (pow_nonneg (inv_nonneg.mpr hx.1.le) _)
    _ = (3 : ℝ) ^ (m+2) * ((x ^ α) ^ (m+2) * x⁻¹ ^ j) := by rw [mul_pow,mul_assoc]
    _ = (3 : ℝ) ^ (m+2) * x ^ (α * ((m+2:ℕ):ℝ) - (j : ℝ)) :=
      congrArg (fun v : ℝ => (3 : ℝ) ^ (m+2) * v) hPowEq
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 hExp) (by positivity)

/-- One finite Neumann polynomial has a model-coefficient remainder
bounded by the actual error scale in Proposition 1.9, even after any
prescribed number of time derivatives. -/
theorem eventually_modelRH_neumann_remainder_le_sigmaExpansionError {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) (hAdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1)
    (hAMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (Metric.ball 0 1 ∩ Complex.slitPlane))
    (Δ : ℝ → MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > 0, ModelRH a x (Ψ x) (C x)) (M j : ℕ) :
    ∃ m ≥ M, ∃ K > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ),
      ‖iteratedDeriv j (fun y => C y - besselZeroFirstCoefficient a -
        matrixCircleTruncatedTimeCoefficient R (Δ y) m) x‖ ≤
        K * sigmaExpansionError a M x := by
  obtain ⟨m₀,hRate⟩ := exists_matchingRate_pow_mul_invPow_le_rpow ha ((M+2:ℕ):ℝ) j
  let m := max M m₀
  obtain ⟨K,hK,hTail⟩ := eventually_modelRH_neumann_coefficient_higher_remainder_bound
    ha hR hR₁ hA hAdet hAMatch Δ hRep hModel m j
  refine ⟨m,le_max_left _ _,K*3^(m+2),by positivity,?_⟩
  filter_upwards [hTail,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx h01
  have hCut : matchingRate a x ^ (m+2) * x⁻¹ ^ j ≤ 3 ^ (m+2) * x ^ (M+2) := by
    simpa only [Real.rpow_natCast] using hRate m (le_max_right _ _) j le_rfl x ⟨h01.1,h01.2.le⟩
  have hErr : x ^ (M+2) ≤ sigmaExpansionError a M x := by
    unfold sigmaExpansionError
    split_ifs <;> exact le_max_right _ _
  refine hx.trans ((mul_le_mul_of_nonneg_left hCut hK.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hErr (by positivity)

end PainleveOrthogonalSymplectic
