module

public import PainleveOrthogonalSymplectic.RHLocalMatching
public import PainleveOrthogonalSymplectic.RHOriginCircle
import PainleveOrthogonalSymplectic.MomentMajorants
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set
open scoped Classical ContDiff Topology Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

def rhMatchingCore (f₀ f w : ℂ) : RHMatrix :=
  !![Complex.exp w, f * Complex.exp (-w) - f₀ * Complex.exp w; 0, Complex.exp (-w)]

theorem rhLocalTheta_jump_eq_conj {A : ℂ → RHMatrix} (a x : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    rhQuotient (rhLocalTheta A a x ξ) (rhLocalTheta A a 0 ξ) = A ξ *
      rhMatchingCore (rhOriginCauchy a 0 ξ) (rhOriginCauchy a x ξ) ((x : ℂ) / ξ) * (A ξ).adjugate := by
  rw [rhLocalTheta_jump_eq a x hξ, rhQuotient, Matrix.adjugate_mul_distrib]
  have hu (u : ℂ) : (rhUpper u).adjugate = rhUpper (-u) := by
    rw [Matrix.adjugate_fin_two]
    simp [rhUpper]
  rw [hu]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc (rhDiagonal _ _), ← mul_assoc (rhUpper _), neg_div]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhUpper, rhDiagonal, rhMatchingCore, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem norm_exp_upper_difference (f₀ f w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖f * Complex.exp (-w) - f₀ * Complex.exp w‖ ≤ 3 * ‖f - f₀‖ + 4 * ‖f₀‖ * ‖w‖ := by
  have hplus := Complex.norm_exp_sub_one_le hw
  have hminus : ‖Complex.exp (-w) - 1‖ ≤ 2 * ‖w‖ := by
    simpa only [norm_neg] using Complex.norm_exp_sub_one_le (by simpa only [norm_neg] using hw : ‖-w‖ ≤ 1)
  have hExp : ‖Complex.exp (-w)‖ ≤ 3 := by
    calc
      _ = ‖(Complex.exp (-w) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖Complex.exp (-w) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 := by rw [norm_one]; linarith
  have hd : ‖Complex.exp (-w) - Complex.exp w‖ ≤ 4 * ‖w‖ := by
    calc
      _ = ‖(Complex.exp (-w) - 1) - (Complex.exp w - 1)‖ := by congr 1; ring
      _ ≤ ‖Complex.exp (-w) - 1‖ + ‖Complex.exp w - 1‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  calc
    _ = ‖(f - f₀) * Complex.exp (-w) + f₀ * (Complex.exp (-w) - Complex.exp w)‖ := by
      congr 1
      ring
    _ ≤ ‖(f - f₀) * Complex.exp (-w)‖ + ‖f₀ * (Complex.exp (-w) - Complex.exp w)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left hExp (norm_nonneg (f - f₀)),
        mul_le_mul_of_nonneg_left hd (norm_nonneg f₀)]

theorem exists_norm_rhMatchingCore_sub_one_le :
    ∃ B > (0 : ℝ), ∀ f₀ f w : ℂ, ‖w‖ ≤ 1 →
      ‖rhMatchingCore f₀ f w - 1‖ ≤ B * (‖f - f₀‖ + (1 + ‖f₀‖) * ‖w‖) := by
  let E00 : RHMatrix := Matrix.single 0 0 1
  let E01 : RHMatrix := Matrix.single 0 1 1
  let E11 : RHMatrix := Matrix.single 1 1 1
  let B := 4 * (1 + ‖E00‖ + ‖E01‖ + ‖E11‖)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro f₀ f w hw
  let α := Complex.exp w - 1
  let β := f * Complex.exp (-w) - f₀ * Complex.exp w
  let γ := Complex.exp (-w) - 1
  let r := ‖f - f₀‖ + (1 + ‖f₀‖) * ‖w‖
  have hα : ‖α‖ ≤ 4 * r := by
    dsimp [α, r]
    nlinarith [Complex.norm_exp_sub_one_le hw, norm_nonneg (f-f₀), norm_nonneg w,
      mul_nonneg (norm_nonneg f₀) (norm_nonneg w)]
  have hγ : ‖γ‖ ≤ 4 * r := by
    have h := Complex.norm_exp_sub_one_le (by simpa only [norm_neg] using hw : ‖-w‖ ≤ 1)
    rw [norm_neg] at h
    dsimp [γ, r]
    nlinarith [h, norm_nonneg (f-f₀), norm_nonneg w,
      mul_nonneg (norm_nonneg f₀) (norm_nonneg w)]
  have hβ : ‖β‖ ≤ 4 * r := by
    dsimp [β, r]
    nlinarith [norm_exp_upper_difference f₀ f w hw, norm_nonneg (f-f₀), norm_nonneg w]
  have hsum : rhMatchingCore f₀ f w - 1 = α • E00 + β • E01 + γ • E11 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhMatchingCore, E00, E01, E11, α, β, γ]
  have hr : 0 ≤ r := by dsimp [r]; positivity
  change ‖rhMatchingCore f₀ f w - 1‖ ≤ B * r
  rw [hsum]
  calc
    _ ≤ ‖α • E00‖ + ‖β • E01‖ + ‖γ • E11‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [norm_smul]
      have ha := mul_le_mul_of_nonneg_right hα (norm_nonneg E00)
      have hb := mul_le_mul_of_nonneg_right hβ (norm_nonneg E01)
      have hg := mul_le_mul_of_nonneg_right hγ (norm_nonneg E11)
      dsimp only [B]
      nlinarith

private theorem norm_rhLocalTheta_matchingJump_sub_one {A : ℂ → RHMatrix} {a x : ℝ} {ξ : ℂ}
    (hξ : ξ ≠ 0) (hA : (A ξ).det = 1) (hx : ‖(x : ℂ) / ξ‖ ≤ 1)
    {B : ℝ} (hB : ∀ f₀ f w : ℂ, ‖w‖ ≤ 1 →
      ‖rhMatchingCore f₀ f w - 1‖ ≤ B * (‖f - f₀‖ + (1 + ‖f₀‖) * ‖w‖)) :
    ‖rhQuotient (rhLocalTheta A a x ξ) (rhLocalTheta A a 0 ξ) - 1‖ ≤
      ‖A ξ‖ * (B * (‖rhOriginCauchy a x ξ - rhOriginCauchy a 0 ξ‖ +
        (1 + ‖rhOriginCauchy a 0 ξ‖) * ‖(x : ℂ) / ξ‖)) * ‖(A ξ).adjugate‖ := by
  rw [rhLocalTheta_jump_eq_conj a x hξ]
  have hid : A ξ * (A ξ).adjugate = 1 := by rw [Matrix.mul_adjugate, hA, one_smul]
  let Q := rhMatchingCore (rhOriginCauchy a 0 ξ) (rhOriginCauchy a x ξ) ((x : ℂ) / ξ)
  change ‖A ξ * Q * (A ξ).adjugate - 1‖ ≤ _
  have he : A ξ * Q * (A ξ).adjugate - 1 = A ξ * (Q - 1) * (A ξ).adjugate := by
    rw [mul_sub, sub_mul, mul_one, hid]
  rw [he]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_)
    (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (hB _ _ _ hx) (norm_nonneg _)

noncomputable def matchingRate (a x : ℝ) : ℝ :=
  if a = 0 then x * (1 + |Real.log x|) else x ^ (min 1 (a + 1) : ℝ)

private theorem le_matchingRate (a : ℝ) {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    x ≤ matchingRate a x := by
  unfold matchingRate
  split_ifs
  · nlinarith [mul_nonneg hx.le (abs_nonneg (Real.log x))]
  · calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hx hx₁ (min_le_left _ _)

/-- Uniform pointwise matching bound of the scale in (41), for a determinant-one
analytic local prefactor. It holds arbitrarily close to the cut on either side. -/
theorem exists_norm_rhLocalTheta_matchingJump_le {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hdet : ∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ x ∈ Ioc (0 : ℝ) R,
        ‖rhQuotient (rhLocalTheta A a x ξ) (rhLocalTheta A a 0 ξ) - 1‖ ≤
          C * (if a = 0 then x * (1 + |Real.log x|) else x ^ (min 1 (a + 1) : ℝ)) := by
  have hsubset : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro ξ hξ
    simpa only [Metric.mem_ball, Metric.mem_sphere.mp hξ] using hR₁
  have hAc := hA.continuousOn.mono hsubset
  have hAdjc : ContinuousOn (fun ξ => (A ξ).adjugate) (Metric.sphere 0 R) :=
    continuous_id.matrix_adjugate.comp_continuousOn hAc
  have hcompact : IsCompact (Metric.sphere (0 : ℂ) R) := isCompact_sphere _ _
  obtain ⟨M, hM⟩ := (hcompact.image_of_continuousOn hAc).isBounded.exists_norm_le
  obtain ⟨M', hM'⟩ := (hcompact.image_of_continuousOn hAdjc).isBounded.exists_norm_le
  obtain ⟨C, hC, hDiff⟩ := exists_norm_rhOriginCauchy_sub_at_zero_le_rate_on_circle ha hR
  obtain ⟨C₀, hC₀, hZero⟩ := exists_norm_rhOriginCauchy_zero_le_on_circle ha hR
  obtain ⟨B, hB, hCore⟩ := exists_norm_rhMatchingCore_sub_one_le
  let K := max M 1 * (B * (C + (1 + C₀) / R)) * max M' 1
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro ξ hξ hslit x hx
  have hnorm : ‖ξ‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hξ
  have hq : ‖(x : ℂ) / ξ‖ = x / R := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1, hnorm]
  have hq1 : ‖(x : ℂ) / ξ‖ ≤ 1 := by rw [hq]; exact (div_le_one hR).mpr hx.2
  have hX1 : x ≤ 1 := hx.2.trans hR₁.le
  have hrate := le_matchingRate a hx.1 hX1
  have hAZ : ‖A ξ‖ ≤ max M 1 := (hM _ ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  have hAD : ‖(A ξ).adjugate‖ ≤ max M' 1 := (hM' _ ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  have haux : ‖rhOriginCauchy a x ξ - rhOriginCauchy a 0 ξ‖ +
      (1 + ‖rhOriginCauchy a 0 ξ‖) * ‖(x : ℂ) / ξ‖ ≤
      (C + (1 + C₀) / R) * matchingRate a x := by
    have hf : ‖rhOriginCauchy a x ξ - rhOriginCauchy a 0 ξ‖ ≤ C * matchingRate a x :=
      hDiff ξ hξ hslit x ⟨hx.1, hX1⟩
    have hg : (1 + ‖rhOriginCauchy a 0 ξ‖) * ‖(x : ℂ) / ξ‖ ≤
        (1 + C₀) * (matchingRate a x / R) := by
      rw [hq]
      exact mul_le_mul (add_le_add le_rfl (hZero ξ hξ hslit))
        (div_le_div_of_nonneg_right hrate hR.le) (div_nonneg hx.1.le hR.le) (by positivity)
    calc
      _ ≤ _ := add_le_add hf hg
      _ = _ := by ring
  change _ ≤ K * matchingRate a x
  refine (norm_rhLocalTheta_matchingJump_sub_one (Complex.slitPlane_ne_zero hslit)
    (hdet ξ (hsubset hξ)) hq1 hCore).trans ?_
  calc
    _ ≤ max M 1 * (B * ((C + (1 + C₀) / R) * matchingRate a x)) * max M' 1 := by
      have hr0 : 0 ≤ matchingRate a x := hx.1.le.trans hrate
      gcongr
    _ = _ := by unfold K; ring

theorem matchingRate_le_paper (a : ℝ) {x : ℝ} (hx : 0 < x) :
    matchingRate a x ≤ 2 * max x (if isNonnegativeInteger a
      then x ^ (a + 1) * |Real.log x| else x ^ (a + 1)) := by
  classical
  by_cases h0 : a = 0
  · subst a
    have hz : isNonnegativeInteger 0 := ⟨0, by norm_num⟩
    simp only [matchingRate, ite_eq_left hz, zero_add, Real.rpow_one, ite_true]
    nlinarith [le_max_left x (x * |Real.log x|), le_max_right x (x * |Real.log x|)]
  · simp only [matchingRate, ite_eq_right h0]
    by_cases ha : 0 ≤ a
    · rw [min_eq_left (by linarith), Real.rpow_one]
      have hle := le_max_left x (if isNonnegativeInteger a
        then x ^ (a + 1) * |Real.log x| else x ^ (a + 1))
      linarith
    · have hnat : ¬ isNonnegativeInteger a := by
        rintro ⟨m, rfl⟩
        exact ha (Nat.cast_nonneg m)
      rw [min_eq_right (by linarith [not_le.mp ha]), ite_eq_right hnat]
      linarith [le_max_right x (x ^ (a + 1)), Real.rpow_nonneg hx.le (a + 1)]

/-- The noninteger Bessel matching jump itself satisfies the paper's uniform
pointwise bound (41) off the negative cut on the matching circle. -/
theorem exists_norm_besselThetaNoninteger_matchingJump_le {a R : ℝ} (ha : -1 < a)
    (hSin : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) (hR : 0 < R) (hR₁ : R < 1) :
    ∃ (A : ℂ → RHMatrix) (C : ℝ), AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) ∧ 0 < C ∧
      ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane → ∀ x ∈ Ioc (0 : ℝ) R,
        ‖rhQuotient (rhLocalTheta A a x ξ) (besselThetaNoninteger a ξ) - 1‖ ≤
          C * max x (if isNonnegativeInteger a
            then x ^ (a + 1) * |Real.log x| else x ^ (a + 1)) := by
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaNoninteger_eq_rhLocalTheta ha hSin
  obtain ⟨C, hC, hBounds⟩ := exists_norm_rhLocalTheta_matchingJump_le ha hR hR₁ hA hdet
  refine ⟨A, 2 * C, hA, hdet, by positivity, ?_⟩
  intro ξ hξ hslit x hx
  have hBall : ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, Metric.mem_sphere.mp hξ]
    exact hR₁
  rw [he ξ ⟨hBall, hslit⟩]
  refine (hBounds ξ hξ hslit x hx).trans ?_
  change C * matchingRate a x ≤ _
  rw [mul_comm (2 : ℝ) C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (matchingRate_le_paper a hx.1) hC.le

/-- The relative matching factor has the same two full traces on every ray.
The common right multiplier cancels from their quotient. -/
theorem rhLocalTheta_matchingJump_sameTrace {A : ℂ → RHMatrix} {a x : ℝ}
    (ha : -1 < a) (hx : 0 ≤ x) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (j : Fin 3) {ξ : ℂ} (hξ : ξ ∈ rhRay j) (hε : ξ ∈ Metric.ball 0 1) :
    ∃ V : RHMatrix,
      rhTrace (fun z => rhQuotient (rhLocalTheta A a x z) (rhLocalTheta A a 0 z)) j ξ false V ∧
      rhTrace (fun z => rhQuotient (rhLocalTheta A a x z) (rhLocalTheta A a 0 z)) j ξ true V := by
  obtain ⟨m, p, hm, hp, he⟩ := rhLocalTheta_trace_jump ha hx hA j hξ hε
  obtain ⟨m₀, p₀, hm₀, hp₀, he₀⟩ := rhLocalTheta_trace_jump ha le_rfl hA j hξ hε
  have hAdj : Continuous (fun V : RHMatrix => V.adjugate) := continuous_id.matrix_adjugate
  refine ⟨rhQuotient m m₀, ?_, ?_⟩
  · exact hm.mul ((hAdj.tendsto m₀).comp hm₀)
  · have hp' : rhTrace (fun z => rhQuotient (rhLocalTheta A a x z) (rhLocalTheta A a 0 z)) j ξ true
        (rhQuotient p p₀) := hp.mul ((hAdj.tendsto p₀).comp hp₀)
    rwa [he, he₀, rhQuotient_mul_right m m₀ (rhJump a j) (det_rhJump a j)] at hp'

theorem contDiffOn_rhOriginCauchy_time (a : ℝ) {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    ContDiffOn ℝ ∞ (fun x : ℝ => rhOriginCauchy a x ξ) (Ioi 0) := by
  apply contDiffOn_of_differentiableOn_deriv
  intro k _ x hx
  have he : iteratedDerivWithin k (fun y : ℝ => rhOriginCauchy a y ξ) (Ioi 0) =ᶠ[𝓝 x]
      fun y => rhOriginCauchyTimeJet a k y ξ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hy]
    exact iteratedDeriv_rhOriginCauchy_eq_timeJet a k hξ hy
  exact (((hasDerivAt_rhOriginCauchyTimeJet a k hx hξ).congr_of_eventuallyEq he).differentiableAt).differentiableWithinAt

private theorem iteratedDeriv_cexp_real (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => Complex.exp (c * (x : ℂ))) =
      fun x : ℝ => c ^ n * Complex.exp (c * (x : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id x).ofReal_comp
    have h := (hx.const_mul c).cexp.const_mul (c ^ n)
    rw [h.deriv]
    simp only [pow_succ, mul_one]
    ring

/-- The scalar Cauchy-exponential product appearing in the upper right entry
of the relative matching factor satisfies the full derivative-order bound. -/
theorem exists_norm_iteratedDeriv_originCauchy_mul_cexp_le {a R : ℝ}
    (ha : -1 < a) (hR : 0 < R) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ c : ℂ, ‖c‖ ≤ R⁻¹ → ∀ x ∈ Ioc (0 : ℝ) (min R (Real.exp (-1))),
        ‖iteratedDeriv k (fun y : ℝ => rhOriginCauchy a y ξ * Complex.exp (c * (y : ℂ))) x‖ ≤
          C * rho a k x := by
  choose C hC hBounds using fun j => exists_norm_iteratedDeriv_rhOriginCauchy_le_rho_on_circle ha hR j
  let K (j : ℕ) : ℝ := (k.choose j : ℝ) * C j * ((R⁻¹) ^ (k - j) * Real.exp 1)
  let S := ∑ j ∈ Finset.range (k + 1), K j
  have hK (j : ℕ) : 0 ≤ K j := by
    have hcj := (hC j).le
    unfold K
    positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hK j
  refine ⟨S + 1, by linarith, ?_⟩
  intro ξ hξ hslit c hc x hx
  have hsmall : x ≤ Real.exp (-1) := hx.2.trans (min_le_right _ _)
  have hx₁ : x ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hxR := hx.2.trans (min_le_left _ _)
  have hw : ‖c * (x : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
    have h₁ := mul_le_mul_of_nonneg_right hc hx.1.le
    have h₂ := mul_le_mul_of_nonneg_left hxR (inv_nonneg.mpr hR.le)
    exact h₁.trans (h₂.trans_eq (inv_mul_cancel₀ hR.ne'))
  have hExp (j : ℕ) : ‖iteratedDeriv j (fun y : ℝ => Complex.exp (c * (y : ℂ))) x‖ ≤
      (R⁻¹) ^ j * Real.exp 1 := by
    rw [iteratedDeriv_cexp_real, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc _)
      ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hw))
      (norm_nonneg _) (by positivity)
  have hf : ContDiffAt ℝ k (fun x : ℝ => rhOriginCauchy a x ξ) x :=
    ((contDiffOn_rhOriginCauchy_time a hslit).contDiffAt (Ioi_mem_nhds hx.1)).of_le (by simp)
  have hg : ContDiffAt ℝ k (fun y : ℝ => Complex.exp (c * (y : ℂ))) x :=
    ((contDiffAt_const (c := c)).mul
      (Complex.ofRealCLM.contDiff.contDiffAt : ContDiffAt ℝ k (fun y : ℝ => (y : ℂ)) x)).cexp
  rw [iteratedDeriv_fun_mul hf hg]
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1),
        ‖(k.choose j : ℂ) * iteratedDeriv j (fun y : ℝ => rhOriginCauchy a y ξ) x *
          iteratedDeriv (k - j) (fun y : ℝ => Complex.exp (c * (y : ℂ))) x‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), K j * rho a k x := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hρ := rho_mono_index a hjk hx.1 hx₁
      have hf' := (hBounds j ξ hξ hslit x ⟨hx.1, hsmall⟩).trans
        (mul_le_mul_of_nonneg_left hρ (hC j).le)
      simp only [norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (k.choose j : ℝ) * (C j * rho a k x) * ((R⁻¹) ^ (k - j) * Real.exp 1) := by
          have hE := hExp (k - j)
          have hcj := (hC j).le
          have hr := rho_nonneg a k hx.1.le
          gcongr
        _ = K j * rho a k x := by unfold K; ring
    _ = S * rho a k x := by unfold S; rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (rho_nonneg a k hx.1.le)

private theorem iteratedDeriv_linear_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {x : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) : iteratedDeriv k (L ∘ f) x = L (iteratedDeriv k f x) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hf le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

private theorem iteratedDeriv_matrix_basis {f : ℝ → ℂ} {k : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ k f x) (E : RHMatrix) :
    iteratedDeriv k (fun y => f y • E) x = iteratedDeriv k f x • E := by
  let L : ℂ →L[ℝ] RHMatrix := (ContinuousLinearMap.id ℝ ℂ).smulRight E
  exact iteratedDeriv_linear_apply L hf

private def rhConjugator (A : RHMatrix) : RHMatrix →L[ℝ] RHMatrix :=
  (ContinuousLinearMap.mul ℝ RHMatrix).flip A.adjugate ∘L ((ContinuousLinearMap.mul ℝ RHMatrix) A)

private theorem rhConjugator_apply (A V : RHMatrix) : rhConjugator A V = A * V * A.adjugate := rfl

private theorem contDiffAt_cexp_real (c : ℂ) (k : ℕ) (x : ℝ) :
    ContDiffAt ℝ k (fun y : ℝ => Complex.exp (c * (y : ℂ))) x :=
  ((contDiffAt_const (c := c)).mul
    (Complex.ofRealCLM.contDiff.contDiffAt : ContDiffAt ℝ k (fun y : ℝ => (y : ℂ)) x)).cexp

private theorem norm_iteratedDeriv_cexp_real_le {c : ℂ} {x : ℝ} {k : ℕ} {R : ℝ}
    (hR : 0 < R) (hc : ‖c‖ ≤ R⁻¹) (hx : x ∈ Ioc (0 : ℝ) R) :
    ‖iteratedDeriv k (fun y : ℝ => Complex.exp (c * (y : ℂ))) x‖ ≤ (R⁻¹) ^ k * Real.exp 1 := by
  have hw : ‖c * (x : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
    exact (mul_le_mul_of_nonneg_right hc hx.1.le).trans
      ((mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne'))
  rw [iteratedDeriv_cexp_real, norm_mul, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc _)
    ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hw)) (norm_nonneg _) (by positivity)

theorem rhMatchingCore_eq_basis (f₀ f w : ℂ) : rhMatchingCore f₀ f w =
    Complex.exp w • (Matrix.single 0 0 1 : RHMatrix) +
    (f * Complex.exp (-w) - f₀ * Complex.exp w) • (Matrix.single 0 1 1 : RHMatrix) +
    Complex.exp (-w) • (Matrix.single 1 1 1 : RHMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhMatchingCore]

private theorem contDiffAt_rhMatchingCore {f : ℝ → ℂ} {x : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) (f₀ c : ℂ) :
    ContDiffAt ℝ k (fun y : ℝ => rhMatchingCore f₀ (f y) (c * (y : ℂ))) x := by
  have hp := contDiffAt_cexp_real c k x
  have hm := contDiffAt_cexp_real (-c) k x
  have hq := (hf.mul hm).sub ((contDiffAt_const (c := f₀)).mul hp)
  simpa only [rhMatchingCore_eq_basis, neg_mul] using
    ((hp.smul_const (Matrix.single 0 0 1 : RHMatrix)).add
      (hq.smul_const (Matrix.single 0 1 1 : RHMatrix))).add
      (hm.smul_const (Matrix.single 1 1 1 : RHMatrix))

private theorem exists_norm_iteratedDeriv_rhMatchingCore_le {a R : ℝ}
    (ha : -1 < a) (hR : 0 < R) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ c : ℂ, ‖c‖ ≤ R⁻¹ → ∀ x ∈ Ioc (0 : ℝ) (min R (Real.exp (-1))),
        ‖iteratedDeriv k (fun y : ℝ => rhMatchingCore (rhOriginCauchy a 0 ξ)
          (rhOriginCauchy a y ξ) (c * (y : ℂ))) x‖ ≤ C * rho a k x := by
  obtain ⟨C, hC, hB⟩ := exists_norm_iteratedDeriv_originCauchy_mul_cexp_le ha hR k
  obtain ⟨C₀, hC₀, hZero⟩ := exists_norm_rhOriginCauchy_zero_le_on_circle ha hR
  let D := R⁻¹ ^ k * Real.exp 1
  let E₁ : RHMatrix := Matrix.single 0 0 1
  let E₂ : RHMatrix := Matrix.single 0 1 1
  let E₃ : RHMatrix := Matrix.single 1 1 1
  let K := 1 + D * ‖E₁‖ + (C + C₀ * D) * ‖E₂‖ + D * ‖E₃‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro ξ hξ hslit c hc x hx
  let f (y : ℝ) := rhOriginCauchy a y ξ
  let p (y : ℝ) := Complex.exp (c * (y : ℂ))
  let m (y : ℝ) := Complex.exp ((-c) * (y : ℂ))
  let q (y : ℝ) := f y * m y - f 0 * p y
  have hf : ContDiffAt ℝ k f x :=
    ((contDiffOn_rhOriginCauchy_time a hslit).contDiffAt (Ioi_mem_nhds hx.1)).of_le (by simp)
  have hp : ContDiffAt ℝ k p x := contDiffAt_cexp_real c k x
  have hm : ContDiffAt ℝ k m x := contDiffAt_cexp_real (-c) k x
  have hq : ContDiffAt ℝ k q x := (hf.mul hm).sub ((contDiffAt_const (c := f 0)).mul hp)
  have hxR : x ∈ Ioc (0 : ℝ) R := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  have hc' : ‖-c‖ ≤ R⁻¹ := by rwa [norm_neg]
  have h1 : 1 ≤ rho a k x := rho_one_le a k hx.1.le
  have hdp : ‖iteratedDeriv k p x‖ ≤ D := norm_iteratedDeriv_cexp_real_le hR hc hxR
  have hdm : ‖iteratedDeriv k m x‖ ≤ D := norm_iteratedDeriv_cexp_real_le hR hc' hxR
  have hdq : ‖iteratedDeriv k q x‖ ≤ (C + C₀ * D) * rho a k x := by
    change ‖iteratedDeriv k (fun y => f y * m y - f 0 * p y) x‖ ≤ _
    rw [iteratedDeriv_fun_sub (hf.mul hm) ((contDiffAt_const (c := f 0)).mul hp),
      iteratedDeriv_const_mul (f 0) hp]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have hb := hB ξ hξ hslit (-c) hc' x hx
    refine (add_le_add hb (mul_le_mul (hZero ξ hξ hslit) hdp (norm_nonneg _) hC₀.le)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₀.le hD)]
  have he : (fun y : ℝ => rhMatchingCore (f 0) (f y) (c * (y : ℂ))) =
      fun y => p y • E₁ + q y • E₂ + m y • E₃ := by
    funext y
    simp only [rhMatchingCore_eq_basis, p, q, m, E₁, E₂, E₃, neg_mul]
  change ‖iteratedDeriv k (fun y : ℝ => rhMatchingCore (f 0) (f y) (c * (y : ℂ))) x‖ ≤ _
  rw [he, iteratedDeriv_fun_add ((hp.smul_const E₁).add (hq.smul_const E₂))
    (hm.smul_const E₃), iteratedDeriv_fun_add (hp.smul_const E₁) (hq.smul_const E₂),
    iteratedDeriv_matrix_basis hp, iteratedDeriv_matrix_basis hq, iteratedDeriv_matrix_basis hm]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  simp only [norm_smul]
  have hA := mul_le_mul_of_nonneg_right (hdp.trans (le_mul_of_one_le_right hD h1)) (norm_nonneg E₁)
  have hB := mul_le_mul_of_nonneg_right hdq (norm_nonneg E₂)
  have hC' := mul_le_mul_of_nonneg_right (hdm.trans (le_mul_of_one_le_right hD h1)) (norm_nonneg E₃)
  dsimp only [K]
  nlinarith [rho_nonneg a k hx.1.le]

/-- The actual time derivatives of the local relative factor satisfy (42)
with the equivalent majorant `rho`, uniformly on the slit matching circle. -/
theorem exists_norm_iteratedDeriv_rhLocalTheta_matchingJump_le {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hA : ContinuousOn A (Metric.sphere 0 R)) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ x ∈ Ioc (0 : ℝ) (min R (Real.exp (-1))),
        ‖iteratedDeriv k (fun y : ℝ =>
          rhQuotient (rhLocalTheta A a y ξ) (rhLocalTheta A a 0 ξ)) x‖ ≤ C * rho a k x := by
  have hAdjc : ContinuousOn (fun ξ => (A ξ).adjugate) (Metric.sphere 0 R) :=
    continuous_id.matrix_adjugate.comp_continuousOn hA
  have hcompact : IsCompact (Metric.sphere (0 : ℂ) R) := isCompact_sphere _ _
  obtain ⟨M, hM⟩ := (hcompact.image_of_continuousOn hA).isBounded.exists_norm_le
  obtain ⟨M', hM'⟩ := (hcompact.image_of_continuousOn hAdjc).isBounded.exists_norm_le
  obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_rhMatchingCore_le ha hR k
  refine ⟨max M 1 * C * max M' 1, by positivity, ?_⟩
  intro ξ hξ hslit x hx
  let B (y : ℝ) := rhMatchingCore (rhOriginCauchy a 0 ξ) (rhOriginCauchy a y ξ) (ξ⁻¹ * (y : ℂ))
  have hf : ContDiffAt ℝ k (fun y : ℝ => rhOriginCauchy a y ξ) x :=
    ((contDiffOn_rhOriginCauchy_time a hslit).contDiffAt (Ioi_mem_nhds hx.1)).of_le (by simp)
  have hB : ContDiffAt ℝ k B x := contDiffAt_rhMatchingCore hf _ _
  have hEq : (fun y : ℝ => rhQuotient (rhLocalTheta A a y ξ) (rhLocalTheta A a 0 ξ)) =
      rhConjugator (A ξ) ∘ B := by
    funext y
    rw [rhLocalTheta_jump_eq_conj a y (Complex.slitPlane_ne_zero hslit), Function.comp_apply,
      rhConjugator_apply]
    simp only [B, div_eq_mul_inv, mul_comm (↑y : ℂ) ξ⁻¹]
  have hnorm : ‖ξ‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hξ
  have hc : ‖ξ⁻¹‖ ≤ R⁻¹ := by rw [norm_inv, hnorm]
  have hAZ : ‖A ξ‖ ≤ max M 1 := (hM _ ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  have hAD : ‖(A ξ).adjugate‖ ≤ max M' 1 := (hM' _ ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  have hNorm : ‖iteratedDeriv k (rhConjugator (A ξ) ∘ B) x‖ =
      ‖A ξ * iteratedDeriv k B x * (A ξ).adjugate‖ :=
    congrArg (fun V : RHMatrix => ‖V‖) ((iteratedDeriv_linear_apply (rhConjugator (A ξ)) hB).trans
      (rhConjugator_apply _ _))
  rw [hEq, hNorm]
  calc
    _ ≤ ‖A ξ‖ * ‖iteratedDeriv k B x‖ * ‖(A ξ).adjugate‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ max M 1 * (C * rho a k x) * max M' 1 := by
      have hC' := hBound ξ hξ hslit ξ⁻¹ hc x hx
      have hr := rho_nonneg a k hx.1.le
      gcongr
    _ = _ := by ring

/-- The noninteger Bessel matching jump has the positive-time derivative
bounds (42) on the slit matching circle, with one prefactor for every order. -/
theorem exists_norm_iteratedDeriv_besselThetaNoninteger_matchingJump_le {a R : ℝ}
    (ha : -1 < a) (hSin : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0)
    (hR : 0 < R) (hR₁ : R < 1) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      (∀ ξ ∈ Metric.ball 0 1, (A ξ).det = 1) ∧ ∀ k : ℕ, ∃ C > (0 : ℝ),
        ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
          ∀ x ∈ Ioc (0 : ℝ) (min R (Real.exp (-1))),
            ‖iteratedDeriv k (fun y : ℝ => rhQuotient
              (rhLocalTheta A a y ξ) (besselThetaNoninteger a ξ)) x‖ ≤ C * rho a k x := by
  obtain ⟨A, hA, hdet, he⟩ := exists_besselThetaNoninteger_eq_rhLocalTheta ha hSin
  have hsub : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro ξ hξ
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hξ]
  refine ⟨A, hA, hdet, fun k => ?_⟩
  obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_rhLocalTheta_matchingJump_le
    ha hR (hA.continuousOn.mono hsub) k
  refine ⟨C, hC, fun ξ hξ hslit x hx => ?_⟩
  rw [he ξ ⟨hsub hξ, hslit⟩]
  exact hBound ξ hξ hslit x hx

end
end PainleveOrthogonalSymplectic
