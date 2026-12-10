module

public import PainleveOrthogonalSymplectic.BesselKIntegralExpansion
public import PainleveOrthogonalSymplectic.BesselKCandidateComparison
public import PainleveOrthogonalSymplectic.BesselICentralBounds
public import PainleveOrthogonalSymplectic.BesselSectorAssembly
import Mathlib.Tactic

/-! Continuation of the positive-real Hankel representation into the two outer sectors. -/

open Filter Set
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The open sector in which the gamma-weighted integral is holomorphic. -/
def kHankelDomain : Set ℂ := {z | 1 < ‖z‖ ∧ -‖z‖ / 2 < z.re}

theorem isOpen_kHankelDomain : IsOpen kHankelDomain :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt (by fun_prop) Complex.continuous_re)

private theorem cos_two_thirds_pi : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

theorem mem_kHankelDomain_iff {z : ℂ} : z ∈ kHankelDomain ↔ 1 < ‖z‖ ∧ |z.arg| < 2 * Real.pi / 3 := by
  have hπ := Real.pi_pos
  change (_ ∧ _) ↔ _
  constructor
  · rintro ⟨hn, hr⟩
    refine ⟨hn, ?_⟩
    by_contra! ha
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 2 * Real.pi / 3)
      (Complex.abs_arg_le_pi z) ha
    rw [Real.cos_abs, cos_two_thirds_pi] at hc
    have hm := mul_le_mul_of_nonneg_left hc (norm_nonneg z)
    rw [Complex.norm_mul_cos_arg] at hm
    linarith
  · rintro ⟨hn, ha⟩
    refine ⟨hn, ?_⟩
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg z.arg) (by linarith : 2 * Real.pi / 3 ≤ Real.pi) ha
    rw [Real.cos_abs, cos_two_thirds_pi] at hc
    have hm := mul_lt_mul_of_pos_left hc (zero_lt_one.trans hn)
    rw [Complex.norm_mul_cos_arg] at hm
    linarith

theorem kHankelDomain_subset_slitPlane : kHankelDomain ⊆ Complex.slitPlane := by
  intro z hz
  obtain ⟨hn, ha⟩ := mem_kHankelDomain_iff.mp hz
  refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, norm_pos_iff.mp (zero_lt_one.trans hn)⟩
  have hπ := Real.pi_pos
  exact (lt_of_le_of_lt (le_abs_self _) (ha.trans (by linarith))).ne

theorem isPreconnected_kHankelDomain : IsPreconnected kHankelDomain := by
  let S := Ioi (1 : ℝ) ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let f (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have he : f '' S = kHankelDomain := by
    ext z
    rw [mem_kHankelDomain_iff]
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      change 1 < r at hr
      have hθ' : -2 * Real.pi / 3 < θ ∧ θ < 2 * Real.pi / 3 := hθ
      have hπ := Real.pi_pos
      have hr₀ : 0 < r := zero_lt_one.trans hr
      refine ⟨?_, ?_⟩
      · simpa [f, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr₀.le] using hr
      · dsimp [f]
        have hθ'' : θ ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
          constructor <;> linarith [hθ'.1, hθ'.2]
        rw [Complex.arg_real_mul _ hr₀, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr hθ'']
        exact abs_lt.mpr ⟨by linarith [hθ'.1], hθ'.2⟩
    · rintro ⟨hn, ha⟩
      exact ⟨(‖z‖, z.arg), ⟨hn, ⟨by linarith [(abs_lt.mp ha).1], (abs_lt.mp ha).2⟩⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
  rw [← he]
  exact ((convex_Ioi (1 : ℝ)).prod (convex_Ioo _ _)).isPreconnected.image _ hf.continuousOn

theorem analyticOnNhd_besselNormalizedKArgument (a : ℝ) :
    AnalyticOnNhd ℂ (besselNormalizedKArgument a) Complex.slitPlane := by
  intro z hz
  unfold besselNormalizedKArgument
  have hs : AnalyticAt ℂ (fun u : ℂ => u ^ (1 / 2 : ℂ)) z :=
    analyticAt_id.cpow analyticAt_const hz
  have he : AnalyticAt ℂ Complex.exp z := analyticAt_id.cexp
  exact (hs.mul he).div_const.mul (analyticAt_besselModelK a hz)

private theorem besselNormalizedKArgument_eq_laplace_ofReal {a x : ℝ} (hx : 0 < x)
    (h : besselModelK a (x : ℂ) = (kRealBesselKIntegral |a| x : ℂ)) :
    besselNormalizedKArgument a (x : ℂ) = kLaplaceIntegral (|a| - 1 / 2) (x : ℂ) := by
  have hc : besselInverseSqrtTwo * (Real.sqrt Real.pi : ℂ) = (Real.sqrt (Real.pi / 2) : ℂ) := by
    rw [besselInverseSqrtTwo, ← Complex.ofReal_mul, Real.sqrt_div Real.pi_pos.le]
    congr 1
    ring
  rw [besselNormalizedKArgument, h, hc, kLaplaceIntegral_ofReal hx]
  rw [← show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, ← Complex.ofReal_cpow hx.le,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul]
  congr 1
  have hγ : |a| - 1 / 2 + 1 = |a| + 1 / 2 := by ring
  have hq : x ^ (-(1 / 2 : ℝ)) = (x ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hx.le _
  have hx₀ := (Real.rpow_pos_of_pos hx (1 / 2)).ne'
  have hπ := (Real.sqrt_pos.2 (by positivity : 0 < Real.pi / 2)).ne'
  rw [hγ, kRealBesselKIntegral, kRealPrefactor, hq, Real.exp_neg]
  field_simp [Real.exp_ne_zero x]

/-- Equality on the positive tail determines analytic functions on the Hankel sector. -/
theorem eqOn_kHankelDomain_of_positive_tail {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f kHankelDomain) (hg : AnalyticOnNhd ℂ g kHankelDomain)
    (h : ∀ x > (1 : ℝ), f (x : ℂ) = g (x : ℂ)) : EqOn f g kHankelDomain := by
  have hCenter : (2 : ℂ) ∈ kHankelDomain := by norm_num [kHankelDomain]
  have hClosure : (2 : ℂ) ∈ closure ({z | f z = g z} \ {(2 : ℂ)}) := by
    have ht : Tendsto (fun n : ℕ => ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (2 : ℂ)) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 2).ofReal
    apply mem_closure_of_tendsto ht
    apply Eventually.of_forall
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨h _ (by linarith), ?_⟩
    simp only [Set.mem_singleton_iff]
    intro heq
    have heq' := congrArg Complex.re heq
    have heq' : (2 : ℝ) + 1 / ((n : ℝ) + 1) = 2 := by
      simpa only [Complex.ofReal_re, show (2 : ℂ).re = 2 by norm_num] using heq'
    linarith
  exact hf.eqOn_of_preconnected_of_mem_closure hg isPreconnected_kHankelDomain hCenter hClosure

/-- The positive-real identification suffices for the exact principal-branch
Hankel integral on the whole sector needed by (34). -/
theorem besselNormalizedKArgument_eq_laplace {a : ℝ}
    (h : ∀ x > (1 : ℝ), besselModelK a (x : ℂ) = (kRealBesselKIntegral |a| x : ℂ)) :
    EqOn (besselNormalizedKArgument a) (kLaplaceIntegral (|a| - 1 / 2)) kHankelDomain :=
  eqOn_kHankelDomain_of_positive_tail
    ((analyticOnNhd_besselNormalizedKArgument a).mono kHankelDomain_subset_slitPlane)
    (analyticOnNhd_kLaplaceIntegral (by linarith [abs_nonneg a]))
    (fun x hx => besselNormalizedKArgument_eq_laplace_ofReal (zero_lt_one.trans hx) (h x hx))

/-- Actual K value remainder on the open sector, once the positive-real
identification has been verified. Constants are uniform up to the sector edges. -/
theorem besselNormalizedKArgument_remainder_of_positiveIdentification {a : ℝ}
    (h : ∀ x > (1 : ℝ), besselModelK a (x : ℂ) = (kRealBesselKIntegral |a| x : ℂ)) :
    ∃ C > 0, ∀ z ∈ kHankelDomain,
      ‖besselNormalizedKArgument a z - besselHankelPolynomial a z⁻¹‖ ≤ C * ‖z⁻¹‖ ^ 5 := by
  obtain ⟨C, hC, hbd⟩ := kLaplaceIntegral_abs_order_uniform_remainder a 5
  refine ⟨C, hC, fun z hz => ?_⟩
  obtain ⟨hn, ha⟩ := mem_kHankelDomain_iff.mp hz
  have hb := hbd z ha.le hn.le
  rw [besselNormalizedKArgument_eq_laplace h hz]
  simpa only [besselHankelPolynomial, besselHankelCoefficient, inv_pow, div_eq_mul_inv, norm_inv] using hb

/-- Positive-real identification of the actual model K and its derivative at
noninteger order, with the growing-column estimates supplied by the Poisson proof. -/
theorem kRealBesselKIntegral_eq_modelK {a x : ℝ} (ha : -1 < a)
    (hs : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) (hx : 1 < x) :
    (kRealBesselKIntegral |a| x : ℂ) = besselModelK a (x : ℂ) ∧
      ((deriv (kRealBesselKIntegral |a|) x : ℝ) : ℂ) = deriv (besselModelK a) (x : ℂ) :=
  kRealBesselKIntegral_eq_modelK_of_I_halfLine (fun _ hν => tendsto_besselNormalizedIArgument_positive hν)
    ha hs hx

/-- The actual noninteger-order model K has the checked uniform value
remainder in the sector needed for the central and rotated columns. -/
theorem besselNormalizedKArgument_remainder_noninteger {a : ℝ} (ha : -1 < a)
    (hs : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) :
    ∃ C > 0, ∀ z ∈ kHankelDomain,
      ‖besselNormalizedKArgument a z - besselHankelPolynomial a z⁻¹‖ ≤ C * ‖z⁻¹‖ ^ 5 :=
  besselNormalizedKArgument_remainder_of_positiveIdentification
    (fun _ hx => (kRealBesselKIntegral_eq_modelK ha hs hx).1.symm)

private theorem besselSin_order_succ (s : ℂ) :
    Complex.sin ((Real.pi : ℂ) * (s + 1)) = -Complex.sin ((Real.pi : ℂ) * s) := by
  rw [mul_add, mul_one, Complex.sin_add, Complex.sin_pi, Complex.cos_pi]
  ring

private theorem besselModelK_eq_noninteger {a : ℝ} (hs : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) :
    besselModelK a = besselKNoninteger a := by
  have hn : ¬ isNonnegativeInteger a := by
    rintro ⟨n, rfl⟩
    apply hs
    rw [Complex.ofReal_natCast, mul_comm, Complex.sin_nat_mul_pi]
  rw [besselModelK, dite_eq_right hn]

private theorem deriv_besselKNoninteger_order_succ (s : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (besselKNoninteger s) z = s / z * besselKNoninteger s z - besselKNoninteger (s + 1) z := by
  have hRec := besselI_contiguous (-s - 1) (Complex.slitPlane_ne_zero hz)
  rw [show -s - 1 + 1 = -s by ring, show -s - 1 + 2 = 1 - s by ring] at hRec
  have hD := (((hasDerivAt_besselI (-s) hz).sub (hasDerivAt_besselI s hz)).const_mul
    ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s)))).deriv
  change deriv (besselKNoninteger s) z = _ at hD
  rw [hD, besselKNoninteger, besselKNoninteger, besselSin_order_succ,
    show -(s + 1) = -s - 1 by ring, hRec, show -s + 1 = 1 - s by ring]
  ring

/-- The adjacent-order argument derivative identity for the actual noninteger `K`. -/
theorem deriv_besselModelK_order_succ_noninteger {a : ℝ} {z : ℂ}
    (hs : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) (hz : z ∈ Complex.slitPlane) :
    deriv (besselModelK a) z = (a : ℂ) / z * besselModelK a z - besselModelK (a + 1) z := by
  have hs₁ : Complex.sin ((Real.pi : ℂ) * ((a + 1 : ℝ) : ℂ)) ≠ 0 := by
    push_cast
    rw [besselSin_order_succ]
    exact neg_ne_zero.mpr hs
  rw [besselModelK_eq_noninteger hs, besselModelK_eq_noninteger hs₁,
    deriv_besselKNoninteger_order_succ _ hz]
  push_cast
  rfl

/-- The normalized negative argument derivative of the noninteger model K
is an exact combination of its two adjacent normalized values. -/
theorem besselNormalizedNegKDerivArgument_eq_adjacent {a : ℝ} {z : ℂ}
    (hs : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) (hz : z ∈ Complex.slitPlane) :
    besselNormalizedNegKDerivArgument a z =
      besselNormalizedKArgument (a + 1) z - (a : ℂ) * z⁻¹ * besselNormalizedKArgument a z := by
  unfold besselNormalizedNegKDerivArgument besselNormalizedKArgument
  rw [deriv_besselModelK_order_succ_noninteger hs hz]
  ring

/-- The derivative has the same uniform order-five error as its two adjacent
normalized values when it satisfies the adjacent-order formula. -/
theorem besselNormalizedNegKDerivArgument_remainder_of_adjacent {a : ℝ}
    (hD : ∀ z ∈ kHankelDomain, besselNormalizedNegKDerivArgument a z =
      besselNormalizedKArgument (a + 1) z - (a : ℂ) * z⁻¹ * besselNormalizedKArgument a z)
    (hK : ∃ C > 0, ∀ z ∈ kHankelDomain,
      ‖besselNormalizedKArgument a z - besselHankelPolynomial a z⁻¹‖ ≤ C * ‖z⁻¹‖ ^ 5)
    (hK₁ : ∃ C > 0, ∀ z ∈ kHankelDomain,
      ‖besselNormalizedKArgument (a + 1) z - besselHankelPolynomial (a + 1) z⁻¹‖ ≤ C * ‖z⁻¹‖ ^ 5) :
    ∃ C > 0, ∀ z ∈ kHankelDomain,
      ‖besselNormalizedNegKDerivArgument a z - besselHankelDerivativePolynomial a z⁻¹‖ ≤ C * ‖z⁻¹‖ ^ 5 := by
  obtain ⟨C₀, hC₀, h₀⟩ := hK
  obtain ⟨C₁, hC₁, h₁⟩ := hK₁
  let C := C₁ + ‖(a : ℂ)‖ * C₀ + ‖(a : ℂ) * besselHankelCoefficient a 4‖
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro z hz
  have hv : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz.1.le
  have h := norm_besselScalarAdjacent_error_le (c := -(a : ℂ)) hv hC₀.le (h₁ z hz) (h₀ z hz)
  simp only [neg_mul, ← sub_eq_add_neg, norm_neg] at h
  rw [← hD z hz,
    besselHankelPolynomial_decaying_derivative] at h
  let F := besselNormalizedNegKDerivArgument a z
  let P := besselHankelDerivativePolynomial a z⁻¹
  let E := (a : ℂ) * besselHankelCoefficient a 4 * (z⁻¹) ^ 5
  calc
    ‖F - P‖ ≤ ‖F - (P - E)‖ + ‖E‖ := by
      rw [show F - P = (F - (P - E)) - E by abel]
      exact norm_sub_le _ _
    _ ≤ C * ‖z⁻¹‖ ^ 5 := by
      unfold E C
      rw [norm_mul, norm_pow, add_mul]
      exact add_le_add h le_rfl

/-- The actual noninteger-order negative argument derivative has the same
uniform order-five error as its two adjacent normalized values. -/
theorem besselNormalizedNegKDerivArgument_remainder_noninteger {a : ℝ} (ha : -1 < a)
    (hs : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) :
    ∃ C > 0, ∀ z ∈ kHankelDomain,
      ‖besselNormalizedNegKDerivArgument a z - besselHankelDerivativePolynomial a z⁻¹‖ ≤ C * ‖z⁻¹‖ ^ 5 := by
  have hs₁ : Complex.sin ((Real.pi : ℂ) * ((a + 1 : ℝ) : ℂ)) ≠ 0 := by
    push_cast
    rw [besselSin_order_succ]
    exact neg_ne_zero.mpr hs
  exact besselNormalizedNegKDerivArgument_remainder_of_adjacent
    (fun _ hz => besselNormalizedNegKDerivArgument_eq_adjacent hs (kHankelDomain_subset_slitPlane hz))
    (besselNormalizedKArgument_remainder_noninteger ha hs)
    (besselNormalizedKArgument_remainder_noninteger (by linarith : -1 < a + 1) hs₁)

/-- Equation (34) for every noninteger admissible shape, with the actual
sector factors of (33) and the exact coefficient in the paper. -/
theorem besselZeroUniformExpansion_noninteger {a : ℝ} (ha : -1 < a)
    (hs : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) : BesselZeroUniformExpansion a := by
  obtain ⟨Rᵢ, Cᵢ, _, hCᵢ, hI⟩ := exists_besselNormalizedIArgument_central_bound_all ha
  obtain ⟨Rⱼ, Cⱼ, _, _, hJ⟩ := exists_besselNormalizedIDerivArgument_central_bound ha
  obtain ⟨Cₖ, _, hK⟩ := besselNormalizedKArgument_remainder_noninteger ha hs
  obtain ⟨Cₗ, _, hL⟩ := besselNormalizedNegKDerivArgument_remainder_noninteger ha hs
  let R := max 2 (max Rᵢ Rⱼ)
  let C := max (max Cᵢ Cⱼ) (max Cₖ Cₗ)
  have hR : 0 < R := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  have hC : 0 < C := hCᵢ.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine besselZeroUniformExpansion_of_scalar (besselScalarUniformExpansion_of_sector_bounds ha hR hC ?_ ?_ ?_ ?_)
  · intro z hRz hz
    have hRi : Rᵢ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    exact (hI z hz (hRi.trans hRz)).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · intro z hRz hz
    have hRj : Rⱼ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    exact (hJ z hz (hRj.trans hRz)).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  · intro z hRz hz
    have hzD : z ∈ kHankelDomain := ⟨(by norm_num : (1 : ℝ) < 2).trans_le ((le_max_left _ _).trans hRz), hz⟩
    exact (hK z hzD).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · intro z hRz hz
    have hzD : z ∈ kHankelDomain := ⟨(by norm_num : (1 : ℝ) < 2).trans_le ((le_max_left _ _).trans hRz), hz⟩
    exact (hL z hzD).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))

end PainleveOrthogonalSymplectic
