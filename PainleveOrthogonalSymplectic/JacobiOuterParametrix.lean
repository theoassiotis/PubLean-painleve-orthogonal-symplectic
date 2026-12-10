module

public import PainleveOrthogonalSymplectic.RHOriginJump
public import PainleveOrthogonalSymplectic.RHLocalMatching
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-! The time-independent Jacobi outer problem of Chen–Chen–Fan, (57)–(58).
Source: Chen–Chen–Fan, Studies in Applied Mathematics 143 (2019), pp.13–14,
(57)–(58), https://doi.org/10.1111/sapm.12259. The sentence following
(58) prints D₊D₋=w, while the displayed inverse factor (58) gives w⁻¹.
Their displayed D is the reciprocal Szegő factor: its boundary product is
w⁻¹. The matrix formula (57), with D on the right, has the literal jump
[[0,w],[-w⁻¹,0]]. No restriction beyond real endpoint exponents is needed
for this outer problem. Endpoint estimates retain the diagonal weight powers. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The complement of the closed real interval [0,1]. -/
def jacobiOuterDomain : Set ℂ := {z | z.im ≠ 0 ∨ z.re < 0 ∨ 1 < z.re}

/-- Exact agreement with the usual off-cut predicate used by the finite FIK problem. -/
theorem mem_jacobiOuterDomain_iff {z : ℂ} : z ∈ jacobiOuterDomain ↔
    ∀ x ∈ Icc (0 : ℝ) 1, z ≠ (x : ℂ) := by
  constructor
  · intro hz x hx hEq
    rcases hz with hi | hr | hr
    · exact hi (by simp [hEq])
    · have : z.re = x := by simp [hEq]
      linarith [hx.1]
    · have : z.re = x := by simp [hEq]
      linarith [hx.2]
  · intro h
    by_contra hz
    change ¬ (z.im ≠ 0 ∨ z.re < 0 ∨ 1 < z.re) at hz
    push_neg at hz
    apply h z.re ⟨hz.2.1, hz.2.2⟩
    apply Complex.ext
    · simp
    · simpa using hz.1

/-- A single rational coordinate carries precisely the required finite cut. -/
def jacobiOuterRatio (z : ℂ) : ℂ := 1 - z⁻¹

/-- Principal square and fourth roots of (z−1)/z. Their cuts are [0,1]. -/
def jacobiOuterRoot (z : ℂ) : ℂ := (jacobiOuterRatio z) ^ (1 / 2 : ℂ)
def jacobiOuterQuarter (z : ℂ) : ℂ := (jacobiOuterRatio z) ^ (1 / 4 : ℂ)

/-- Displayed inverse-Szegő factor (58), in the uniformizing root coordinate. -/
def jacobiInverseSzego (a b : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((a : ℂ) * Complex.log (1 + jacobiOuterRoot z) +
    (b : ℂ) * Complex.log (1 + (jacobiOuterRoot z)⁻¹))

/-- Its normalization is 2^(a+b). -/
def jacobiInverseSzegoInfinity (a b : ℝ) : ℂ :=
  Complex.exp (((a + b : ℝ) : ℂ) * (Real.log 2 : ℂ))

/-- M⁻¹ diag(u⁻¹,u) M for M=(I+iσ₁)/sqrt(2), written entrywise. -/
def jacobiOuterCore (u : ℂ) : RHMatrix :=
  !![(u⁻¹ + u) / 2, Complex.I * (u⁻¹ - u) / 2;
    Complex.I * (u - u⁻¹) / 2, (u⁻¹ + u) / 2]

/-- Literal normalized outer matrix (57), in the paper's inverse-Szegő convention. -/
def jacobiOuterParametrix (a b : ℝ) (z : ℂ) : RHMatrix :=
  rhDiagonal (jacobiInverseSzegoInfinity a b)⁻¹ (jacobiInverseSzegoInfinity a b) *
    jacobiOuterCore (jacobiOuterQuarter z) *
    rhDiagonal (jacobiInverseSzego a b z) (jacobiInverseSzego a b z)⁻¹

/-- The requested interval jump, oriented from 0 to 1 with upper positive trace. -/
def jacobiOuterJump (w : ℂ) : RHMatrix := !![0, w; -w⁻¹, 0]

theorem jacobiOuterDomain_ne_zero {z : ℂ} (hz : z ∈ jacobiOuterDomain) : z ≠ 0 := by
  intro h
  subst z
  norm_num [jacobiOuterDomain] at hz

theorem jacobiOuterDomain_ne_one {z : ℂ} (hz : z ∈ jacobiOuterDomain) : z ≠ 1 := by
  intro h
  subst z
  norm_num [jacobiOuterDomain] at hz

theorem jacobiOuterRatio_eq (z : ℂ) (hz : z ≠ 0) : jacobiOuterRatio z = (z - 1) / z := by
  unfold jacobiOuterRatio
  field_simp

theorem jacobiOuterRatio_mem_slit {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    jacobiOuterRatio z ∈ Complex.slitPlane := by
  have hz₀ := jacobiOuterDomain_ne_zero hz
  have hnorm : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz₀
  have hIm : (jacobiOuterRatio z).im = z.im / Complex.normSq z := by
    simp [jacobiOuterRatio, Complex.inv_im, neg_div]
  rcases hz with hi | hr | hr
  · exact Or.inr (by rw [hIm]; exact div_ne_zero hi hnorm.ne')
  · apply Or.inl
    simp only [jacobiOuterRatio, Complex.sub_re, Complex.one_re, Complex.inv_re]
    have : z.re / Complex.normSq z < 0 := div_neg_of_neg_of_pos hr hnorm
    linarith
  · by_cases hi : z.im = 0
    · apply Or.inl
      have hRe : 0 < z.re := zero_lt_one.trans hr
      have hSq : Complex.normSq z = z.re ^ 2 := by simp [Complex.normSq_apply, hi, pow_two]
      simp only [jacobiOuterRatio, Complex.sub_re, Complex.one_re, Complex.inv_re, hSq]
      apply sub_pos.mpr
      apply (div_lt_iff₀ (sq_pos_of_pos hRe)).mpr
      nlinarith
    · exact Or.inr (by rw [hIm]; exact div_ne_zero hi hnorm.ne')

theorem jacobiOuterRatio_ne_zero {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    jacobiOuterRatio z ≠ 0 := Complex.slitPlane_ne_zero (jacobiOuterRatio_mem_slit hz)

theorem jacobiOuterRoot_ne_zero {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    jacobiOuterRoot z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (jacobiOuterRatio_ne_zero hz))

theorem jacobiOuterQuarter_ne_zero {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    jacobiOuterQuarter z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (jacobiOuterRatio_ne_zero hz))

theorem analyticAt_jacobiOuterRatio {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ jacobiOuterRatio z := analyticAt_const.sub (analyticAt_id.inv hz)

theorem analyticAt_jacobiOuterRoot {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    AnalyticAt ℂ jacobiOuterRoot z :=
  (analyticAt_jacobiOuterRatio (jacobiOuterDomain_ne_zero hz)).cpow analyticAt_const
    (jacobiOuterRatio_mem_slit hz)

theorem analyticAt_jacobiOuterQuarter {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    AnalyticAt ℂ jacobiOuterQuarter z :=
  (analyticAt_jacobiOuterRatio (jacobiOuterDomain_ne_zero hz)).cpow analyticAt_const
    (jacobiOuterRatio_mem_slit hz)

theorem jacobiOuterRoot_re_pos {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    0 < (jacobiOuterRoot z).re := by
  have hs := jacobiOuterRatio_mem_slit hz
  have hp : 0 < ‖jacobiOuterRatio z‖ + (jacobiOuterRatio z).re := by
    rcases hs with hr | hi
    · linarith [norm_nonneg (jacobiOuterRatio z)]
    · have h := Complex.abs_re_lt_norm.mpr hi
      linarith [le_abs_self (jacobiOuterRatio z).re, neg_abs_le (jacobiOuterRatio z).re]
  unfold jacobiOuterRoot
  rw [show (1 / 2 : ℂ) = 2⁻¹ by norm_num]
  rw [Complex.cpow_inv_two_re]
  exact Real.sqrt_pos.mpr (by linarith)

theorem analyticAt_jacobiInverseSzego (a b : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    AnalyticAt ℂ (jacobiInverseSzego a b) z := by
  have hQ := analyticAt_jacobiOuterRoot hz
  have hQ₀ := jacobiOuterRoot_ne_zero hz
  have hRe := jacobiOuterRoot_re_pos hz
  have hInvRe : 0 < ((jacobiOuterRoot z)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hRe (Complex.normSq_pos.mpr hQ₀)
  exact ((analyticAt_const.mul ((analyticAt_const.add hQ).clog (Or.inl (by simpa using add_pos zero_lt_one hRe)))).add
    (analyticAt_const.mul ((analyticAt_const.add (hQ.inv hQ₀)).clog (Or.inl (by simpa using add_pos zero_lt_one hInvRe))))).cexp

@[simp] theorem jacobiInverseSzego_ne_zero (a b : ℝ) (z : ℂ) : jacobiInverseSzego a b z ≠ 0 :=
  Complex.exp_ne_zero _
@[simp] theorem jacobiInverseSzegoInfinity_ne_zero (a b : ℝ) : jacobiInverseSzegoInfinity a b ≠ 0 :=
  Complex.exp_ne_zero _

theorem det_jacobiOuterCore {u : ℂ} (hu : u ≠ 0) : (jacobiOuterCore u).det = 1 := by
  rw [jacobiOuterCore, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hu]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The fourth-root relation u₊=i u₋ gives the constant normalized jump. -/
theorem jacobiOuterCore_jump {u : ℂ} (hu : u ≠ 0) :
    jacobiOuterCore (Complex.I * u) = jacobiOuterCore u * jacobiOuterJump 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobiOuterCore, jacobiOuterJump, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hu]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

theorem det_jacobiOuterParametrix (a b : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    (jacobiOuterParametrix a b z).det = 1 := by
  simp only [jacobiOuterParametrix, Matrix.det_mul, det_rhDiagonal,
    det_jacobiOuterCore (jacobiOuterQuarter_ne_zero hz)]
  rw [inv_mul_cancel₀ (jacobiInverseSzegoInfinity_ne_zero a b),
    mul_inv_cancel₀ (jacobiInverseSzego_ne_zero a b z)]
  ring

theorem analyticAt_jacobiOuterCore_comp {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hn : f z ≠ 0) : AnalyticAt ℂ (fun z => jacobiOuterCore (f z)) z := by
  have he : (fun z => jacobiOuterCore (f z)) = fun z =>
      (((f z)⁻¹ + f z) / 2) • (1 : RHMatrix) +
        (Complex.I * ((f z)⁻¹ - f z) / 2) • jacobiOuterJump 1 := by
    funext z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jacobiOuterCore, jacobiOuterJump]
    ring
  rw [he]
  exact ((((hf.inv hn).add hf).div_const).smul analyticAt_const).add
    (((analyticAt_const.mul ((hf.inv hn).sub hf)).div_const).smul analyticAt_const)

theorem analyticAt_jacobiOuterParametrix (a b : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    AnalyticAt ℂ (jacobiOuterParametrix a b) z := by
  have hCore := analyticAt_jacobiOuterCore_comp (analyticAt_jacobiOuterQuarter hz)
    (jacobiOuterQuarter_ne_zero hz)
  have hD := analyticAt_jacobiInverseSzego a b hz
  exact (analyticAt_const.mul hCore).mul
    (analyticAt_rhDiagonal_comp hD (hD.inv (jacobiInverseSzego_ne_zero a b z)))

/-- Scalar product data suffice for the exact weighted interval jump. -/
theorem jacobiOuter_boundary_jump {u dp dm di w : ℂ}
    (hu : u ≠ 0) (_hp : dp ≠ 0) (hm : dm ≠ 0) (hw : w ≠ 0)
    (hProduct : dp * dm = w⁻¹) :
    rhDiagonal di⁻¹ di * jacobiOuterCore (Complex.I * u) * rhDiagonal dp dp⁻¹ =
      (rhDiagonal di⁻¹ di * jacobiOuterCore u * rhDiagonal dm dm⁻¹) * jacobiOuterJump w := by
  have hd : dp = (w * dm)⁻¹ := by
    apply (mul_right_cancel₀ (mul_ne_zero hw hm))
    rw [inv_mul_cancel₀ (mul_ne_zero hw hm)]
    calc
      dp * (w * dm) = (dp * dm) * w := by ring
      _ = 1 := by rw [hProduct, inv_mul_cancel₀ hw]
  rw [jacobiOuterCore_jump hu]
  subst dp
  have hInner : jacobiOuterJump 1 * rhDiagonal (w * dm)⁻¹ ((w * dm)⁻¹)⁻¹ =
      rhDiagonal dm dm⁻¹ * jacobiOuterJump w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jacobiOuterJump, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp
  simp only [mul_assoc]
  rw [hInner]

private theorem jacobiOuterRatio_im (z : ℂ) :
    (jacobiOuterRatio z).im = z.im / Complex.normSq z := by
  simp [jacobiOuterRatio, Complex.inv_im, neg_div]

/-- The Möbius coordinate preserves each half-plane, so the side convention
on the interval is exactly the usual side convention on the negative axis. -/
theorem jacobiOuterRatio_boundary {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto jacobiOuterRatio (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝[{z : ℂ | 0 < z.im}] (-(((1 - x) / x : ℝ) : ℂ))) ∧
    Tendsto jacobiOuterRatio (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝[{z : ℂ | z.im < 0}] (-(((1 - x) / x : ℝ) : ℂ))) := by
  have hx₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hVal : jacobiOuterRatio (x : ℂ) = -(((1 - x) / x : ℝ) : ℂ) := by
    unfold jacobiOuterRatio
    push_cast
    field_simp
    ring
  have hCont := (analyticAt_jacobiOuterRatio hx₀).continuousAt.tendsto
  rw [hVal] at hCont
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hCont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [jacobiOuterRatio_im]
    have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
    exact div_pos hz (Complex.normSq_pos.mpr hz₀)
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hCont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [jacobiOuterRatio_im]
    have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
    exact div_neg_of_neg_of_pos hz (Complex.normSq_pos.mpr hz₀)

/-- Actual full traces of every principal power of the cut coordinate. -/
theorem jacobiOuterPower_boundary {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (c : ℂ) :
    Tendsto (fun z => (jacobiOuterRatio z) ^ c) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 (Complex.exp (((Real.log ((1 - x) / x) : ℂ) + (Real.pi : ℂ) * Complex.I) * c))) ∧
    Tendsto (fun z => (jacobiOuterRatio z) ^ c) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝 (Complex.exp (((Real.log ((1 - x) / x) : ℂ) - (Real.pi : ℂ) * Complex.I) * c))) := by
  have hr : 0 < (1 - x) / x := div_pos (sub_pos.mpr hx.2) hx.1
  obtain ⟨hu, hl⟩ := tendsto_cpow_at_neg hr c
  obtain ⟨hRu, hRl⟩ := jacobiOuterRatio_boundary hx
  exact ⟨hu.comp hRu, hl.comp hRl⟩

private theorem exp_half_boundary {r : ℝ} (hr : 0 < r) :
    Complex.exp (((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) * (1 / 2 : ℂ)) =
      ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I ∧
    Complex.exp (((Real.log r : ℂ) - (Real.pi : ℂ) * Complex.I) * (1 / 2 : ℂ)) =
      -((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I := by
  have hReal : Complex.exp ((Real.log r : ℂ) / 2) = ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hr]
    push_cast
    congr 1
    ring
  constructor
  · rw [show ((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) * (1 / 2 : ℂ) =
        (Real.log r : ℂ) / 2 + (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_add, hReal, Complex.exp_pi_div_two_mul_I]
  · rw [show ((Real.log r : ℂ) - (Real.pi : ℂ) * Complex.I) * (1 / 2 : ℂ) =
        (Real.log r : ℂ) / 2 - (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_sub, hReal, Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I]
    ring

/-- Actual full upper and lower root traces, with their signs fixed. -/
theorem jacobiOuterRoot_boundary {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto jacobiOuterRoot (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 (((((1 - x) / x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I)) ∧
    Tendsto jacobiOuterRoot (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝 (-((((1 - x) / x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨hu, hl⟩ := jacobiOuterPower_boundary hx (1 / 2 : ℂ)
  obtain ⟨hEu, hEl⟩ := exp_half_boundary (div_pos (sub_pos.mpr hx.2) hx.1)
  exact ⟨hEu ▸ hu, hEl ▸ hl⟩

/-- The precise fourth-root multiplier across the oriented interval. -/
theorem jacobiOuterQuarter_boundary_multiplier (r : ℝ) :
    Complex.exp (((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) * (1 / 4 : ℂ)) =
      Complex.I * Complex.exp (((Real.log r : ℂ) - (Real.pi : ℂ) * Complex.I) * (1 / 4 : ℂ)) := by
  rw [show ((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) * (1 / 4 : ℂ) =
    (Real.pi : ℂ) / 2 * Complex.I +
      ((Real.log r : ℂ) - (Real.pi : ℂ) * Complex.I) * (1 / 4 : ℂ) by ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I]

private theorem log_one_add_imag_pair (s : ℝ) :
    Complex.log (1 + Complex.I * (s : ℂ)) + Complex.log (1 - Complex.I * (s : ℂ)) =
      (Real.log (1 + s ^ 2) : ℂ) := by
  let v : ℂ := 1 + Complex.I * (s : ℂ)
  have hvRe : v.re = 1 := by simp [v]
  have hv : v ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hvRe] at this
  have hArg : v.arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi (Or.inl (by rw [hvRe]; norm_num))
  have hc : star v = 1 - Complex.I * (s : ℂ) := by simp [v]; ring
  have hMul : v * star v = ((1 + s ^ 2 : ℝ) : ℂ) := by
    rw [hc]
    dsimp [v]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hArgSum : v.arg + (star v).arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [show star v = (starRingEnd ℂ) v by rfl, Complex.arg_conj, ite_eq_right hArg]
    constructor <;> linarith [Real.pi_pos]
  have hLog := Complex.log_mul hv (by exact star_ne_zero.mpr hv) hArgSum
  rw [hMul, ← Complex.ofReal_log (by positivity : 0 ≤ 1 + s ^ 2), hc] at hLog
  exact hLog.symm

/-- Explicit boundary inverse-Szegő value, parametrized by the signed
imaginary trace of the uniformizing square root. -/
def jacobiInverseSzegoBoundary (a b s : ℝ) : ℂ :=
  Complex.exp ((a : ℂ) * Complex.log (1 + Complex.I * (s : ℂ)) +
    (b : ℂ) * Complex.log (1 + (Complex.I * (s : ℂ))⁻¹))

@[simp] theorem jacobiInverseSzegoBoundary_ne_zero (a b s : ℝ) :
    jacobiInverseSzegoBoundary a b s ≠ 0 := Complex.exp_ne_zero _

/-- The exact boundary product before substituting the Jacobi coordinate. -/
theorem jacobiInverseSzegoBoundary_product (a b : ℝ) {s : ℝ} (_hs : s ≠ 0) :
    jacobiInverseSzegoBoundary a b s * jacobiInverseSzegoBoundary a b (-s) =
      Complex.exp ((a : ℂ) * (Real.log (1 + s ^ 2) : ℂ) +
        (b : ℂ) * (Real.log (1 + (s⁻¹) ^ 2) : ℂ)) := by
  have hInv (s : ℝ) : (Complex.I * (s : ℂ))⁻¹ = -(Complex.I * ((s⁻¹ : ℝ) : ℂ)) := by
    simp only [mul_inv, Complex.inv_I, Complex.ofReal_inv]
    ring
  unfold jacobiInverseSzegoBoundary
  rw [← Complex.exp_add]
  congr 1
  rw [hInv, hInv]
  push_cast
  simp only [inv_neg, mul_neg, neg_neg]
  have h₁ := log_one_add_imag_pair s
  have h₂ := log_one_add_imag_pair s⁻¹
  push_cast at h₂
  linear_combination (a : ℂ) * h₁ + (b : ℂ) * h₂

/-- The displayed D in (58) has the reciprocal weight as its boundary
product, for every pair of real endpoint exponents. -/
theorem jacobiInverseSzegoBoundary_product_weight (a b : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    jacobiInverseSzegoBoundary a b (((1 - x) / x) ^ (1 / 2 : ℝ)) *
      jacobiInverseSzegoBoundary a b (-(((1 - x) / x) ^ (1 / 2 : ℝ))) =
        (((x ^ a * (1 - x) ^ b : ℝ) : ℂ))⁻¹ := by
  let s := ((1 - x) / x) ^ (1 / 2 : ℝ)
  have hr : 0 < (1 - x) / x := div_pos (sub_pos.mpr hx.2) hx.1
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hs₂ : s ^ 2 = (1 - x) / x := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have h₁ : 1 + s ^ 2 = x⁻¹ := by rw [hs₂]; field_simp [hx.1.ne']; ring
  have h₂ : 1 + (s⁻¹) ^ 2 = (1 - x)⁻¹ := by
    rw [inv_pow, hs₂]
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring
  rw [jacobiInverseSzegoBoundary_product a b hs.ne', h₁, h₂, Real.log_inv, Real.log_inv]
  rw [Real.rpow_def_of_pos hx.1, Real.rpow_def_of_pos (sub_pos.mpr hx.2)]
  push_cast
  rw [← Complex.exp_add, ← Complex.exp_neg]
  congr 1
  ring

private theorem tendsto_jacobiInverseSzego_of_root {α : Type*} {l : Filter α}
    {f : α → ℂ} {q : ℂ} (a b : ℝ) (hf : Tendsto f l (𝓝 q)) (hq : q ≠ 0)
    (h₁ : 1 + q ∈ Complex.slitPlane) (h₂ : 1 + q⁻¹ ∈ Complex.slitPlane) :
    Tendsto (fun z => Complex.exp ((a : ℂ) * Complex.log (1 + f z) +
      (b : ℂ) * Complex.log (1 + (f z)⁻¹))) l
      (𝓝 (Complex.exp ((a : ℂ) * Complex.log (1 + q) +
        (b : ℂ) * Complex.log (1 + q⁻¹)))) := by
  have hL₁ := (continuousAt_clog h₁).tendsto.comp (tendsto_const_nhds.add hf)
  have hL₂ := (continuousAt_clog h₂).tendsto.comp (tendsto_const_nhds.add (hf.inv₀ hq))
  exact (Complex.continuous_exp.tendsto _).comp
    ((hL₁.const_mul (a : ℂ)).add (hL₂.const_mul (b : ℂ)))

/-- Actual full inverse-Szegő traces, obtained from the principal logarithms;
no boundary-value or factorization condition is assumed. -/
theorem jacobiInverseSzego_boundary (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (jacobiInverseSzego a b) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 (jacobiInverseSzegoBoundary a b (((1 - x) / x) ^ (1 / 2 : ℝ)))) ∧
    Tendsto (jacobiInverseSzego a b) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝 (jacobiInverseSzegoBoundary a b (-(((1 - x) / x) ^ (1 / 2 : ℝ))))) := by
  let s := ((1 - x) / x) ^ (1 / 2 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hx.2) hx.1) _
  have h₀ (s : ℝ) (hs : s ≠ 0) : Complex.I * (s : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hs)
  have h₁ (s : ℝ) : 1 + Complex.I * (s : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have h₂ (s : ℝ) : 1 + (Complex.I * (s : ℂ))⁻¹ ∈ Complex.slitPlane := by
    apply Or.inl
    simp only [Complex.add_re, Complex.one_re, Complex.inv_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  obtain ⟨hU, hL⟩ := jacobiOuterRoot_boundary hx
  have hu : Tendsto jacobiOuterRoot (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 (Complex.I * (s : ℂ))) := by simpa only [mul_comm] using hU
  have hl : Tendsto jacobiOuterRoot (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝 (Complex.I * ((-s : ℝ) : ℂ))) := by simpa only [Complex.ofReal_neg, mul_comm] using hL
  exact ⟨tendsto_jacobiInverseSzego_of_root a b hu (h₀ s hs.ne') (h₁ s) (h₂ s),
    tendsto_jacobiInverseSzego_of_root a b hl (h₀ (-s) (neg_ne_zero.mpr hs.ne')) (h₁ (-s)) (h₂ (-s))⟩

private theorem continuous_jacobiOuterDiagonal : Continuous (fun p : ℂ × ℂ => rhDiagonal p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal] <;> fun_prop

private theorem continuousAt_jacobiOuterCore {u : ℂ} (hu : u ≠ 0) :
    ContinuousAt jacobiOuterCore u :=
  (analyticAt_jacobiOuterCore_comp analyticAt_id hu).continuousAt

/-- The actual outer matrix has full upper/lower traces and the required
weighted jump on every interior point of [0,1]. -/
theorem jacobiOuterParametrix_trace_jump (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ U L : RHMatrix,
      Tendsto (jacobiOuterParametrix a b) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 U) ∧
      Tendsto (jacobiOuterParametrix a b) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 L) ∧
      U = L * jacobiOuterJump ((x ^ a * (1 - x) ^ b : ℝ) : ℂ) := by
  let r := (1 - x) / x
  let u := Complex.exp (((Real.log r : ℂ) - (Real.pi : ℂ) * Complex.I) * (1 / 4 : ℂ))
  let dp := jacobiInverseSzegoBoundary a b (r ^ (1 / 2 : ℝ))
  let dm := jacobiInverseSzegoBoundary a b (-(r ^ (1 / 2 : ℝ)))
  let di := jacobiInverseSzegoInfinity a b
  let U := rhDiagonal di⁻¹ di * jacobiOuterCore (Complex.I * u) * rhDiagonal dp dp⁻¹
  let L := rhDiagonal di⁻¹ di * jacobiOuterCore u * rhDiagonal dm dm⁻¹
  have hu₀ : u ≠ 0 := Complex.exp_ne_zero _
  have hdp : dp ≠ 0 := jacobiInverseSzegoBoundary_ne_zero _ _ _
  have hdm : dm ≠ 0 := jacobiInverseSzegoBoundary_ne_zero _ _ _
  obtain ⟨hU, hL⟩ := jacobiOuterPower_boundary hx (1 / 4 : ℂ)
  rw [jacobiOuterQuarter_boundary_multiplier] at hU
  obtain ⟨hDU, hDL⟩ := jacobiInverseSzego_boundary a b hx
  have hdiagU := (continuous_jacobiOuterDiagonal.tendsto (dp, dp⁻¹)).comp (hDU.prodMk_nhds (hDU.inv₀ hdp))
  have hdiagL := (continuous_jacobiOuterDiagonal.tendsto (dm, dm⁻¹)).comp (hDL.prodMk_nhds (hDL.inv₀ hdm))
  refine ⟨U, L, ?_, ?_, ?_⟩
  · exact (tendsto_const_nhds.mul ((continuousAt_jacobiOuterCore (mul_ne_zero Complex.I_ne_zero hu₀)).tendsto.comp hU)).mul hdiagU
  · exact (tendsto_const_nhds.mul ((continuousAt_jacobiOuterCore hu₀).tendsto.comp hL)).mul hdiagL
  · exact jacobiOuter_boundary_jump hu₀ hdp hdm
      (Complex.ofReal_ne_zero.mpr (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)).ne')
      (jacobiInverseSzegoBoundary_product_weight a b hx)

private theorem jacobiOuterCore_one : jacobiOuterCore 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobiOuterCore]

private theorem jacobiOuter_inverse_coordinate_zero (a b : ℝ) :
    jacobiOuterParametrix a b ((0 : ℂ)⁻¹) = 1 := by
  have hD : jacobiInverseSzego a b 0 = jacobiInverseSzegoInfinity a b := by
    unfold jacobiInverseSzego jacobiOuterRoot jacobiOuterRatio jacobiInverseSzegoInfinity
    simp only [inv_zero, sub_zero, Complex.one_cpow, inv_one]
    congr 1
    rw [show (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  have hQ : jacobiOuterQuarter 0 = 1 := by simp [jacobiOuterQuarter, jacobiOuterRatio]
  rw [inv_zero, jacobiOuterParametrix, hQ, jacobiOuterCore_one, hD, mul_one,
    rhDiagonal_mul_diagonal, inv_mul_cancel₀ (jacobiInverseSzegoInfinity_ne_zero a b),
    mul_inv_cancel₀ (jacobiInverseSzegoInfinity_ne_zero a b)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal]

/-- The normalized matrix is an actual analytic germ in the inverse
coordinate at infinity. This gives the full O(1/z) normalization. -/
theorem analyticAt_jacobiOuter_inverse_coordinate (a b : ℝ) :
    AnalyticAt ℂ (fun w => jacobiOuterParametrix a b w⁻¹) 0 := by
  let R : ℂ → ℂ := fun w => 1 - w
  let Q : ℂ → ℂ := fun w => (R w) ^ (1 / 2 : ℂ)
  let A : ℂ → ℂ := fun w => (R w) ^ (1 / 4 : ℂ)
  have hR : AnalyticAt ℂ R 0 := analyticAt_const.sub analyticAt_id
  have hSlit : R 0 ∈ Complex.slitPlane := Or.inl (by norm_num [R])
  have hQ : AnalyticAt ℂ Q 0 := hR.cpow analyticAt_const hSlit
  have hA : AnalyticAt ℂ A 0 := hR.cpow analyticAt_const hSlit
  have hQ0 : Q 0 = 1 := by simp [Q, R]
  have hA0 : A 0 = 1 := by simp [A, R]
  let D : ℂ → ℂ := fun w => Complex.exp ((a : ℂ) * Complex.log (1 + Q w) +
    (b : ℂ) * Complex.log (1 + (Q w)⁻¹))
  have hD : AnalyticAt ℂ D 0 := by
    apply AnalyticAt.cexp
    apply AnalyticAt.add
    · exact analyticAt_const.mul ((analyticAt_const.add hQ).clog (Or.inl (by norm_num [hQ0])))
    · exact analyticAt_const.mul ((analyticAt_const.add (hQ.inv (by rw [hQ0]; norm_num))).clog
        (Or.inl (by norm_num [hQ0])))
  have hD0 : D 0 ≠ 0 := Complex.exp_ne_zero _
  have hCore := analyticAt_jacobiOuterCore_comp hA (by rw [hA0]; norm_num)
  have hDiag := analyticAt_rhDiagonal_comp hD (hD.inv hD0)
  have hConst : AnalyticAt ℂ (fun _ : ℂ => rhDiagonal (jacobiInverseSzegoInfinity a b)⁻¹
      (jacobiInverseSzegoInfinity a b)) 0 := analyticAt_const
  have hMat := (hConst.mul hCore).mul hDiag
  convert hMat using 1
  funext w
  simp only [jacobiOuterParametrix, jacobiOuterQuarter, jacobiOuterRatio,
    jacobiInverseSzego, jacobiOuterRoot, inv_inv, R, Q, A, D, Pi.mul_apply, Pi.inv_apply]

/-- Full complex-direction normalization at infinity. -/
theorem tendsto_jacobiOuterParametrix_cocompact (a b : ℝ) :
    Tendsto (jacobiOuterParametrix a b) (cocompact ℂ) (𝓝 1) := by
  have hInv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using (tendsto_inv₀_cobounded (α := ℂ))
  have h := (analyticAt_jacobiOuter_inverse_coordinate a b).continuousAt.tendsto.comp hInv
  rw [jacobiOuter_inverse_coordinate_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun z => by simp only [Function.comp_def, inv_inv])

/-- The precise normalized error is O(1/z), not merely convergent. -/
theorem jacobiOuterParametrix_isBigO_cocompact (a b : ℝ) :
    (fun z => jacobiOuterParametrix a b z - 1) =O[cocompact ℂ] (fun z : ℂ => z⁻¹) := by
  have hInv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using (tendsto_inv₀_cobounded (α := ℂ))
  have h := (analyticAt_jacobiOuter_inverse_coordinate a b).differentiableAt.hasFDerivAt.isBigO_sub
  have hc := h.comp_tendsto hInv
  simpa only [jacobiOuter_inverse_coordinate_zero, Function.comp_def, inv_inv, sub_zero] using hc

/-- An elementary bound uniform for all real powers on [1/2,2]. -/
theorem jacobiOuter_rpow_bound (c : ℝ) {y : ℝ} (h₀ : (1 / 2 : ℝ) ≤ y) (h₁ : y ≤ 2) :
    y ^ c ≤ (2 : ℝ) ^ |c| := by
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc]
    exact Real.rpow_le_rpow (by linarith) h₁ hc
  · have hc' : c < 0 := lt_of_not_ge hc
    rw [abs_of_neg hc']
    calc
      _ ≤ (1 / 2 : ℝ) ^ c := Real.rpow_le_rpow_of_nonpos (by norm_num) h₀ hc'.le
      _ = (2 : ℝ) ^ (-c) := by rw [Real.rpow_neg_eq_inv_rpow]; norm_num

/-- Exact size of the inverse-Szegő factor for real exponents. -/
theorem norm_jacobiInverseSzego (a b : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    ‖jacobiInverseSzego a b z‖ = ‖1 + jacobiOuterRoot z‖ ^ a *
      ‖1 + (jacobiOuterRoot z)⁻¹‖ ^ b := by
  have hq : 0 < (jacobiOuterRoot z).re := jacobiOuterRoot_re_pos hz
  have hqi : 0 < ((jacobiOuterRoot z)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hq (Complex.normSq_pos.mpr (jacobiOuterRoot_ne_zero hz))
  have h₁ : 0 < ‖1 + jacobiOuterRoot z‖ := norm_pos_iff.mpr
    (by intro h; have := congrArg Complex.re h; simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this; linarith)
  have h₂ : 0 < ‖1 + (jacobiOuterRoot z)⁻¹‖ := norm_pos_iff.mpr
    (by intro h; have := congrArg Complex.re h; simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this; linarith)
  rw [Real.rpow_def_of_pos h₁, Real.rpow_def_of_pos h₂, ← Real.exp_add]
  unfold jacobiInverseSzego
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.log_re]
  ring

/-- The inverse scalar is the same formula with both endpoint exponents negated. -/
theorem jacobiInverseSzego_neg (a b : ℝ) (z : ℂ) :
    jacobiInverseSzego (-a) (-b) z = (jacobiInverseSzego a b z)⁻¹ := by
  unfold jacobiInverseSzego
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- The norm factorization suited to the right endpoint. -/
theorem norm_jacobiInverseSzego_right (a b : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    ‖jacobiInverseSzego a b z‖ = ‖1 + jacobiOuterRoot z‖ ^ (a + b) *
      ‖jacobiOuterRoot z‖ ^ (-b) := by
  let q := jacobiOuterRoot z
  have hq : q ≠ 0 := jacobiOuterRoot_ne_zero hz
  have hp : 1 + q ≠ 0 := by
    intro h
    have hRe := jacobiOuterRoot_re_pos hz
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hId : 1 + q⁻¹ = (1 + q) / q := by field_simp; ring
  rw [norm_jacobiInverseSzego a b hz]
  change ‖1 + q‖ ^ a * ‖1 + q⁻¹‖ ^ b = _
  rw [hId, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _),
    Real.rpow_neg (norm_nonneg _), Real.rpow_add (norm_pos_iff.mpr hp)]
  ring

/-- The norm factorization suited to the left endpoint. -/
theorem norm_jacobiInverseSzego_left (a b : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    ‖jacobiInverseSzego a b z‖ = ‖1 + (jacobiOuterRoot z)⁻¹‖ ^ (a + b) *
      ‖jacobiOuterRoot z‖ ^ a := by
  let q := jacobiOuterRoot z
  have hq : q ≠ 0 := jacobiOuterRoot_ne_zero hz
  have hqi : 0 < (q⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos (jacobiOuterRoot_re_pos hz) (Complex.normSq_pos.mpr hq)
  have hp : 1 + q⁻¹ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hId : 1 + q = q * (1 + q⁻¹) := by field_simp; ring
  rw [norm_jacobiInverseSzego a b hz]
  change ‖1 + q‖ ^ a * ‖1 + q⁻¹‖ ^ b = _
  rw [hId, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    Real.rpow_add (norm_pos_iff.mpr hp)]
  ring

/-- Root norm powers reduce to exact endpoint distances. -/
theorem jacobiOuterRoot_norm_rpow (c : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    ‖jacobiOuterRoot z‖ ^ c = ‖z - 1‖ ^ (c / 2) * ‖z‖ ^ (-(c / 2)) := by
  have hz₀ := jacobiOuterDomain_ne_zero hz
  rw [jacobiOuterRoot, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg _), jacobiOuterRatio_eq z hz₀,
    norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  rw [show (1 / 2 : ℝ) * c = c / 2 by ring]
  rfl

/-- Fourth-root norm powers likewise have an exact distance formula. -/
theorem jacobiOuterQuarter_norm_rpow (c : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    ‖jacobiOuterQuarter z‖ ^ c = ‖z - 1‖ ^ (c / 4) * ‖z‖ ^ (-(c / 4)) := by
  have hz₀ := jacobiOuterDomain_ne_zero hz
  rw [jacobiOuterQuarter, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg _), jacobiOuterRatio_eq z hz₀,
    norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  rw [show (1 / 4 : ℝ) * c = c / 4 by ring]
  rfl

/-- Each core entry has the sharp elementary fourth-root majorant. -/
theorem norm_jacobiOuterCore_entry (u : ℂ) (i j : Fin 2) :
    ‖jacobiOuterCore u i j‖ ≤ (‖u‖ + ‖u‖⁻¹) / 2 := by
  have hA := norm_add_le u⁻¹ u
  have hB := norm_sub_le u⁻¹ u
  have hC := norm_sub_le u u⁻¹
  rw [norm_inv] at hA hB hC
  fin_cases i <;> fin_cases j
  · change ‖(u⁻¹ + u) / 2‖ ≤ _
    rw [norm_div, Complex.norm_ofNat]
    linarith
  · change ‖Complex.I * (u⁻¹ - u) / 2‖ ≤ _
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat]
    linarith
  · change ‖Complex.I * (u - u⁻¹) / 2‖ ≤ _
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat]
    linarith
  · change ‖(u⁻¹ + u) / 2‖ ≤ _
    rw [norm_div, Complex.norm_ofNat]
    linarith

private theorem norm_one_add_band {q : ℂ} (hq : 0 ≤ q.re) (hn : ‖q‖ ≤ 1) :
    (1 / 2 : ℝ) ≤ ‖1 + q‖ ∧ ‖1 + q‖ ≤ 2 := by
  have hLow := Complex.re_le_norm (1 + q)
  have hUp := norm_add_le (1 : ℂ) q
  simp only [Complex.add_re, Complex.one_re, norm_one] at hLow hUp
  constructor <;> linarith

private theorem jacobiOuter_left_geometry {z : ℂ} (hn : ‖z‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖z - 1‖ ∧ ‖z - 1‖ ≤ 2 := by
  have h₁ : (1 : ℝ) ≤ ‖z - 1‖ + ‖z‖ := by
    calc
      (1 : ℝ) = ‖(z - 1) - z‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  have h₂ := norm_sub_le z (1 : ℂ)
  simp only [norm_one] at h₂
  constructor <;> linarith

private theorem jacobiOuter_right_geometry {z : ℂ} (hn : ‖z - 1‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
  have h₁ : (1 : ℝ) ≤ ‖z - 1‖ + ‖z‖ := by
    calc
      (1 : ℝ) = ‖(z - 1) - z‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  have h₂ : ‖z‖ ≤ ‖z - 1‖ + 1 := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le (z - 1) (1 : ℂ)
  constructor <;> linarith

private theorem jacobiOuterRoot_norm_left {z : ℂ} (hz : z ∈ jacobiOuterDomain)
    (hn : ‖z‖ ≤ 1 / 2) : 1 ≤ ‖jacobiOuterRoot z‖ := by
  have hd := (jacobiOuter_left_geometry hn).1
  have hzP : 0 < ‖z‖ := norm_pos_iff.mpr (jacobiOuterDomain_ne_zero hz)
  have hR : 1 ≤ ‖jacobiOuterRatio z‖ := by
    rw [jacobiOuterRatio_eq z (jacobiOuterDomain_ne_zero hz), norm_div]
    apply (le_div_iff₀ hzP).mpr
    linarith
  rw [jacobiOuterRoot, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
  exact Real.one_le_rpow hR (by norm_num)

private theorem jacobiOuterRoot_norm_right {z : ℂ} (hz : z ∈ jacobiOuterDomain)
    (hn : ‖z - 1‖ ≤ 1 / 2) : ‖jacobiOuterRoot z‖ ≤ 1 := by
  have hd := (jacobiOuter_right_geometry hn).1
  have hzP : 0 < ‖z‖ := norm_pos_iff.mpr (jacobiOuterDomain_ne_zero hz)
  have hR : ‖jacobiOuterRatio z‖ ≤ 1 := by
    rw [jacobiOuterRatio_eq z (jacobiOuterDomain_ne_zero hz), norm_div]
    apply (div_le_iff₀ hzP).mpr
    linarith
  rw [jacobiOuterRoot, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
  exact Real.rpow_le_one (norm_nonneg _) hR (by norm_num)

/-- Correct inverse-Szegő growth at zero, valid also for negative a and b. -/
theorem jacobiInverseSzego_left_bound (a b : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain)
    (hn : ‖z‖ ≤ 1 / 2) :
    ‖jacobiInverseSzego a b z‖ ≤
      ((2 : ℝ) ^ |a + b| * (2 : ℝ) ^ |a / 2|) * ‖z‖ ^ (-(a / 2)) := by
  have hQ := jacobiOuterRoot_norm_left hz hn
  have hQi : ‖(jacobiOuterRoot z)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hQ
  have hRe : 0 ≤ ((jacobiOuterRoot z)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_nonneg (jacobiOuterRoot_re_pos hz).le (Complex.normSq_nonneg _)
  obtain ⟨hL, hU⟩ := norm_one_add_band hRe hQi
  have hPower := jacobiOuter_rpow_bound (a + b) hL hU
  obtain ⟨hD₀, hD₁⟩ := jacobiOuter_left_geometry hn
  have hDist := jacobiOuter_rpow_bound (a / 2) hD₀ hD₁
  rw [norm_jacobiInverseSzego_left a b hz, jacobiOuterRoot_norm_rpow a hz]
  nlinarith [mul_le_mul hPower hDist (by positivity : 0 ≤ ‖z - 1‖ ^ (a / 2))
    (by positivity : 0 ≤ (2 : ℝ) ^ |a + b|), Real.rpow_nonneg (norm_nonneg z) (-(a / 2))]

/-- Correct inverse-Szegő growth at one, valid for the full real range. -/
theorem jacobiInverseSzego_right_bound (a b : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain)
    (hn : ‖z - 1‖ ≤ 1 / 2) :
    ‖jacobiInverseSzego a b z‖ ≤
      ((2 : ℝ) ^ |a + b| * (2 : ℝ) ^ |b / 2|) * ‖z - 1‖ ^ (-(b / 2)) := by
  have hQ := jacobiOuterRoot_norm_right hz hn
  obtain ⟨hL, hU⟩ := norm_one_add_band (jacobiOuterRoot_re_pos hz).le hQ
  have hPower := jacobiOuter_rpow_bound (a + b) hL hU
  obtain ⟨hD₀, hD₁⟩ := jacobiOuter_right_geometry hn
  have hDist := jacobiOuter_rpow_bound (b / 2) hD₀ hD₁
  rw [norm_jacobiInverseSzego_right a b hz, jacobiOuterRoot_norm_rpow (-b) hz,
    show -b / 2 = -(b / 2) by ring, neg_neg]
  nlinarith [mul_le_mul hPower hDist (by positivity : 0 ≤ ‖z‖ ^ (b / 2))
    (by positivity : 0 ≤ (2 : ℝ) ^ |a + b|), Real.rpow_nonneg (norm_nonneg (z - 1)) (-(b / 2))]

private theorem jacobiOuterQuarter_left_bounds {z : ℂ} (hz : z ∈ jacobiOuterDomain)
    (hn : ‖z‖ ≤ 1 / 2) :
    ‖jacobiOuterQuarter z‖ ≤ (2 : ℝ) ^ |(1 / 4 : ℝ)| * ‖z‖ ^ (-(1 / 4 : ℝ)) ∧
    ‖jacobiOuterQuarter z‖⁻¹ ≤ (2 : ℝ) ^ |(1 / 4 : ℝ)| * ‖z‖ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨hd₀, hd₁⟩ := jacobiOuter_left_geometry hn
  have h₁ := jacobiOuter_rpow_bound (1 / 4 : ℝ) hd₀ hd₁
  have h₂ := jacobiOuter_rpow_bound (-(1 / 4 : ℝ)) hd₀ hd₁
  simp only [abs_neg] at h₂
  have hzP : 0 < ‖z‖ := norm_pos_iff.mpr (jacobiOuterDomain_ne_zero hz)
  have hZ : ‖z‖ ^ (1 / 4 : ℝ) ≤ ‖z‖ ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hzP (by linarith) (by norm_num)
  constructor
  · have h := jacobiOuterQuarter_norm_rpow 1 hz
    simp only [Real.rpow_one] at h
    rw [h]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  · rw [← Real.rpow_neg_one, jacobiOuterQuarter_norm_rpow (-1) hz]
    norm_num only [neg_div, neg_neg, abs_neg] at h₂ ⊢
    exact mul_le_mul h₂ hZ (by positivity) (by positivity)

private theorem jacobiOuterQuarter_right_bounds {z : ℂ} (hz : z ∈ jacobiOuterDomain)
    (hn : ‖z - 1‖ ≤ 1 / 2) :
    ‖jacobiOuterQuarter z‖ ≤ (2 : ℝ) ^ |(1 / 4 : ℝ)| * ‖z - 1‖ ^ (-(1 / 4 : ℝ)) ∧
    ‖jacobiOuterQuarter z‖⁻¹ ≤ (2 : ℝ) ^ |(1 / 4 : ℝ)| * ‖z - 1‖ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨hd₀, hd₁⟩ := jacobiOuter_right_geometry hn
  have h₁ := jacobiOuter_rpow_bound (1 / 4 : ℝ) hd₀ hd₁
  have h₂ := jacobiOuter_rpow_bound (-(1 / 4 : ℝ)) hd₀ hd₁
  simp only [abs_neg] at h₂
  have hzP : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (jacobiOuterDomain_ne_one hz))
  have hZ : ‖z - 1‖ ^ (1 / 4 : ℝ) ≤ ‖z - 1‖ ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hzP (by linarith) (by norm_num)
  constructor
  · have h := jacobiOuterQuarter_norm_rpow 1 hz
    simp only [Real.rpow_one] at h
    rw [h]
    calc
      _ ≤ ‖z - 1‖ ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ |(1 / 4 : ℝ)| :=
        mul_le_mul hZ h₂ (by positivity) (by positivity)
      _ = _ := by ring
  · rw [← Real.rpow_neg_one, jacobiOuterQuarter_norm_rpow (-1) hz]
    norm_num only [neg_div, neg_neg, abs_neg] at h₁ ⊢
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left h₁
      (by positivity : 0 ≤ ‖z - 1‖ ^ (-(1 / 4 : ℝ)))

/-- The pure matrix factor has exactly fourth-root endpoint growth. -/
theorem jacobiOuterCore_left_bound {z : ℂ} (hz : z ∈ jacobiOuterDomain)
    (hn : ‖z‖ ≤ 1 / 2) (i j : Fin 2) :
    ‖jacobiOuterCore (jacobiOuterQuarter z) i j‖ ≤
      (2 : ℝ) ^ |(1 / 4 : ℝ)| * ‖z‖ ^ (-(1 / 4 : ℝ)) := by
  have h := norm_jacobiOuterCore_entry (jacobiOuterQuarter z) i j
  obtain ⟨h₁, h₂⟩ := jacobiOuterQuarter_left_bounds hz hn
  linarith

theorem jacobiOuterCore_right_bound {z : ℂ} (hz : z ∈ jacobiOuterDomain)
    (hn : ‖z - 1‖ ≤ 1 / 2) (i j : Fin 2) :
    ‖jacobiOuterCore (jacobiOuterQuarter z) i j‖ ≤
      (2 : ℝ) ^ |(1 / 4 : ℝ)| * ‖z - 1‖ ^ (-(1 / 4 : ℝ)) := by
  have h := norm_jacobiOuterCore_entry (jacobiOuterQuarter z) i j
  obtain ⟨h₁, h₂⟩ := jacobiOuterQuarter_right_bounds hz hn
  linarith

/-- A fixed row normalization bound for the explicit matrix. -/
def jacobiOuterRowBound (a b : ℝ) : ℝ :=
  max ‖jacobiInverseSzegoInfinity a b‖ ‖(jacobiInverseSzegoInfinity a b)⁻¹‖

private theorem jacobiOuterRowBound_pos (a b : ℝ) : 0 < jacobiOuterRowBound a b :=
  lt_of_lt_of_le (norm_pos_iff.mpr (jacobiInverseSzegoInfinity_ne_zero a b)) (le_max_left _ _)

private theorem jacobiOuterParametrix_column_bounds (a b : ℝ) (z : ℂ) {K : ℝ} (_hK : 0 ≤ K)
    (hCore : ∀ i j, ‖jacobiOuterCore (jacobiOuterQuarter z) i j‖ ≤ K) (i : Fin 2) :
    ‖jacobiOuterParametrix a b z i 0‖ ≤ jacobiOuterRowBound a b * K * ‖jacobiInverseSzego a b z‖ ∧
    ‖jacobiOuterParametrix a b z i 1‖ ≤ jacobiOuterRowBound a b * K * ‖(jacobiInverseSzego a b z)⁻¹‖ := by
  let di := jacobiInverseSzegoInfinity a b
  let D := jacobiInverseSzego a b z
  let A := jacobiOuterCore (jacobiOuterQuarter z)
  have hR : ‖(if i = 0 then di⁻¹ else di)‖ ≤ jacobiOuterRowBound a b := by
    fin_cases i
    · exact le_max_right _ _
    · exact le_max_left _ _
  have h₀ : jacobiOuterParametrix a b z i 0 = (if i = 0 then di⁻¹ else di) * A i 0 * D := by
    fin_cases i <;> simp [jacobiOuterParametrix, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, di, D, A]
  have h₁ : jacobiOuterParametrix a b z i 1 = (if i = 0 then di⁻¹ else di) * A i 1 * D⁻¹ := by
    fin_cases i <;> simp [jacobiOuterParametrix, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, di, D, A]
  rw [h₀, h₁, norm_mul, norm_mul, norm_mul, norm_mul]
  constructor
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hR (hCore i 0) (norm_nonneg _) (jacobiOuterRowBound_pos a b).le) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hR (hCore i 1) (norm_nonneg _) (jacobiOuterRowBound_pos a b).le) (norm_nonneg _)

private theorem jacobiInverseSzego_inv_left_bound (a b : ℝ) {z : ℂ}
    (hz : z ∈ jacobiOuterDomain) (hn : ‖z‖ ≤ 1 / 2) :
    ‖(jacobiInverseSzego a b z)⁻¹‖ ≤
      ((2 : ℝ) ^ |a + b| * (2 : ℝ) ^ |a / 2|) * ‖z‖ ^ (a / 2) := by
  have h := jacobiInverseSzego_left_bound (-a) (-b) hz hn
  rw [jacobiInverseSzego_neg] at h
  simpa only [← neg_add, neg_div, abs_neg, neg_neg] using h

private theorem jacobiInverseSzego_inv_right_bound (a b : ℝ) {z : ℂ}
    (hz : z ∈ jacobiOuterDomain) (hn : ‖z - 1‖ ≤ 1 / 2) :
    ‖(jacobiInverseSzego a b z)⁻¹‖ ≤
      ((2 : ℝ) ^ |a + b| * (2 : ℝ) ^ |b / 2|) * ‖z - 1‖ ^ (b / 2) := by
  have h := jacobiInverseSzego_right_bound (-a) (-b) hz hn
  rw [jacobiInverseSzego_neg] at h
  simpa only [← neg_add, neg_div, abs_neg, neg_neg] using h

/-- Correct columnwise endpoint growth at zero. The estimate is valid for
all real a,b, and hence throughout the paper's a,b>-1 range. -/
theorem jacobiOuterParametrix_left_growth (a b : ℝ) :
    ∃ C > (0 : ℝ), ∀ z ∈ jacobiOuterDomain, ‖z‖ ≤ 1 / 2 → ∀ i : Fin 2,
      ‖jacobiOuterParametrix a b z i 0‖ ≤ C * ‖z‖ ^ (-(a / 2) - 1 / 4) ∧
      ‖jacobiOuterParametrix a b z i 1‖ ≤ C * ‖z‖ ^ (a / 2 - 1 / 4) := by
  let B := (2 : ℝ) ^ |a + b| * (2 : ℝ) ^ |a / 2|
  let Q := (2 : ℝ) ^ |(1 / 4 : ℝ)|
  let C := jacobiOuterRowBound a b * Q * B
  have hR := jacobiOuterRowBound_pos a b
  have hC : 0 < C := by dsimp [C, Q, B]; positivity
  refine ⟨C, hC, fun z hz hn i => ?_⟩
  have ht : 0 < ‖z‖ := norm_pos_iff.mpr (jacobiOuterDomain_ne_zero hz)
  have hCore := jacobiOuterCore_left_bound hz hn
  obtain ⟨h₀, h₁⟩ := jacobiOuterParametrix_column_bounds a b z
    (by positivity : 0 ≤ Q * ‖z‖ ^ (-(1 / 4 : ℝ))) hCore i
  have hD := jacobiInverseSzego_left_bound a b hz hn
  have hDI := jacobiInverseSzego_inv_left_bound a b hz hn
  constructor
  · calc
      _ ≤ jacobiOuterRowBound a b * (Q * ‖z‖ ^ (-(1 / 4 : ℝ))) * ‖jacobiInverseSzego a b z‖ := h₀
      _ ≤ jacobiOuterRowBound a b * (Q * ‖z‖ ^ (-(1 / 4 : ℝ))) * (B * ‖z‖ ^ (-(a / 2))) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = _ := by
        rw [show -(a / 2) - 1 / 4 = -(1 / 4 : ℝ) + -(a / 2) by ring, Real.rpow_add ht]
        dsimp [C]
        ring
  · calc
      _ ≤ jacobiOuterRowBound a b * (Q * ‖z‖ ^ (-(1 / 4 : ℝ))) * ‖(jacobiInverseSzego a b z)⁻¹‖ := h₁
      _ ≤ jacobiOuterRowBound a b * (Q * ‖z‖ ^ (-(1 / 4 : ℝ))) * (B * ‖z‖ ^ (a / 2)) :=
        mul_le_mul_of_nonneg_left hDI (by positivity)
      _ = _ := by
        rw [show a / 2 - 1 / 4 = -(1 / 4 : ℝ) + a / 2 by ring, Real.rpow_add ht]
        dsimp [C]
        ring

/-- Correct columnwise endpoint growth at one, including integrable negative b. -/
theorem jacobiOuterParametrix_right_growth (a b : ℝ) :
    ∃ C > (0 : ℝ), ∀ z ∈ jacobiOuterDomain, ‖z - 1‖ ≤ 1 / 2 → ∀ i : Fin 2,
      ‖jacobiOuterParametrix a b z i 0‖ ≤ C * ‖z - 1‖ ^ (-(b / 2) - 1 / 4) ∧
      ‖jacobiOuterParametrix a b z i 1‖ ≤ C * ‖z - 1‖ ^ (b / 2 - 1 / 4) := by
  let B := (2 : ℝ) ^ |a + b| * (2 : ℝ) ^ |b / 2|
  let Q := (2 : ℝ) ^ |(1 / 4 : ℝ)|
  let C := jacobiOuterRowBound a b * Q * B
  have hR := jacobiOuterRowBound_pos a b
  have hC : 0 < C := by dsimp [C, Q, B]; positivity
  refine ⟨C, hC, fun z hz hn i => ?_⟩
  have ht : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (jacobiOuterDomain_ne_one hz))
  have hCore := jacobiOuterCore_right_bound hz hn
  obtain ⟨h₀, h₁⟩ := jacobiOuterParametrix_column_bounds a b z
    (by positivity : 0 ≤ Q * ‖z - 1‖ ^ (-(1 / 4 : ℝ))) hCore i
  have hD := jacobiInverseSzego_right_bound a b hz hn
  have hDI := jacobiInverseSzego_inv_right_bound a b hz hn
  constructor
  · calc
      _ ≤ jacobiOuterRowBound a b * (Q * ‖z - 1‖ ^ (-(1 / 4 : ℝ))) * ‖jacobiInverseSzego a b z‖ := h₀
      _ ≤ jacobiOuterRowBound a b * (Q * ‖z - 1‖ ^ (-(1 / 4 : ℝ))) * (B * ‖z - 1‖ ^ (-(b / 2))) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = _ := by
        rw [show -(b / 2) - 1 / 4 = -(1 / 4 : ℝ) + -(b / 2) by ring, Real.rpow_add ht]
        dsimp [C]
        ring
  · calc
      _ ≤ jacobiOuterRowBound a b * (Q * ‖z - 1‖ ^ (-(1 / 4 : ℝ))) * ‖(jacobiInverseSzego a b z)⁻¹‖ := h₁
      _ ≤ jacobiOuterRowBound a b * (Q * ‖z - 1‖ ^ (-(1 / 4 : ℝ))) * (B * ‖z - 1‖ ^ (b / 2)) :=
        mul_le_mul_of_nonneg_left hDI (by positivity)
      _ = _ := by
        rw [show b / 2 - 1 / 4 = -(1 / 4 : ℝ) + b / 2 by ring, Real.rpow_add ht]
        dsimp [C]
        ring

/-- The scalar normalization in (58), with its real power made explicit. -/
theorem jacobiInverseSzegoInfinity_eq (a b : ℝ) :
    jacobiInverseSzegoInfinity a b = (((2 : ℝ) ^ (a + b) : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold jacobiInverseSzegoInfinity
  push_cast
  congr 1
  ring

/-- The exact displayed power formula in the single-cut root coordinate. -/
theorem jacobiInverseSzego_eq_cpow (a b : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    jacobiInverseSzego a b z = (1 + jacobiOuterRoot z) ^ (a : ℂ) *
      (1 + (jacobiOuterRoot z)⁻¹) ^ (b : ℂ) := by
  have hq := jacobiOuterRoot_re_pos hz
  have hqi : 0 < ((jacobiOuterRoot z)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hq (Complex.normSq_pos.mpr (jacobiOuterRoot_ne_zero hz))
  have hp : 1 + jacobiOuterRoot z ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hpi : 1 + (jacobiOuterRoot z)⁻¹ ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  rw [Complex.cpow_def_of_ne_zero hp, Complex.cpow_def_of_ne_zero hpi, ← Complex.exp_add]
  unfold jacobiInverseSzego
  congr 1
  ring

/-- The standard Szegő convention, reciprocal to the displayed D of (58). -/
def jacobiSzego (a b : ℝ) (z : ℂ) : ℂ := (jacobiInverseSzego a b z)⁻¹

/-- Actual full traces of the standard Szegő factor have product w. -/
theorem jacobiSzego_trace_product (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ U L : ℂ, Tendsto (jacobiSzego a b) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 U) ∧
      Tendsto (jacobiSzego a b) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 L) ∧
      U * L = (SymplecticOrthogonal.jacobiWeight a b x : ℂ) := by
  obtain ⟨hU, hL⟩ := jacobiInverseSzego_boundary a b hx
  refine ⟨_, _, hU.inv₀ (jacobiInverseSzegoBoundary_ne_zero _ _ _),
    hL.inv₀ (jacobiInverseSzegoBoundary_ne_zero _ _ _), ?_⟩
  rw [← mul_inv, jacobiInverseSzegoBoundary_product_weight a b hx, inv_inv]
  rfl

/-- The constant conjugating matrix used literally in (57). -/
def jacobiOuterM : RHMatrix := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![1, Complex.I; Complex.I, 1]
private def jacobiOuterMInv : RHMatrix :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![1, -Complex.I; -Complex.I, 1]

private theorem jacobiOuter_sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
  have h := congrArg Complex.ofReal (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using h

private theorem jacobiOuterM_inv : jacobiOuterM⁻¹ = jacobiOuterMInv := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiOuterM, jacobiOuterMInv, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf
  all_goals simp [Complex.I_sq, inv_pow, jacobiOuter_sqrt_two_sq]
  all_goals norm_num

/-- Literal M-conjugation formula, fixing every sign in the fourth-root matrix. -/
theorem jacobiOuterCore_eq_M (u : ℂ) :
    jacobiOuterCore u = jacobiOuterM⁻¹ * rhDiagonal u⁻¹ u * jacobiOuterM := by
  rw [jacobiOuterM_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiOuterCore, jacobiOuterM, jacobiOuterMInv, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf
  all_goals simp [Complex.I_sq, inv_pow, jacobiOuter_sqrt_two_sq]
  all_goals ring

/-- Formula (57), with every diagonal power and M factor literal. -/
theorem jacobiOuterParametrix_eq_paper (a b : ℝ) (z : ℂ) :
    jacobiOuterParametrix a b z =
      rhDiagonal (jacobiInverseSzegoInfinity a b)⁻¹ (jacobiInverseSzegoInfinity a b) *
        jacobiOuterM⁻¹ * rhDiagonal (jacobiOuterQuarter z)⁻¹ (jacobiOuterQuarter z) *
        jacobiOuterM * rhDiagonal (jacobiInverseSzego a b z) (jacobiInverseSzego a b z)⁻¹ := by
  rw [jacobiOuterParametrix, jacobiOuterCore_eq_M]
  simp only [mul_assoc]

/-- The normalized outer Jacobi RHP, with actual full boundary traces and
its correct weighted endpoint growth. -/
structure JacobiOuterRH (a b : ℝ) (P : ℂ → RHMatrix) : Prop where
  analytic : AnalyticOnNhd ℂ P jacobiOuterDomain
  jump : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ U L : RHMatrix,
    Tendsto P (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 U) ∧
    Tendsto P (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 L) ∧
    U = L * jacobiOuterJump (SymplecticOrthogonal.jacobiWeight a b x : ℂ)
  infinity : (fun z => P z - 1) =O[cocompact ℂ] (fun z : ℂ => z⁻¹)
  left_growth : ∃ C > (0 : ℝ), ∀ z ∈ jacobiOuterDomain, ‖z‖ ≤ 1 / 2 → ∀ i : Fin 2,
    ‖P z i 0‖ ≤ C * ‖z‖ ^ (-(a / 2) - 1 / 4) ∧
    ‖P z i 1‖ ≤ C * ‖z‖ ^ (a / 2 - 1 / 4)
  right_growth : ∃ C > (0 : ℝ), ∀ z ∈ jacobiOuterDomain, ‖z - 1‖ ≤ 1 / 2 → ∀ i : Fin 2,
    ‖P z i 0‖ ≤ C * ‖z - 1‖ ^ (-(b / 2) - 1 / 4) ∧
    ‖P z i 1‖ ≤ C * ‖z - 1‖ ^ (b / 2 - 1 / 4)
  determinant : ∀ z ∈ jacobiOuterDomain, (P z).det = 1

/-- A concrete solution of the outer problem for every real pair of
exponents; in particular it covers the full admissible Jacobi range. -/
theorem jacobiOuterParametrix_solves (a b : ℝ) :
    JacobiOuterRH a b (jacobiOuterParametrix a b) where
  analytic := fun _ hz => analyticAt_jacobiOuterParametrix a b hz
  jump := fun _ hx => jacobiOuterParametrix_trace_jump a b hx
  infinity := jacobiOuterParametrix_isBigO_cocompact a b
  left_growth := jacobiOuterParametrix_left_growth a b
  right_growth := jacobiOuterParametrix_right_growth a b
  determinant := fun _ hz => det_jacobiOuterParametrix a b hz

end PainleveOrthogonalSymplectic
