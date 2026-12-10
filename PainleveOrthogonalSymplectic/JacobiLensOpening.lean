import PainleveOrthogonalSymplectic.JacobiFIKJump
import PainleveOrthogonalSymplectic.JacobiConformalPhase
import PainleveOrthogonalSymplectic.JacobiOuterParametrix
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The finite Jacobi transformations (46) and (52), in the uniformizing
root coordinate of the actual outer parametrix. -/

open Complex Filter Set SymplecticOrthogonal
open scoped Matrix Matrix.Norms.Operator Topology

namespace PainleveOrthogonalSymplectic

open private continuous_rhDiagonalPair from PainleveOrthogonalSymplectic.RHOriginJump
open private tendsto_complex_inv_cocompact from PainleveOrthogonalSymplectic.JacobiFIKMatrix

noncomputable section

/-- The off-cut holomorphic branch of (47). -/
def jacobiLensPhase (z : ℂ) : ℂ := z * (1 + jacobiOuterRoot z) ^ 2

theorem analyticOnNhd_jacobiLensPhase : AnalyticOnNhd ℂ jacobiLensPhase jacobiOuterDomain := by
  intro z hz
  exact analyticAt_id.mul ((analyticAt_const.add (analyticAt_jacobiOuterRoot hz)).pow 2)

private theorem jacobiOuterRoot_sq (z : ℂ) :
    jacobiOuterRoot z ^ 2 = jacobiOuterRatio z := by
  rw [jacobiOuterRoot, show (1 / 2 : ℂ) = 2⁻¹ by norm_num]
  change Complex.sqrt (jacobiOuterRatio z) ^ 2 = _
  simp [Complex.sqrt]

private theorem one_sub_jacobiOuterRoot_ne_zero {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    1 - jacobiOuterRoot z ≠ 0 := by
  intro he
  have h := jacobiOuterRoot_sq z
  rw [show jacobiOuterRoot z = 1 from (sub_eq_zero.mp he).symm] at h
  simp only [one_pow, jacobiOuterRatio] at h
  exact inv_ne_zero (jacobiOuterDomain_ne_zero hz) (by linear_combination h)

theorem jacobiLensPhase_eq_ratio {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    jacobiLensPhase z = (1 + jacobiOuterRoot z) / (1 - jacobiOuterRoot z) := by
  have hz₀ := jacobiOuterDomain_ne_zero hz
  apply (eq_div_iff (one_sub_jacobiOuterRoot_ne_zero hz)).mpr
  unfold jacobiLensPhase
  calc
    _ = (1 + jacobiOuterRoot z) * (z * (1 - jacobiOuterRoot z ^ 2)) := by ring
    _ = _ := by rw [jacobiOuterRoot_sq, jacobiOuterRatio, sub_sub_cancel, mul_inv_cancel₀ hz₀, mul_one]

/-- Strict phase separation on the whole off-cut domain. -/
theorem one_lt_norm_jacobiLensPhase {z : ℂ} (hz : z ∈ jacobiOuterDomain) : 1 < ‖jacobiLensPhase z‖ := by
  have hu := jacobiOuterRoot_re_pos hz
  let u := jacobiOuterRoot z
  have hNorm : ‖1 - u‖ < ‖1 + u‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith [show 0 < u.re from hu]
  rw [jacobiLensPhase_eq_ratio hz, norm_div]
  exact (lt_div_iff₀ (norm_pos_iff.mpr (one_sub_jacobiOuterRoot_ne_zero hz))).mpr
    (by simpa only [one_mul] using hNorm)

theorem jacobiLensPhase_ne_zero {z : ℂ} (hz : z ∈ jacobiOuterDomain) : jacobiLensPhase z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans (one_lt_norm_jacobiLensPhase hz))

private theorem jacobi_sqrt_re_nonneg (z : ℂ) : 0 ≤ (Complex.sqrt z).re := by
  rw [show Complex.sqrt z = z ^ (2⁻¹ : ℂ) by simp [Complex.sqrt, one_div], Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

private theorem jacobi_sqrt_re_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < (Complex.sqrt z).re := by
  rw [show Complex.sqrt z = z ^ (2⁻¹ : ℂ) by simp [Complex.sqrt, one_div], Complex.cpow_inv_two_re]
  apply Real.sqrt_pos_of_pos
  rcases hz with hp | hi
  · linarith [norm_nonneg z]
  · have habs := Complex.abs_re_lt_norm.mpr hi
    linarith [neg_abs_le z.re]

private theorem jacobi_sqrt_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (Complex.sqrt z).im := by
  rw [show Complex.sqrt z = z ^ (2⁻¹ : ℂ) by simp [Complex.sqrt, one_div], Complex.cpow_inv_two_im_eq_sqrt hz]
  exact Real.sqrt_nonneg _

private theorem jacobi_sqrt_im_nonpos {z : ℂ} (hz : z.im < 0) : (Complex.sqrt z).im ≤ 0 := by
  rw [show Complex.sqrt z = z ^ (2⁻¹ : ℂ) by simp [Complex.sqrt, one_div],
    Complex.cpow_inv_two_im_eq_neg_sqrt hz]
  exact neg_nonpos.mpr (Real.sqrt_nonneg _)

private theorem jacobi_sqrt_im_pos_of_negative_real {z : ℂ} (hz : 0 ≤ z.im) (hr : z.re < 0) :
    0 < (Complex.sqrt z).im := by
  rw [show Complex.sqrt z = z ^ (2⁻¹ : ℂ) by simp [Complex.sqrt, one_div], Complex.cpow_inv_two_im_eq_sqrt hz]
  exact Real.sqrt_pos_of_pos (by linarith [norm_nonneg z])

private theorem jacobiSqrt_div_re_pos {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    0 < (Complex.sqrt (z - 1) / Complex.sqrt z).re := by
  have hS : ∀ w : ℂ, Complex.sqrt w ^ 2 = w := fun w => by simp [Complex.sqrt]
  have hsz : Complex.sqrt z ≠ 0 := by
    intro he
    apply jacobiOuterDomain_ne_zero hz
    simpa [he] using (hS z).symm
  rw [Complex.div_re]
  rw [← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr hsz)
  have hNonneg : 0 ≤ (Complex.sqrt (z - 1)).im * (Complex.sqrt z).im := by
    by_cases hn : 0 ≤ z.im
    · exact mul_nonneg (jacobi_sqrt_im_nonneg (by simpa using hn)) (jacobi_sqrt_im_nonneg hn)
    · have hn := lt_of_not_ge hn
      exact mul_nonneg_of_nonpos_of_nonpos (jacobi_sqrt_im_nonpos (by simpa using hn)) (jacobi_sqrt_im_nonpos hn)
  by_cases hi : z.im = 0
  · rcases hz with hbad | hl | hr
    · exact (hbad hi).elim
    · have hPos := mul_pos (jacobi_sqrt_im_pos_of_negative_real (by simp [hi])
          (by simp; linarith : (z - 1).re < 0)) (jacobi_sqrt_im_pos_of_negative_real hi.ge hl)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (jacobi_sqrt_re_nonneg _) (jacobi_sqrt_re_nonneg _)) hPos
    · have hPositive := mul_pos (jacobi_sqrt_re_pos (Or.inl (by simp; linarith : 0 < (z - 1).re)))
        (jacobi_sqrt_re_pos (Or.inl (by linarith : 0 < z.re)))
      exact add_pos_of_pos_of_nonneg hPositive hNonneg
  · have hi' : (z - 1).im ≠ 0 := by simpa using hi
    exact add_pos_of_pos_of_nonneg
      (mul_pos (jacobi_sqrt_re_pos (Or.inr hi')) (jacobi_sqrt_re_pos (Or.inr hi))) hNonneg

/-- The two explicit square-root formulas agree everywhere off the finite cut. -/
theorem jacobiLensPhase_eq_jacobiPhi {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    jacobiLensPhase z = jacobiPhi z := by
  have hc : ∀ w : ℂ, Complex.sqrt w ^ 2 = w := fun w => by simp [Complex.sqrt]
  have hp := jacobiSqrt_div_re_pos hz
  have hR := jacobiOuterRoot_re_pos hz
  have hroot : Complex.sqrt (z - 1) / Complex.sqrt z = jacobiOuterRoot z := by
    have he : (Complex.sqrt (z - 1) / Complex.sqrt z) ^ 2 = jacobiOuterRoot z ^ 2 := by
      rw [div_pow, hc, hc, jacobiOuterRoot_sq, jacobiOuterRatio_eq z (jacobiOuterDomain_ne_zero hz)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
    · exact he
    · rw [he, Complex.neg_re] at hp
      exact False.elim (by linarith)
  have hsz : Complex.sqrt z ≠ 0 := by
    intro he
    apply jacobiOuterDomain_ne_zero hz
    simpa [he] using (hc z).symm
  rw [jacobiLensPhase, ← hroot, jacobiPhi]
  let s := Complex.sqrt z
  let t := Complex.sqrt (z - 1)
  change z * (1 + t / s) ^ 2 = 2 * z - 1 + 2 * s * t
  calc
    _ = (s + t) ^ 2 := by
      have hs : s ^ 2 = z := hc z
      rw [← hs, ← mul_pow]
      congr 1
      rw [mul_add, mul_one, mul_div_cancel₀ _ hsz]
    _ = _ := by linear_combination hc z + hc (z - 1)

private def jacobiLensPhaseUpper (x : ℝ) : ℂ :=
  (x : ℂ) * (1 + (((1 - x) / x) ^ (1 / 2 : ℝ) : ℝ) * Complex.I) ^ 2

private def jacobiLensPhaseLower (x : ℝ) : ℂ :=
  (x : ℂ) * (1 - (((1 - x) / x) ^ (1 / 2 : ℝ) : ℝ) * Complex.I) ^ 2

private theorem jacobiLensPhase_boundary {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto jacobiLensPhase (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (jacobiLensPhaseUpper x)) ∧
    Tendsto jacobiLensPhase (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (jacobiLensPhaseLower x)) := by
  have h := jacobiOuterRoot_boundary hx
  constructor
  · exact (tendsto_id.mono_left nhdsWithin_le_nhds).mul (h.1.const_add 1 |>.pow 2)
  · change Tendsto (fun z => z * (1 + jacobiOuterRoot z) ^ 2) _ _
    simpa only [jacobiLensPhaseLower, sub_eq_add_neg, neg_mul, id_eq] using
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul (h.2.const_add 1 |>.pow 2))

private theorem jacobiLensPhase_boundary_mul {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    jacobiLensPhaseLower x * jacobiLensPhaseUpper x = 1 := by
  let r : ℝ := ((1 - x) / x) ^ (1 / 2 : ℝ)
  have hr : r ^ 2 = (1 - x) / x := by
    dsimp [r]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hx.2.le) hx.1.le)]
  have hI := Complex.I_sq
  have hrC : (r : ℂ) ^ 2 = (1 - (x : ℂ)) / (x : ℂ) := by exact_mod_cast hr
  have hRen : (x : ℂ) * (1 + (r : ℂ) ^ 2) = 1 := by
    rw [hrC, mul_add, mul_one, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx.1.ne')]
    ring
  change (x : ℂ) * (1 - (r : ℂ) * I) ^ 2 * ((x : ℂ) * (1 + (r : ℂ) * I) ^ 2) = 1
  calc
    _ = ((x : ℂ) * (1 - (r : ℂ) ^ 2 * I ^ 2)) ^ 2 := by ring
    _ = _ := by rw [hI, mul_neg_one, sub_neg_eq_add, hRen, one_pow]

/-- Right factor of finite transformation (46). -/
def jacobiLensGauge (N : ℕ) (t : ℝ) (z p : ℂ) : RHMatrix :=
  rhDiagonal (Complex.exp (-(t : ℂ) / (2 * z)) * (p ^ N)⁻¹)
    (Complex.exp ((t : ℂ) / (2 * z)) * p ^ N)

/-- The normalized finite matrix `T` in (46). -/
def jacobiLensT {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) (z : ℂ) : RHMatrix :=
  rhDiagonal ((4 : ℂ) ^ (n + 1)) ((4 : ℂ) ^ (n + 1))⁻¹ * jacobiFIKMatrix ha hb ht n z *
    jacobiLensGauge (n + 1) t z (jacobiLensPhase z)

set_option backward.isDefEq.respectTransparency false in
theorem analyticOnNhd_jacobiLensT {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    AnalyticOnNhd ℂ (jacobiLensT ha hb ht n) jacobiOuterDomain := by
  intro z hz
  have hz₀ := jacobiOuterDomain_ne_zero hz
  have hP := (analyticOnNhd_jacobiLensPhase z hz).pow (n + 1)
  have hF := analyticOnNhd_jacobiFIKMatrix ha hb ht n z (mem_jacobiOuterDomain_iff.mp hz)
  have hExp : AnalyticAt ℂ (fun w : ℂ => (t : ℂ) / (2 * w)) z :=
    analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero two_ne_zero hz₀)
  have hLeft : AnalyticAt ℂ (fun w : ℂ => cexp (-(t : ℂ) / (2 * w)) * (jacobiLensPhase w ^ (n + 1))⁻¹) z := by
    have hE : AnalyticAt ℂ (fun w : ℂ => cexp (-(t : ℂ) / (2 * w))) z := by
      simpa only [Function.comp_def, Pi.neg_apply, neg_div] using hExp.neg.cexp
    have hP' : AnalyticAt ℂ (fun w => (jacobiLensPhase w ^ (n + 1))⁻¹) z :=
      hP.inv (pow_ne_zero _ (jacobiLensPhase_ne_zero hz))
    exact hE.mul hP'
  have hRight : AnalyticAt ℂ (fun w : ℂ => cexp ((t : ℂ) / (2 * w)) * jacobiLensPhase w ^ (n + 1)) z :=
    hExp.cexp.mul hP
  exact (analyticAt_const.mul hF).mul (analyticAt_rhDiagonal_comp hLeft hRight)

/-- Normalization of (46), with the exact factor four from the phase. -/
theorem tendsto_jacobiLensT_cocompact {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (jacobiLensT ha hb ht n) (cocompact ℂ) (𝓝 1) := by
  let N := n + 1
  let d : ℂ := (4 : ℂ) ^ N
  let D := rhDiagonal d d⁻¹
  let V (z : ℂ) := (1 + jacobiOuterRoot z) ^ 2
  have hV : Tendsto V (cocompact ℂ) (𝓝 (4 : ℂ)) := by
    have hBase := tendsto_complex_inv_cocompact.const_sub (1 : ℂ)
    have hRatio : Tendsto jacobiOuterRatio (cocompact ℂ) (𝓝 (1 : ℂ)) := by
      change Tendsto (fun x : ℂ => 1 - x⁻¹) (cocompact ℂ) (𝓝 (1 : ℂ))
      simpa only [sub_zero] using hBase
    have hRoot : Tendsto jacobiOuterRoot (cocompact ℂ) (𝓝 (1 : ℂ)) := by
      have hc : ContinuousAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) 1 :=
        ((analyticAt_id (𝕜 := ℂ) (z := (1 : ℂ))).cpow analyticAt_const (by simp [slitPlane])).continuousAt
      change Tendsto (fun z => jacobiOuterRatio z ^ (1 / 2 : ℂ)) (cocompact ℂ) (𝓝 (1 : ℂ))
      simpa only [Complex.one_cpow, Function.comp_def] using hc.tendsto.comp hRatio
    convert (hRoot.const_add 1).pow 2 using 1
    norm_num
  have hTemp : Tendsto (fun z : ℂ => (t : ℂ) / (2 * z)) (cocompact ℂ) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_zero] using
      tendsto_complex_inv_cocompact.const_mul ((t : ℂ) * 2⁻¹)
  have hVPow : Tendsto (fun z => V z ^ N) (cocompact ℂ) (𝓝 d) := hV.pow N
  have hd : d ≠ 0 := pow_ne_zero _ (by norm_num)
  have hGauge : Tendsto (fun z => jacobiLensGauge N t z (V z)) (cocompact ℂ) (𝓝 (rhDiagonal d⁻¹ d)) := by
    have hPair := (hTemp.neg.cexp.mul (hVPow.inv₀ hd)).prodMk_nhds (hTemp.cexp.mul hVPow)
    simpa only [jacobiLensGauge, Function.comp_def, neg_div, neg_zero, Complex.exp_zero, one_mul] using
      continuous_rhDiagonalPair.continuousAt.tendsto.comp hPair
  have hLim := ((jacobiFIKNormalized_tendsto ha hb ht n).const_mul D).mul hGauge
  have hOne : D * 1 * rhDiagonal d⁻¹ d = 1 := by
    rw [mul_one, show D = rhDiagonal d d⁻¹ from rfl, rhDiagonal_mul_diagonal,
      mul_inv_cancel₀ hd, inv_mul_cancel₀ hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  rw [hOne] at hLim
  apply hLim.congr'
  filter_upwards [] with z
  change D * jacobiFIKNormalized ha hb ht n z * jacobiLensGauge N t z (V z) = _
  have hDiag : (Matrix.diagonal ![(z ^ N)⁻¹, z ^ N] : RHMatrix) =
      rhDiagonal (z ^ N)⁻¹ (z ^ N) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  rw [jacobiFIKNormalized_eq_mul_diagonal, ← show n + 1 = N from rfl, hDiag]
  change D * (jacobiFIKMatrix ha hb ht n z * rhDiagonal (z ^ N)⁻¹ (z ^ N)) *
      jacobiLensGauge N t z (V z) = D * jacobiFIKMatrix ha hb ht n z * jacobiLensGauge N t z (z * V z)
  simp only [mul_assoc]
  have hK : rhDiagonal (z ^ N)⁻¹ (z ^ N) * jacobiLensGauge N t z (V z) = jacobiLensGauge N t z (z * V z) := by
    rw [jacobiLensGauge, jacobiLensGauge, rhDiagonal_mul_diagonal, mul_pow, mul_inv]
    congr 1 <;> ring
  rw [hK]

private theorem jacobiLensGauge_interval_product (N : ℕ) (t : ℝ) {x : ℝ}
    (p m w : ℂ) (hmp : m * p = 1) :
    rhUpper (w * Complex.exp (-(t : ℂ) / (x : ℂ))) * jacobiLensGauge N t x p =
      jacobiLensGauge N t x m * !![(p ^ N)⁻¹ ^ 2, w; 0, (p ^ N) ^ 2] := by
  have hp : p ≠ 0 := by intro he; rw [he, mul_zero] at hmp; exact zero_ne_one hmp
  have hm : m = p⁻¹ := eq_inv_of_mul_eq_one_left hmp
  subst m
  have hpN : p ^ N ≠ 0 := pow_ne_zero _ hp
  have he : Complex.exp (-(t : ℂ) / (x : ℂ)) * Complex.exp ((t : ℂ) / (2 * (x : ℂ))) =
      Complex.exp (-(t : ℂ) / (2 * (x : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    <;> ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiLensGauge, rhUpper, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two, inv_pow, inv_inv,
      pow_two, mul_assoc]
  · field_simp
  · calc
      _ = (Complex.exp (-(t : ℂ) / (x : ℂ)) * Complex.exp ((t : ℂ) / (2 * (x : ℂ)))) * (p ^ N * w) := by ring
      _ = _ := by rw [he]
  · field_simp

/-- The algebraic opening of the oriented interval jump into two triangular
lens factors and the exact outer jump (54). -/
theorem jacobiLens_opening_factorization (u w : ℂ) (hu : u ≠ 0) (hw : w ≠ 0) :
    !![u⁻¹ ^ 2, w; 0, u ^ 2] =
      rhLower (u ^ 2 / w) * jacobiOuterJump w * rhLower (u⁻¹ ^ 2 / w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhLower, jacobiOuterJump, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
  all_goals field_simp <;> ring

private theorem tendsto_jacobiLensGauge {α : Type*} {l : Filter α} {N : ℕ} {t : ℝ}
    {z p : α → ℂ} {z₀ p₀ : ℂ} (hz : Tendsto z l (𝓝 z₀)) (hp : Tendsto p l (𝓝 p₀))
    (hz₀ : z₀ ≠ 0) (hp₀ : p₀ ≠ 0) :
    Tendsto (fun s => jacobiLensGauge N t (z s) (p s)) l (𝓝 (jacobiLensGauge N t z₀ p₀)) := by
  have ha := tendsto_const_nhds.div (hz.const_mul (2 : ℂ)) (mul_ne_zero two_ne_zero hz₀)
    (f := fun _ : α => (t : ℂ))
  have hb := hp.pow N
  have hPair := (ha.neg.cexp.mul (hb.inv₀ (pow_ne_zero _ hp₀))).prodMk_nhds (ha.cexp.mul hb)
  simpa only [jacobiLensGauge, Function.comp_def, neg_div, Pi.div_apply] using
    continuous_rhDiagonalPair.continuousAt.tendsto.comp hPair

/-- The actual transformed FIK matrix has the exact oriented interval jump
before the triangular lens factors. -/
theorem jacobiLensT_trace_jump {a b t x : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (hx : x ∈ Ioo 0 1) :
    ∃ U L : RHMatrix,
      Tendsto (jacobiLensT ha hb ht n) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 U) ∧
      Tendsto (jacobiLensT ha hb ht n) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 L) ∧
      U = L * !![((jacobiLensPhaseUpper x) ^ (n + 1))⁻¹ ^ 2, (jacobiWeight a b x : ℂ);
        0, ((jacobiLensPhaseUpper x) ^ (n + 1)) ^ 2] := by
  obtain ⟨UY, LY, hUY, hLY, hJ⟩ := jacobiFIKMatrix_trace_jump ha hb ht n hx
  let B := rhDiagonal ((4 : ℂ) ^ (n + 1)) ((4 : ℂ) ^ (n + 1))⁻¹
  let Jp := jacobiLensGauge (n + 1) t x (jacobiLensPhaseUpper x)
  let Jm := jacobiLensGauge (n + 1) t x (jacobiLensPhaseLower x)
  have hmp := jacobiLensPhase_boundary_mul hx
  have hp : jacobiLensPhaseUpper x ≠ 0 := by intro h; rw [h, mul_zero] at hmp; exact zero_ne_one hmp
  have hm : jacobiLensPhaseLower x ≠ 0 := by intro h; rw [h, zero_mul] at hmp; exact zero_ne_one hmp
  have hgx := jacobiLensPhase_boundary hx
  refine ⟨B * UY * Jp, B * LY * Jm,
    (hUY.const_mul B).mul (tendsto_jacobiLensGauge (tendsto_id.mono_left nhdsWithin_le_nhds) hgx.1
      (Complex.ofReal_ne_zero.mpr hx.1.ne') hp),
    (hLY.const_mul B).mul (tendsto_jacobiLensGauge (tendsto_id.mono_left nhdsWithin_le_nhds) hgx.2
      (Complex.ofReal_ne_zero.mpr hx.1.ne') hm), ?_⟩
  rw [hJ, mul_assoc B LY _]
  have hWeight : (inverseJacobiWeight a b t x : ℂ) =
      (jacobiWeight a b x : ℂ) * Complex.exp (-(t : ℂ) / (x : ℂ)) := by
    rw [inverseJacobiWeight, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg]
  rw [hWeight]
  have hEx : rhUpper ((jacobiWeight a b x : ℂ) * cexp (-(t : ℂ) / x)) * Jp =
      Jm * !![((jacobiLensPhaseUpper x) ^ (n + 1))⁻¹ ^ 2, (jacobiWeight a b x : ℂ);
        0, ((jacobiLensPhaseUpper x) ^ (n + 1)) ^ 2] :=
    jacobiLensGauge_interval_product (n + 1) t _ _ _ hmp
  change B * (LY * rhUpper _) * Jp = _
  simp only [mul_assoc]
  rw [hEx]

/-- Analytic weight used in the upper and lower lens factors. The time
deformation has already been removed by (46). -/
def jacobiLensWeight (a b : ℝ) (z : ℂ) : ℂ := z ^ (a : ℂ) * (1 - z) ^ (b : ℂ)

theorem jacobiLensWeight_ne_zero (a b : ℝ) {z : ℂ} (hz : z ∈ jacobiOuterDomain) :
    jacobiLensWeight a b z ≠ 0 :=
  mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (jacobiOuterDomain_ne_zero hz)))
    (cpow_ne_zero_iff.mpr (Or.inl (sub_ne_zero.mpr (Ne.symm (jacobiOuterDomain_ne_one hz)))))

private theorem analyticAt_jacobiLensWeight (a b : ℝ) {z : ℂ} (hz : z ∈ slitPlane)
    (h₁ : 1 - z ∈ slitPlane) : AnalyticAt ℂ (jacobiLensWeight a b) z :=
  (analyticAt_id.cpow analyticAt_const hz).mul ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const h₁)

private theorem jacobiLensWeight_real (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    jacobiLensWeight a b x = (jacobiWeight a b x : ℂ) := by
  rw [jacobiLensWeight, jacobiWeight, Complex.ofReal_mul]
  change (x : ℂ) ^ (a : ℂ) * (1 - (x : ℂ)) ^ (b : ℂ) = (↑(x ^ a) : ℂ) * ↑((1 - x) ^ b)
  rw [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le),
    Complex.ofReal_sub, Complex.ofReal_one]

/-- Lower triangular entry of the time-independent lens jump (53). -/
def jacobiLensDecay (N : ℕ) (a b : ℝ) (z : ℂ) : ℂ := (jacobiLensPhase z ^ (2 * N))⁻¹ / jacobiLensWeight a b z

private theorem continuous_rhLower : Continuous rhLower := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [rhLower] <;> fun_prop

private theorem tendsto_jacobiLensDecay {l : Filter ℂ} {p : ℂ} {a b x : ℝ}
    (hx : x ∈ Ioo 0 1) (N : ℕ) (hl : l ≤ 𝓝 (x : ℂ)) (hp : Tendsto jacobiLensPhase l (𝓝 p))
    (hp₀ : p ≠ 0) :
    Tendsto (jacobiLensDecay N a b) l (𝓝 ((p ^ (2 * N))⁻¹ / (jacobiWeight a b x : ℂ))) := by
  have hw := (analyticAt_jacobiLensWeight a b (z := (x : ℂ)) (Or.inl (by simpa using hx.1))
    (Or.inl (by simp; linarith [hx.2]))).continuousAt.tendsto.mono_left hl
  rw [jacobiLensWeight_real a b hx] at hw
  exact ((hp.pow _).inv₀ (pow_ne_zero _ hp₀)).div hw
    (Complex.ofReal_ne_zero.mpr (jacobiWeight_pos hx).ne')

/-- The lens opening itself, with the upper and lower interior sets supplied
by the fixed contour geometry. -/
def jacobiLensS {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (upper lower : Set ℂ) (z : ℂ) : RHMatrix := by
  classical
  exact if z ∈ upper then jacobiLensT ha hb ht n z * rhLower (-jacobiLensDecay (n + 1) a b z)
    else if z ∈ lower then jacobiLensT ha hb ht n z * rhLower (jacobiLensDecay (n + 1) a b z)
    else jacobiLensT ha hb ht n z

/-- The opened matrix has the actual outer jump across every interior point
of the interval where both lens interiors reach the cut. -/
theorem jacobiLensS_trace_jump {a b t x : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (hx : x ∈ Ioo 0 1) (upper lower : Set ℂ)
    (hU : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ), z ∈ upper)
    (hL : ∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] (x : ℂ), z ∉ upper ∧ z ∈ lower) :
    ∃ U L : RHMatrix,
      Tendsto (jacobiLensS ha hb ht n upper lower) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 U) ∧
      Tendsto (jacobiLensS ha hb ht n upper lower) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 L) ∧
      U = L * jacobiOuterJump (jacobiWeight a b x : ℂ) := by
  obtain ⟨Up, Lm, hUp, hLm, hJ⟩ := jacobiLensT_trace_jump ha hb ht n hx
  let p := jacobiLensPhaseUpper x
  let m := jacobiLensPhaseLower x
  let w : ℂ := jacobiWeight a b x
  have hmp : m * p = 1 := jacobiLensPhase_boundary_mul hx
  have hp : p ≠ 0 := by intro h; rw [h, mul_zero] at hmp; exact zero_ne_one hmp
  have hm : m ≠ 0 := by intro h; rw [h, zero_mul] at hmp; exact zero_ne_one hmp
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.mpr (jacobiWeight_pos hx).ne'
  have hP := jacobiLensPhase_boundary hx
  let u := p ^ (n + 1)
  let dU := u⁻¹ ^ 2 / w
  let dL := u ^ 2 / w
  have hUlim : Tendsto (jacobiLensDecay (n + 1) a b) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 dU) := by
    simpa only [dU, u, ← inv_pow, pow_mul, mul_comm 2] using
      tendsto_jacobiLensDecay hx (n + 1) nhdsWithin_le_nhds hP.1 hp
  have hLlim : Tendsto (jacobiLensDecay (n + 1) a b) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 dL) := by
    have hinv : m = p⁻¹ := eq_inv_of_mul_eq_one_left hmp
    have h := tendsto_jacobiLensDecay (a := a) (b := b) hx (n + 1) nhdsWithin_le_nhds hP.2 hm
    change Tendsto _ _ (𝓝 ((m ^ (2 * (n + 1)))⁻¹ / w)) at h
    rw [hinv, inv_pow, inv_inv, mul_comm 2, pow_mul] at h
    exact h
  have hUL := continuous_rhLower.continuousAt.tendsto.comp hUlim.neg
  have hLL := continuous_rhLower.continuousAt.tendsto.comp hLlim
  refine ⟨Up * rhLower (-dU), Lm * rhLower dL, (hUp.mul hUL).congr' ?_, (hLm.mul hLL).congr' ?_, ?_⟩
  · filter_upwards [hU] with z hz
    simp [jacobiLensS, hz, Function.comp_def]
  · filter_upwards [hL] with z hz
    simp [jacobiLensS, hz.1, hz.2, Function.comp_def]
  · have hFact := jacobiLens_opening_factorization u w (pow_ne_zero _ hp) hw
    change Up = Lm * !![u⁻¹ ^ 2, w; 0, u ^ 2] at hJ
    have hCancel : rhLower dU * rhLower (-dU) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rhLower, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hJ, hFact]
    simp only [← show dL = u ^ 2 / w from rfl, ← show dU = u⁻¹ ^ 2 / w from rfl]
    simp only [mul_assoc, hCancel, mul_one]
    rfl

/-- The lens error is exponentially small on compact subsets away from the
cut, with an explicit base strictly below one. -/
theorem exists_jacobiLensDecay_uniform {K : Set ℂ} (hK : IsCompact K)
    (hD : K ⊆ jacobiOuterDomain) (h₀ : ∀ z ∈ K, z ∈ slitPlane)
    (h₁ : ∀ z ∈ K, 1 - z ∈ slitPlane) (a b : ℝ) :
    ∃ C > 0, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ N : ℕ, ∀ z ∈ K, ‖jacobiLensDecay N a b z‖ ≤ C * q ^ N := by
  by_cases hEmpty : K = ∅
  · exact ⟨1, by norm_num, 1 / 2, by norm_num, fun _ z hz => False.elim (by simpa [hEmpty] using hz)⟩
  have hNonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
  obtain ⟨p, hp, hMin⟩ := hK.exists_isMinOn hNonempty (analyticOnNhd_jacobiLensPhase.continuousOn.mono hD).norm
  have hp₁ := one_lt_norm_jacobiLensPhase (hD hp)
  have hWeight : ContinuousOn (fun z => (jacobiLensWeight a b z)⁻¹) K := by
    intro z hz
    exact ((analyticAt_jacobiLensWeight a b (h₀ z hz) (h₁ z hz)).continuousAt.inv₀
      (jacobiLensWeight_ne_zero a b (hD hz))).continuousWithinAt
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hWeight).isBounded.exists_norm_le
  let q := (‖jacobiLensPhase p‖ ^ 2)⁻¹
  have hq : q ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨inv_pos.mpr (by positivity), inv_lt_one_of_one_lt₀ (by nlinarith)⟩
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), q, hq, fun N z hz => ?_⟩
  rw [jacobiLensDecay, div_eq_mul_inv, norm_mul, mul_comm]
  apply mul_le_mul ((hB _ ⟨z, hz, rfl⟩).trans (le_max_left _ _)) _ (by positivity)
    (zero_le_one.trans (le_max_right _ _))
  have hLow : ‖jacobiLensPhase p‖ ≤ ‖jacobiLensPhase z‖ := hMin hz
  rw [norm_inv, norm_pow, pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hLow 2)) _

end
end PainleveOrthogonalSymplectic
