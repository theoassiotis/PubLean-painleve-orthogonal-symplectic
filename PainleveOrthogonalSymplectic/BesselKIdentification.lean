module

public import PainleveOrthogonalSymplectic.BesselInfinityNormalization
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! The Wronskian determination of the decaying modified Bessel solution. -/

open Complex Filter Set
open scoped Matrix Topology

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The modified Bessel ODE on the positive real argument, expressed in its three jets. -/
def BesselArgumentODEAt (a : ℂ) (x : ℝ) (f df ddf : ℂ) : Prop :=
  (x : ℂ) ^ 2 * ddf + (x : ℂ) * df - ((x : ℂ) ^ 2 + a ^ 2) * f = 0

/-- The scaled Wronskian with the sign for which the pair `I, K` gives one. -/
def scaledBesselWronskian (x : ℝ) (f df g dg : ℂ) : ℂ :=
  (x : ℂ) * (df * g - f * dg)

theorem besselI_ofReal_argumentJets (a : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => besselI a (y : ℂ)) (deriv (besselI a) (x : ℂ)) x ∧
    HasDerivAt (fun y : ℝ => deriv (besselI a) (y : ℂ))
      (deriv (deriv (besselI a)) (x : ℂ)) x ∧
    BesselArgumentODEAt a x (besselI a (x : ℂ)) (deriv (besselI a) (x : ℂ))
      (deriv (deriv (besselI a)) (x : ℂ)) := by
  have hSlit : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have hI := analyticAt_besselI a hSlit
  exact ⟨hI.differentiableAt.hasDerivAt.comp_ofReal,
    hI.deriv.differentiableAt.hasDerivAt.comp_ofReal, besselI_ode a hSlit⟩

/-- The ODE cancels every term in the derivative of the scaled Wronskian. -/
theorem hasDerivAt_scaledBesselWronskian_eq_zero
    {a : ℂ} {x : ℝ} (hx : x ≠ 0)
    {f df ddf g dg ddg : ℝ → ℂ}
    (hf : HasDerivAt f (df x) x) (hdf : HasDerivAt df (ddf x) x)
    (hg : HasDerivAt g (dg x) x) (hdg : HasDerivAt dg (ddg x) x)
    (hOf : BesselArgumentODEAt a x (f x) (df x) (ddf x))
    (hOg : BesselArgumentODEAt a x (g x) (dg x) (ddg x)) :
    HasDerivAt (fun y => scaledBesselWronskian y (f y) (df y) (g y) (dg y)) 0 x := by
  have hX : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
    (hasDerivAt_id (x : ℂ)).comp_ofReal
  have hW := hX.mul ((hdf.mul hg).sub (hf.mul hdg))
  have hE : (1 : ℂ) * (df x * g x - f x * dg x) +
      (x : ℂ) * (ddf x * g x + df x * dg x - (df x * dg x + f x * ddg x)) = 0 := by
    unfold BesselArgumentODEAt at hOf hOg
    apply (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hx))
    linear_combination g x * hOf - f x * hOg
  simp only [Pi.sub_apply, Pi.mul_apply, hE] at hW
  exact hW

/-- Constancy on any open connected positive real interval on which both jet
families solve the same Bessel equation. -/
theorem scaledBesselWronskian_eq_of_ode {a : ℂ} {s : Set ℝ} {f df ddf g dg ddg : ℝ → ℂ}
    (hs : IsOpen s) (hc : IsPreconnected s) (hs₀ : ∀ x ∈ s, x ≠ 0)
    (hf : ∀ x ∈ s, HasDerivAt f (df x) x ∧ HasDerivAt df (ddf x) x ∧
      BesselArgumentODEAt a x (f x) (df x) (ddf x))
    (hg : ∀ x ∈ s, HasDerivAt g (dg x) x ∧ HasDerivAt dg (ddg x) x ∧
      BesselArgumentODEAt a x (g x) (dg x) (ddg x))
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    scaledBesselWronskian x (f x) (df x) (g x) (dg x) =
      scaledBesselWronskian y (f y) (df y) (g y) (dg y) := by
  have hD (z : ℝ) (hz : z ∈ s) :
      HasDerivAt (fun t => scaledBesselWronskian t (f t) (df t) (g t) (dg t)) 0 z :=
    hasDerivAt_scaledBesselWronskian_eq_zero (hs₀ z hz)
      (hf z hz).1 (hf z hz).2.1 (hg z hz).1 (hg z hz).2.1 (hf z hz).2.2 (hg z hz).2.2
  exact hs.is_const_of_deriv_eq_zero hc
    (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hD z hz).deriv) hx hy



/-- The unit leading values of the growing and decaying scalars and their
normalized derivatives imply the limiting Wronskian. The product of the
growing and decaying normalizing factors is `2x`. -/
theorem tendsto_scaledBesselWronskian_of_normalized_jets {f df g dg p q : ℝ → ℂ}
    (hScale : ∀ᶠ x in atTop, p x * q x = 2 * (x : ℂ))
    (hf : Tendsto (fun x => p x * f x) atTop (𝓝 1))
    (hdf : Tendsto (fun x => p x * df x) atTop (𝓝 1))
    (hg : Tendsto (fun x => q x * g x) atTop (𝓝 1))
    (hdg : Tendsto (fun x => q x * dg x) atTop (𝓝 (-1))) :
    Tendsto (fun x => scaledBesselWronskian x (f x) (df x) (g x) (dg x)) atTop (𝓝 1) := by
  have hlim := ((hdf.mul hg).sub (hf.mul hdg)).div_const (2 : ℂ)
  norm_num at hlim
  apply hlim.congr'
  filter_upwards [hScale] with x hx
  have he : (p x * df x * (q x * g x) - p x * f x * (q x * dg x)) / 2 =
      (p x * q x) * (df x * g x - f x * dg x) / 2 := by ring
  change (p x * df x * (q x * g x) - p x * f x * (q x * dg x)) / 2 = _
  rw [he, hx, scaledBesselWronskian]
  ring

/-- A Wronskian constant on a positive real tail equals its limit at infinity. -/
theorem scaledBesselWronskian_eq_one_of_tendsto {a : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {f df ddf g dg ddg : ℝ → ℂ}
    (hf : ∀ x ∈ Ioi r, HasDerivAt f (df x) x ∧ HasDerivAt df (ddf x) x ∧
      BesselArgumentODEAt a x (f x) (df x) (ddf x))
    (hg : ∀ x ∈ Ioi r, HasDerivAt g (dg x) x ∧ HasDerivAt dg (ddg x) x ∧
      BesselArgumentODEAt a x (g x) (dg x) (ddg x))
    (hLim : Tendsto (fun x => scaledBesselWronskian x (f x) (df x) (g x) (dg x))
      atTop (𝓝 1)) {x : ℝ} (hx : r < x) :
    scaledBesselWronskian x (f x) (df x) (g x) (dg x) = 1 := by
  have hConst : Tendsto (fun y => scaledBesselWronskian y (f y) (df y) (g y) (dg y)) atTop
      (𝓝 (scaledBesselWronskian x (f x) (df x) (g x) (dg x))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop r] with y hy
    exact scaledBesselWronskian_eq_of_ode isOpen_Ioi (convex_Ioi r).isPreconnected
      (fun z hz => (hr.trans_lt hz).ne') hf hg hx hy
  exact tendsto_nhds_unique hConst hLim

/-- The exact normalization of the actual `I,K` pair follows from the
determinant-one statement for the explicit model in (33). -/
theorem scaledBesselWronskian_besselI_modelK {a x : ℝ} (ha : -1 < a) (hx : 0 < x) :
    scaledBesselWronskian x (besselI (a : ℂ) (x : ℂ)) (deriv (besselI (a : ℂ)) (x : ℂ))
      (besselModelK a (x : ℂ)) (deriv (besselModelK a) (x : ℂ)) = 1 := by
  have hx₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hw : (((x : ℂ) ^ 2) ^ (1 / 2 : ℂ)) = (x : ℂ) := by
    rw [← ofReal_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (sq_nonneg x), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    norm_num
  have hd := det_besselThetaModel ha (pow_ne_zero 2 hx₀)
  rw [besselThetaModel_eq_scalar, Matrix.det_mul, Matrix.det_mul, det_rhSectorFactor, mul_one] at hd
  have hL : (besselThetaLeft a).det = 1 := by
    rw [besselThetaLeft, Matrix.det_mul, det_rhLower, det_rhDiagonal, one_mul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')]
  rw [hL, one_mul, hw, Matrix.det_fin_two] at hd
  have hi : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  field_simp at hd
  ring_nf at hd
  simp only [hi] at hd
  unfold scaledBesselWronskian
  linear_combination hd

/-- For a noninteger order, the two normalized Wronskians against `I_a`
and `I_{-a}` determine both scalar jets of the actual `K_a`. -/
theorem eq_besselModelK_of_scaledBesselWronskians {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    (hs : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) {H DH : ℂ}
    (hPlus : scaledBesselWronskian x (besselI (a : ℂ) (x : ℂ))
      (deriv (besselI (a : ℂ)) (x : ℂ)) H DH = 1)
    (hMinus : scaledBesselWronskian x (besselI (-(a : ℂ)) (x : ℂ))
      (deriv (besselI (-(a : ℂ))) (x : ℂ)) H DH = 1) :
    H = besselModelK a (x : ℂ) ∧ DH = deriv (besselModelK a) (x : ℂ) := by
  have haNI : ¬ isNonnegativeInteger a := by
    rintro ⟨m, rfl⟩
    apply hs
    rw [Complex.ofReal_natCast, mul_comm]
    exact Complex.sin_nat_mul_pi m
  let c : ℂ := (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * (a : ℂ)))
  have hConn : besselModelK a = fun z => c * (besselI (-(a : ℂ)) z - besselI (a : ℂ) z) := by
    rw [besselModelK, dite_eq_right haNI]
    rfl
  have hSlit : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have hI := (analyticAt_besselI (a : ℂ) hSlit).differentiableAt.hasDerivAt
  have hIn := (analyticAt_besselI (-(a : ℂ)) hSlit).differentiableAt.hasDerivAt
  have hVal := congrFun hConn (x : ℂ)
  have hDeriv : deriv (besselModelK a) (x : ℂ) =
      c * (deriv (besselI (-(a : ℂ))) (x : ℂ) - deriv (besselI (a : ℂ)) (x : ℂ)) := by
    rw [hConn]
    exact ((hIn.sub hI).const_mul c).deriv
  have hK := scaledBesselWronskian_besselI_modelK ha hx
  unfold scaledBesselWronskian at hPlus hMinus hK
  have hKH : deriv (besselModelK a) (x : ℂ) * H - besselModelK a (x : ℂ) * DH = 0 := by
    rw [hVal, hDeriv]
    apply (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'))
    linear_combination c * (hMinus - hPlus)
  constructor
  · linear_combination besselModelK a (x : ℂ) * hPlus - H * hK -
      (x : ℂ) * besselI (a : ℂ) (x : ℂ) * hKH
  · linear_combination deriv (besselModelK a) (x : ℂ) * hPlus - DH * hK -
      (x : ℂ) * deriv (besselI (a : ℂ)) (x : ℂ) * hKH



/-- Identification on the positive real axis from the candidate's ODE and the
two limits of scaled Wronskians. The exact value and first argument derivative
are both determined on the tail. -/
theorem eq_besselModelK_of_ode_and_wronskian_limits {a r : ℝ} (ha : -1 < a) (hr : 0 ≤ r)
    (hs : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) {H DH DDH : ℝ → ℂ}
    (hODE : ∀ x ∈ Ioi r, HasDerivAt H (DH x) x ∧ HasDerivAt DH (DDH x) x ∧
      BesselArgumentODEAt (a : ℂ) x (H x) (DH x) (DDH x))
    (hPlus : Tendsto (fun x : ℝ => scaledBesselWronskian x (besselI (a : ℂ) (x : ℂ))
      (deriv (besselI (a : ℂ)) (x : ℂ)) (H x) (DH x)) atTop (𝓝 1))
    (hMinus : Tendsto (fun x : ℝ => scaledBesselWronskian x (besselI (-(a : ℂ)) (x : ℂ))
      (deriv (besselI (-(a : ℂ))) (x : ℂ)) (H x) (DH x)) atTop (𝓝 1))
    {x : ℝ} (hx : r < x) :
    H x = besselModelK a (x : ℂ) ∧ DH x = deriv (besselModelK a) (x : ℂ) := by
  have hPlusJet (y : ℝ) (hy : y ∈ Ioi r) :=
    besselI_ofReal_argumentJets (a : ℂ) (hr.trans_lt (show r < y from hy))
  have hMinusJet (y : ℝ) (hy : y ∈ Ioi r) :=
    besselI_ofReal_argumentJets (-(a : ℂ)) (hr.trans_lt (show r < y from hy))
  have hODE' (y : ℝ) (hy : y ∈ Ioi r) :
      HasDerivAt H (DH y) y ∧ HasDerivAt DH (DDH y) y ∧
        BesselArgumentODEAt (-(a : ℂ)) y (H y) (DH y) (DDH y) := by
    simpa only [BesselArgumentODEAt, neg_sq] using hODE y hy
  exact eq_besselModelK_of_scaledBesselWronskians ha (hr.trans_lt hx) hs
    (scaledBesselWronskian_eq_one_of_tendsto hr hPlusJet hODE hPlus hx)
    (scaledBesselWronskian_eq_one_of_tendsto hr hMinusJet hODE' hMinus hx)

end PainleveOrthogonalSymplectic
