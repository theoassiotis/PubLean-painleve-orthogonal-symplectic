import PainleveOrthogonalSymplectic.JacobiLocalErrorOrigin
import PainleveOrthogonalSymplectic.JacobiFiniteErrorGluing
import PainleveOrthogonalSymplectic.JacobiFiniteLensGeometry
import PainleveOrthogonalSymplectic.JacobiLeftParametrixUniform
import Batteries.Tactic.OpenPrivate

/-! The two left Jacobi lens interiors are pullbacks of the model Riemann–Hilbert
sectors. The conformal derivative at zero is negative, so the physical upper
lens maps to the lower model sector. The geometry is independent of the rank. -/

open Set Filter
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

open private arg_ne_of_mem_rhDomain eventually_lt_arg_iff eventually_arg_lt_iff
  from PainleveOrthogonalSymplectic.RHOriginJump

open private eventually_arg_on_rhSide from PainleveOrthogonalSymplectic.RHOriginJump
open private jacobiLocalParametrix_lens_trace from PainleveOrthogonalSymplectic.JacobiLocalParametrix
open private continuous_rhLower analyticAt_jacobiLensWeight from PainleveOrthogonalSymplectic.JacobiLensOpening
open private tendsto_matrix_inv_of_det_one from PainleveOrthogonalSymplectic.JacobiFiniteErrorMatrix

/-- The lower model sector pulled back by the left conformal coordinate. -/
def jacobiLeftLensUpperSector (N : ℕ) : Set ℂ :=
  jacobiLocalCoordinate N ⁻¹' (rhDomain ∩ {ξ | ξ.arg < -2 * Real.pi / 3})

/-- The upper model sector pulled back by the left conformal coordinate. -/
def jacobiLeftLensLowerSector (N : ℕ) : Set ℂ :=
  jacobiLocalCoordinate N ⁻¹' (rhDomain ∩ {ξ | 2 * Real.pi / 3 < ξ.arg})

/-- The physical upper lens, restricted to the left disk. -/
def jacobiLeftLensUpper (N : ℕ) (R : ℝ) : Set ℂ :=
  Metric.ball 0 R ∩ jacobiLeftLensUpperSector N

/-- The physical lower lens, restricted to the left disk. -/
def jacobiLeftLensLower (N : ℕ) (R : ℝ) : Set ℂ :=
  Metric.ball 0 R ∩ jacobiLeftLensLowerSector N

private theorem rhRay_real_mul_iff {c : ℝ} (hc : 0 < c) (j : Fin 3) (ξ : ℂ) :
    (c : ℂ) * ξ ∈ rhRay j ↔ ξ ∈ rhRay j := by
  rw [rhRay_iff_coordinate, rhRay_iff_coordinate,
    show star (rhRayDir j) * ((c : ℂ) * ξ) = (c : ℂ) * (star (rhRayDir j) * ξ) by ring]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, sub_zero, mul_eq_zero, hc.ne', false_or, mul_pos_iff_of_pos_left hc]

private theorem rhDomain_real_mul_iff {c : ℝ} (hc : 0 < c) (ξ : ℂ) :
    (c : ℂ) * ξ ∈ rhDomain ↔ ξ ∈ rhDomain := by
  simp only [rhDomain, mem_ofPred_eq, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero,
    hc.ne', false_or, rhRay_real_mul_iff hc]

private theorem jacobiLocalCoordinate_eq_real_mul (N : ℕ) (z : ℂ) :
    jacobiLocalCoordinate N z = (((N : ℝ) ^ 2 : ℝ) : ℂ) * jacobiLocalCoordinate 1 z := by
  simp [jacobiLocalCoordinate]

/-- Positive-rank lens contours and interiors are rank-independent. -/
theorem jacobiLeftLens_rank_independent {N : ℕ} (hN : 0 < N) (R : ℝ) :
    jacobiLeftLensUpper N R = jacobiLeftLensUpper 1 R ∧
    jacobiLeftLensLower N R = jacobiLeftLensLower 1 R := by
  have h : 0 < (N : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hN) _
  constructor <;> ext z <;>
    simp only [jacobiLeftLensUpper, jacobiLeftLensLower, jacobiLeftLensUpperSector,
      jacobiLeftLensLowerSector, mem_inter_iff, mem_preimage,
      mem_ofPred_eq, jacobiLocalCoordinate_eq_real_mul N z, rhDomain_real_mul_iff h,
      Complex.arg_real_mul _ h]

private theorem exists_ball_jacobiLocalCoordinate_im_zero (N : ℕ) :
    ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) δ, z.im = 0 →
      (jacobiLocalCoordinate N z).im = 0 := by
  obtain ⟨δ, hδ, hphase⟩ := Metric.eventually_nhds_iff.mp jacobiConformalPhase_eq_logPhase
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro z hz hi
  have hzR : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using hi.symm)
  have hb : ‖z‖ < min δ 1 := by simpa using hz
  have hp := hphase (show dist z 0 < δ from by simpa using hb.trans_le (min_le_left _ _))
  have hz' : z.re < 1 := (Complex.re_le_norm z).trans_lt (hb.trans_le (min_le_right _ _))
  rcases lt_trichotomy z.re 0 with hneg | hzero | hpos
  · have he : z = -((-z.re : ℝ) : ℂ) := by rw [Complex.ofReal_neg, neg_neg, hzR]
    have hlog := jacobiLogPhase_negative (neg_pos.mpr hneg)
    rw [← he, ← hp] at hlog
    rw [jacobiLocalCoordinate, hlog, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_im]
  · have he : z = 0 := by rw [← hzR, hzero, Complex.ofReal_zero]
    simp [he, jacobiLocalCoordinate]
  · have hlog := jacobiLogPhase_upperCut hpos hz'
    rw [hzR, ← hp] at hlog
    rw [jacobiLocalCoordinate, hlog, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_im]

/-- On a fixed small disk, the opened physical lens and the origin factor of
RHP 2.1 select the same branch for every positive rank and every shape. -/
theorem exists_ball_jacobiLeftLens_sector_coherence :
    ∃ δ > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) δ, ∀ {N : ℕ}, 0 < N →
      ∀ z ∈ Metric.ball (0 : ℂ) R, jacobiLocalCoordinate N z ∈ rhDomain →
        (z ∈ jacobiLeftLensUpper N R → 0 < z.im) ∧
        (z ∈ jacobiLeftLensLower N R → z.im < 0) ∧
        ∀ a : ℝ, rhSectorFactor a (jacobiLocalCoordinate N z) =
          jacobiLocalLensSector a (jacobiLeftLensUpper N R) (jacobiLeftLensLower N R) z := by
  obtain ⟨δi, hδi, hi⟩ := exists_ball_jacobiLocalCoordinate_side_reversal (N := 1) (by decide)
  obtain ⟨δr, hδr, hr⟩ := exists_ball_jacobiLocalCoordinate_im_zero 1
  refine ⟨min δi δr, lt_min hδi hδr, ?_⟩
  intro R hR N hN z hz hdom
  have hp : 0 < (N : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hN) _
  have hIm : (jacobiLocalCoordinate N z).im = (N : ℝ)^2 * (jacobiLocalCoordinate 1 z).im := by
    simp only [jacobiLocalCoordinate_eq_real_mul N z, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  have hzI := hi _ ((Metric.ball_subset_ball (hR.2.le.trans (min_le_left _ _))) hz)
  have hzR := hr _ ((Metric.ball_subset_ball (hR.2.le.trans (min_le_right _ _))) hz)
  have hU (h : z ∈ jacobiLeftLensUpper N R) : 0 < z.im := by
    have ha : (jacobiLocalCoordinate N z).arg < -2 * Real.pi / 3 := h.2.2
    have hh := Complex.arg_neg_iff.mp (ha.trans (by linarith [Real.pi_pos]))
    rcases lt_trichotomy z.im 0 with hl | he | hu
    · exact False.elim ((not_lt_of_ge (by rw [hIm]; exact (mul_pos hp (hzI.2 hl)).le)) hh)
    · rw [hIm, hzR he, mul_zero] at hh
      linarith
    · exact hu
  have hL (h : z ∈ jacobiLeftLensLower N R) : z.im < 0 := by
    have ha : 2 * Real.pi / 3 < (jacobiLocalCoordinate N z).arg := h.2.2
    have ha₀ : 0 < (jacobiLocalCoordinate N z).arg := (by linarith [Real.pi_pos] : 0 < 2 * Real.pi / 3).trans ha
    have hp' := Complex.arg_nonneg_iff.mp ha₀.le
    rcases lt_trichotomy z.im 0 with hl | he | hu
    · exact hl
    · have hi' : (jacobiLocalCoordinate N z).im = 0 := by rw [hIm, hzR he, mul_zero]
      have hs := slit_of_mem_rhDomain hdom
      have hr' : 0 < (jacobiLocalCoordinate N z).re := hs.resolve_right (by simp [hi'])
      have heq : (((jacobiLocalCoordinate N z).re : ℝ) : ℂ) = jacobiLocalCoordinate N z :=
        Complex.ext rfl (by simpa using hi'.symm)
      rw [← heq, Complex.arg_ofReal_of_nonneg hr'.le] at ha₀
      linarith
    · rw [hIm] at hp'
      exact False.elim ((not_le_of_gt (mul_neg_of_pos_of_neg hp (hzI.1 hu))) hp')
  refine ⟨hU, hL, fun a => ?_⟩
  classical
  have hu : z ∈ jacobiLeftLensUpper N R ↔ (jacobiLocalCoordinate N z).arg < -2 * Real.pi / 3 :=
    ⟨fun h => h.2.2, fun h => ⟨hz,hdom,h⟩⟩
  have hl : z ∈ jacobiLeftLensLower N R ↔ 2 * Real.pi / 3 < (jacobiLocalCoordinate N z).arg :=
    ⟨fun h => h.2.2, fun h => ⟨hz,hdom,h⟩⟩
  by_cases hU' : (jacobiLocalCoordinate N z).arg < -2 * Real.pi / 3
  · have hn : ¬ 2 * Real.pi / 3 < (jacobiLocalCoordinate N z).arg := by linarith [Real.pi_pos]
    rw [rhSectorFactor, ite_eq_right hn, ite_eq_left hU', jacobiLocalLensSector, ite_eq_left (hu.mpr hU')]
    rfl
  · rw [jacobiLocalLensSector, ite_eq_right (mt hu.mp hU'), rhSectorFactor, ite_eq_right hU', hl]

private theorem eventually_arg_upper_sector {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ξ in 𝓝[rhSide 1 (-(r : ℂ)) true] (-(r : ℂ)), 2 * Real.pi / 3 < ξ.arg := by
  have hside : rhSide 1 (-(r : ℂ)) true ⊆ {ξ : ℂ | 0 ≤ ξ.im} := by
    intro ξ hξ
    have hi : 0 < ξ.im := by simpa [rhSide, rhRayDir_middle] using hξ.2
    exact hi.le
  have hlim := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := -(r : ℂ)) (by simpa using hr) (by simp)
  exact (hlim.mono_left (nhdsWithin_mono _ hside)).eventually
    (lt_mem_nhds (by linarith [Real.pi_pos] : 2 * Real.pi / 3 < Real.pi))

private theorem eventually_arg_lower_sector {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ξ in 𝓝[rhSide 1 (-(r : ℂ)) false] (-(r : ℂ)), ξ.arg < -2 * Real.pi / 3 := by
  have hside : rhSide 1 (-(r : ℂ)) false ⊆ {ξ : ℂ | ξ.im < 0} := by
    intro ξ hξ
    simpa [rhSide, rhRayDir_middle] using hξ.2
  have hlim := Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := -(r : ℂ)) (by simpa using hr) (by simp)
  exact (hlim.mono_left (nhdsWithin_mono _ hside)).eventually
    (gt_mem_nhds (by linarith [Real.pi_pos] : -Real.pi < -2 * Real.pi / 3))

private theorem jacobiLeftLens_interval_sides_of_trace {N : ℕ} (hN : 0 < N)
    {R w : ℝ} (hw : 0 < w) (hRw : w < R)
    (htrace : Tendsto (jacobiLocalCoordinate N) (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ))
          (𝓝[rhSide 1 (-(jacobiHardEdgeRadius N w : ℂ)) false] (-(jacobiHardEdgeRadius N w : ℂ))) ∧
        Tendsto (jacobiLocalCoordinate N) (𝓝[{z : ℂ | z.im < 0}] (w : ℂ))
          (𝓝[rhSide 1 (-(jacobiHardEdgeRadius N w : ℂ)) true] (-(jacobiHardEdgeRadius N w : ℂ)))) :
    (∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (w : ℂ), z ∈ jacobiLeftLensUpper N R) ∧
    (∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] (w : ℂ),
      z ∉ jacobiLeftLensUpper N R ∧ z ∈ jacobiLeftLensLower N R) := by
  have hball : (w : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hw] using hRw
  have hr := jacobiHardEdgeRadius_pos hN hw
  have hup := htrace.1.eventually (eventually_arg_lower_sector hr)
  have hlow := htrace.2.eventually (eventually_arg_upper_sector hr)
  have hd : ∀ plus : Bool, ∀ᶠ ξ in 𝓝[rhSide 1 (-(jacobiHardEdgeRadius N w : ℂ)) plus]
      (-(jacobiHardEdgeRadius N w : ℂ)), ξ ∈ rhDomain := fun plus =>
    mem_of_superset self_mem_nhdsWithin inter_subset_left
  have hb : ∀ᶠ z in 𝓝 (w : ℂ), z ∈ Metric.ball 0 R := Metric.isOpen_ball.mem_nhds hball
  constructor
  · filter_upwards [hup, htrace.1.eventually (hd false), hb.filter_mono nhdsWithin_le_nhds]
      with z hz hD hB
    exact ⟨hB,hD,hz⟩
  · filter_upwards [hlow, htrace.2.eventually (hd true), hb.filter_mono nhdsWithin_le_nhds]
      with z hz hD hB
    refine ⟨fun hu => ?_, ⟨hB,hD,hz⟩⟩
    have hh : (jacobiLocalCoordinate N z).arg < -2 * Real.pi / 3 := hu.2.2
    linarith [Real.pi_pos]

/-- The actual half-plane approaches to the left physical interval enter the
two opened lens regions, giving the required full Euclidean traces of `S`. -/
theorem jacobiLeftLens_interval_sides {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ w : ℝ in 𝓝[>] 0,
      (∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (w : ℂ), z ∈ jacobiLeftLensUpper N R) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] (w : ℂ),
        z ∉ jacobiLeftLensUpper N R ∧ z ∈ jacobiLeftLensLower N R) := by
  have hsmall : ∀ᶠ w : ℝ in 𝓝[>] 0, w < R :=
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds
  filter_upwards [jacobiLocalCoordinate_full_cut_traces hN, self_mem_nhdsWithin, hsmall]
    with w htrace hw hRw
  exact jacobiLeftLens_interval_sides_of_trace hN hw hRw htrace

private theorem eventually_jacobiConformalPhase_re_logDeriv_pos :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → 0 < (z * deriv jacobiConformalPhase z / jacobiConformalPhase z).re := by
  let F := jacobiConformalFactor
  have hF : AnalyticAt ℂ F 0 := analyticAt_jacobiConformalFactor
  have hF₀ : F 0 = 1 := jacobiConformalFactor_zero
  have hC : ContinuousAt (fun z : ℂ => (1 + z * deriv F z / F z).re) 0 :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_const.add ((continuousAt_id.mul hF.deriv.continuousAt).div
        hF.continuousAt (by simp [hF₀])))
  have hP : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (1 + z * deriv F z / F z).re :=
    hC.tendsto.eventually (lt_mem_nhds (by simp [hF₀]))
  have hN : ∀ᶠ z in 𝓝 (0 : ℂ), F z ≠ 0 := hF.continuousAt.eventually_ne (by simp [hF₀])
  filter_upwards [hF.eventually_analyticAt, hN, hP] with z hz hn hp
  intro hz₀
  have hD : HasDerivAt jacobiConformalPhase ((-4) * F z + (-4) * z * deriv F z) z := by
    have hd := (((hasDerivAt_id z).const_mul (-4 : ℂ)).mul hz.differentiableAt.hasDerivAt)
    convert hd using 1
    · funext w
      exact jacobiConformalPhase_eq_factor w
    · simp only [id_eq]; ring
  have he : z * deriv jacobiConformalPhase z / jacobiConformalPhase z = 1 + z * deriv F z / F z := by
    rw [hD.deriv, jacobiConformalPhase_eq_factor]
    change z * ((-4) * F z + (-4) * z * deriv F z) / ((-4) * z * F z) = _
    field_simp
    ring
  rwa [he]

private theorem jacobiConformalPhase_circle_arg_hasDerivAt (r θ : ℝ)
    (hA : AnalyticAt ℂ jacobiConformalPhase (circleMap 0 r θ))
    (hS : jacobiConformalPhase (circleMap 0 r θ) ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ => (jacobiConformalPhase (circleMap 0 r t)).arg)
      ((circleMap 0 r θ) * deriv jacobiConformalPhase (circleMap 0 r θ) /
        jacobiConformalPhase (circleMap 0 r θ)).re θ := by
  let z := circleMap 0 r θ
  have hLog := (Complex.hasDerivAt_log hS).comp z hA.differentiableAt.hasDerivAt
  have hCircle := hLog.comp θ (hasDerivAt_circleMap 0 r θ)
  have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hCircle
  convert hIm using 1
  · funext t
    exact (Complex.log_im _).symm
  · change ((z * deriv jacobiConformalPhase z / jacobiConformalPhase z)).re =
      (((jacobiConformalPhase z)⁻¹ * deriv jacobiConformalPhase z) * (z * Complex.I)).im
    rw [show (jacobiConformalPhase z)⁻¹ * deriv jacobiConformalPhase z * (z * Complex.I) =
      (z * deriv jacobiConformalPhase z / jacobiConformalPhase z) * Complex.I by
        simp only [div_eq_mul_inv]; ring, Complex.mul_I_im]

private theorem circleMap_zero_re_eq (r θ : ℝ) : (circleMap 0 r θ).re = r * Real.cos θ := by
  simp only [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]

private theorem circleMap_zero_im_eq (r θ : ℝ) : (circleMap 0 r θ).im = r * Real.sin θ := by
  simp only [circleMap, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

/-- The model argument increases with the counterclockwise angle on either
open semicircle of every sufficiently small physical left matching circle. -/
theorem exists_jacobiLeftCircle_arg_strictMono :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) δ,
      StrictMonoOn (fun θ : ℝ => (jacobiConformalPhase (circleMap 0 r θ)).arg) (Ioo 0 Real.pi) ∧
      StrictMonoOn (fun θ : ℝ => (jacobiConformalPhase (circleMap 0 r θ)).arg) (Ioo (-Real.pi) 0) := by
  obtain ⟨δi, hδi, hi⟩ := exists_ball_jacobiLocalCoordinate_side_reversal (N := 1) (by decide)
  obtain ⟨δa, hδa, ha⟩ := Metric.eventually_nhds_iff.mp
    (analyticAt_jacobiConformalPhase.eventually_analyticAt.and
      eventually_jacobiConformalPhase_re_logDeriv_pos)
  refine ⟨min δi δa, lt_min hδi hδa, ?_⟩
  intro r hr
  have hnorm (θ : ℝ) : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
  have hA (θ : ℝ) : AnalyticAt ℂ jacobiConformalPhase (circleMap 0 r θ) ∧
      (circleMap 0 r θ ≠ 0 → 0 < (circleMap 0 r θ * deriv jacobiConformalPhase (circleMap 0 r θ) /
        jacobiConformalPhase (circleMap 0 r θ)).re) :=
    ha (by simpa only [dist_zero_right, hnorm] using hr.2.trans_le (min_le_right _ _))
  have hI (θ : ℝ) := hi (circleMap 0 r θ)
    (by simpa only [Metric.mem_ball, dist_zero_right, hnorm] using hr.2.trans_le (min_le_left _ _))
  have hS (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi ∨ θ ∈ Ioo (-Real.pi) 0) :
      jacobiConformalPhase (circleMap 0 r θ) ∈ Complex.slitPlane := by
    apply Or.inr
    rcases hθ with hθ | hθ
    · have hIm := (hI θ).1 (by
        rw [circleMap_zero_im_eq]
        exact mul_pos hr.1 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
      simpa [jacobiLocalCoordinate] using hIm.ne
    · have hIm := (hI θ).2 (by
        rw [circleMap_zero_im_eq]
        exact mul_neg_of_pos_of_neg hr.1 (Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1))
      simpa [jacobiLocalCoordinate] using hIm.ne'
  have hd (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi ∨ θ ∈ Ioo (-Real.pi) 0) :=
    jacobiConformalPhase_circle_arg_hasDerivAt r θ (hA θ).1 (hS θ hθ)
  have hp (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi ∨ θ ∈ Ioo (-Real.pi) 0) :
      0 < deriv (fun t : ℝ => (jacobiConformalPhase (circleMap 0 r t)).arg) θ := by
    rw [(hd θ hθ).deriv]
    exact (hA θ).2 (norm_pos_iff.mp (by simpa only [hnorm] using hr.1))
  constructor
  · exact strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun θ hθ => (hd θ (Or.inl hθ)).continuousAt.continuousWithinAt)
      (fun θ hθ => hp θ (Or.inl (by rwa [interior_Ioo] at hθ)))
  · exact strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun θ hθ => (hd θ (Or.inr hθ)).continuousAt.continuousWithinAt)
      (fun θ hθ => hp θ (Or.inr (by rwa [interior_Ioo] at hθ)))

private theorem circleMap_arg_eq_of_mem_sphere {r : ℝ} {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r) : circleMap 0 r z.arg = z := by
  have hn : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  rw [← hn, circleMap, zero_add, Complex.norm_mul_exp_arg_mul_I]

private theorem jacobiLocalCoordinate_arg_eq_phase {N : ℕ} (hN : 0 < N) (z : ℂ) :
    (jacobiLocalCoordinate N z).arg = (jacobiConformalPhase z).arg := by
  rw [jacobiLocalCoordinate_eq_real_mul N z, Complex.arg_real_mul _ (pow_pos (Nat.cast_pos.mpr hN) _)]
  simp [jacobiLocalCoordinate]

private theorem arg_mem_upper_arc {z : ℂ} (hz : 0 < z.im) : z.arg ∈ Ioo 0 Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩
  intro h
  have h' := Complex.arg_eq_zero_iff.mp h.symm
  exact hz.ne' h'.2

private theorem arg_mem_lower_arc {z : ℂ} (hz : z.im < 0) : z.arg ∈ Ioo (-Real.pi) 0 :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr hz⟩

/-- The sector on either open semicircle is determined by the physical real
coordinate of its actual inverse-ray attachment. This compares the disk
classification with the exterior polygon at the matching circle. -/
theorem exists_jacobiLeftCircle_sector_iff :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) δ, ∀ {N : ℕ}, 0 < N →
      (∀ {u z : ℂ}, u ∈ Metric.sphere (0 : ℂ) r → z ∈ Metric.sphere (0 : ℂ) r →
        0 < u.im → 0 < z.im → jacobiLocalCoordinate N u ∈ rhRay 2 →
        ((jacobiLocalCoordinate N z).arg < -2 * Real.pi / 3 ↔ u.re < z.re)) ∧
      (∀ {l z : ℂ}, l ∈ Metric.sphere (0 : ℂ) r → z ∈ Metric.sphere (0 : ℂ) r →
        l.im < 0 → z.im < 0 → jacobiLocalCoordinate N l ∈ rhRay 0 →
        (2 * Real.pi / 3 < (jacobiLocalCoordinate N z).arg ↔ l.re < z.re)) := by
  obtain ⟨δ, hδ, hMono⟩ := exists_jacobiLeftCircle_arg_strictMono
  refine ⟨δ, hδ, fun r hr N hN => ?_⟩
  have hRe (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) r) : z.re = r * Real.cos z.arg := by
    rw [← circleMap_zero_re_eq, circleMap_arg_eq_of_mem_sphere hz]
  obtain ⟨hUp, hLow⟩ := hMono r hr
  constructor
  · intro u z hu hz huIm hzIm huRay
    have harg : (jacobiLocalCoordinate N u).arg = -2 * Real.pi / 3 := by
      simpa [rhRayAngle] using rhRay_arg huRay
    rw [← harg, jacobiLocalCoordinate_arg_eq_phase hN z, jacobiLocalCoordinate_arg_eq_phase hN u,
      hRe u hu, hRe z hz, mul_lt_mul_iff_of_pos_left hr.1]
    have h := hUp.lt_iff_lt (arg_mem_upper_arc hzIm) (arg_mem_upper_arc huIm)
    rw [circleMap_arg_eq_of_mem_sphere hz, circleMap_arg_eq_of_mem_sphere hu] at h
    exact h.trans (Real.strictAntiOn_cos.lt_iff_gt
      (Ioo_subset_Icc_self (arg_mem_upper_arc huIm)) (Ioo_subset_Icc_self (arg_mem_upper_arc hzIm))).symm
  · intro l z hl hz hlIm hzIm hlRay
    have harg : (jacobiLocalCoordinate N l).arg = 2 * Real.pi / 3 := by
      simpa [rhRayAngle] using rhRay_arg hlRay
    rw [← harg, jacobiLocalCoordinate_arg_eq_phase hN z, jacobiLocalCoordinate_arg_eq_phase hN l,
      hRe l hl, hRe z hz, mul_lt_mul_iff_of_pos_left hr.1]
    have h := hLow.lt_iff_lt (arg_mem_lower_arc hlIm) (arg_mem_lower_arc hzIm)
    rw [circleMap_arg_eq_of_mem_sphere hz, circleMap_arg_eq_of_mem_sphere hl] at h
    have hNeg {w : ℂ} (hw : w.im < 0) : -w.arg ∈ Icc 0 Real.pi :=
      ⟨(neg_nonneg.mpr (arg_mem_lower_arc hw).2.le), (neg_le.mpr (arg_mem_lower_arc hw).1.le)⟩
    have hc := Real.strictAntiOn_cos.lt_iff_gt (hNeg hlIm) (hNeg hzIm)
    simp only [Real.cos_neg, neg_lt_neg_iff] at hc
    exact h.trans hc.symm

/-- Away from the actual model rays the pulled-back lens sector is locally constant. -/
theorem eventually_jacobiLeftLens_sectors {N : ℕ} {z : ℂ}
    (hc : ContinuousAt (jacobiLocalCoordinate N) z)
    (hD : jacobiLocalCoordinate N z ∈ rhDomain) :
    (∀ᶠ w in 𝓝 z, w ∈ jacobiLeftLensUpperSector N ↔ z ∈ jacobiLeftLensUpperSector N) ∧
    (∀ᶠ w in 𝓝 z, w ∈ jacobiLeftLensLowerSector N ↔ z ∈ jacobiLeftLensLowerSector N) := by
  have h := hc.tendsto.eventually (isOpen_rhDomain.mem_nhds hD)
  have hs := slit_of_mem_rhDomain hD
  have hu : (jacobiLocalCoordinate N z).arg ≠ -2 * Real.pi / 3 := by
    simpa [rhRayAngle] using arg_ne_of_mem_rhDomain hD 2
  have hl : (jacobiLocalCoordinate N z).arg ≠ 2 * Real.pi / 3 := by
    simpa [rhRayAngle] using arg_ne_of_mem_rhDomain hD 0
  constructor
  · filter_upwards [h, hc.tendsto.eventually (eventually_arg_lt_iff hs hu)] with w hw ha
    have hw' : jacobiLocalCoordinate N w ∈ rhDomain := hw
    simpa only [jacobiLeftLensUpperSector, mem_preimage, mem_inter_iff, mem_ofPred_eq,
      hw', hD, true_and] using ha
  · filter_upwards [h, hc.tendsto.eventually (eventually_lt_arg_iff hs hl)] with w hw ha
    have hw' : jacobiLocalCoordinate N w ∈ rhDomain := hw
    simpa only [jacobiLeftLensLowerSector, mem_preimage, mem_inter_iff, mem_ofPred_eq,
      hw', hD, true_and] using ha


/-- On a sufficiently small disk the model holomorphy domain pulls back off
the physical interval, uniformly over all positive ranks. -/
theorem exists_ball_jacobiLocalCoordinate_offPhysicalCut :
    ∃ δ > (0 : ℝ), ∀ {N : ℕ}, 0 < N → ∀ z ∈ Metric.ball (0 : ℂ) δ,
      jacobiLocalCoordinate N z ∈ rhDomain → -z ∈ Complex.slitPlane ∧ z ∈ jacobiOuterDomain := by
  obtain ⟨δ, hδ, hcut⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp jacobiLocalCoordinate_upperCut
  refine ⟨δ, hδ, fun {N} hN z hz hd => ?_⟩
  by_cases hi : z.im = 0
  · have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hi)
    rcases lt_trichotomy z.re 0 with hneg | hzero | hpos
    · exact ⟨Or.inl (by simpa [Complex.neg_re] using hneg), Or.inr (Or.inl hneg)⟩
    · have hz₀ : z = 0 := hz'.trans (by rw [hzero, Complex.ofReal_zero])
      exact False.elim (hd.1 (by simp [hz₀, jacobiLocalCoordinate]))
    · have hn : z.re < δ := (Complex.re_le_norm z).trans_lt (by simpa using hz)
      have he : jacobiLocalCoordinate N z = -(jacobiHardEdgeRadius N z.re : ℂ) :=
        (congrArg (jacobiLocalCoordinate N) hz').trans (hcut ⟨hpos, hn⟩ N)
      exact False.elim (hd.2 1 ⟨_, jacobiHardEdgeRadius_pos hN hpos, by rw [he, rhRayDir_middle]; ring⟩)
  · exact ⟨Or.inr (by simpa using hi), Or.inl hi⟩

private theorem jacobiLensS_eq_of_memberships
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    {upper lower U L : Set ℂ} {z : ℂ} (hu : z ∈ upper ↔ z ∈ U) (hl : z ∈ lower ↔ z ∈ L) :
    jacobiLensS ha hb ht n upper lower z = jacobiLensS ha hb ht n U L z := by
  by_cases hp : z ∈ upper
  · simp only [jacobiLensS, hp, hu.mp hp, ↓reduceIte]
  · have hp' := mt hu.mpr hp
    by_cases hq : z ∈ lower
    · simp only [jacobiLensS, hp, hp', hq, hl.mp hq, ↓reduceIte]
    · simp only [jacobiLensS, hp, hp', hq, mt hl.mpr hq, ↓reduceIte]

/-- The actual finite left error is bounded near zero using the pulled-back
lens sectors. The global lens interiors agree with the local sectors inside
the left disk. The finite model time in (104) is `2*N²*t`. -/
theorem exists_ball_jacobiLeftFiniteError_bound
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (hModel : ModelRH a (2*((n+1:ℕ):ℝ)^2*t) Ψ C) :
    ∃ η > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) η, ∀ upper lower : Set ℂ,
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ upper ↔ z ∈ jacobiLeftLensUpper (n+1) R) →
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ lower ↔ z ∈ jacobiLeftLensLower (n+1) R) →
      ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ δ ≤ R ∧ ∀ z ∈ Metric.ball (0 : ℂ) δ,
        jacobiLocalCoordinate (n+1) z ∈ rhDomain →
        ‖jacobiFiniteErrorMatrix ha hb ht.le n R Ψ upper lower z‖ ≤ K := by
  obtain ⟨ηg, hηg, hg⟩ := exists_ball_jacobiLeftLens_sector_coherence
  obtain ⟨ηc, hηc, hc⟩ := exists_ball_jacobiLocalCoordinate_offPhysicalCut
  refine ⟨min ηg ηc, lt_min hηg hηc, ?_⟩
  intro R hR upper lower hU hL
  let U := jacobiLeftLensUpper (n+1) R
  let L := jacobiLeftLensLower (n+1) R
  obtain ⟨δ, K, hδ, hK, hbnd⟩ := exists_ball_jacobiLensS_localParametrix_inv_bound ha hb ht n hModel U L
  refine ⟨min δ R, K, lt_min hδ hR.1, hK, min_le_right _ _, ?_⟩
  intro z hz hD
  have hRz : z ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball (min_le_right _ _) hz
  have hnorm : ‖z‖ < δ := by simpa using Metric.ball_subset_ball (min_le_left _ _) hz
  have hphys := hc (Nat.succ_pos n) z
    (Metric.ball_subset_ball (hR.2.le.trans (min_le_right _ _)) hRz) hD
  obtain ⟨hiU, hiL, hsec⟩ := hg R ⟨hR.1, hR.2.trans_le (min_le_left _ _)⟩
    (Nat.succ_pos n) z hRz hD
  have he := jacobiLensS_eq_of_memberships ha hb ht.le n (hU z hRz) (hL z hRz)
  simpa only [jacobiFiniteErrorMatrix, jacobiFiniteErrorParametrix, hRz, ↓reduceIte, he] using
    hbnd z hnorm hphys.1 hphys.2 hD hiU hiL (hsec a)

private theorem jacobiLeftFiniteError_interval_common_trace_of_data
    {a b t w : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (hw : w ∈ Ioo 0 1) (R : ℝ) (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ)
    (hU : ∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ upper ↔ z ∈ jacobiLeftLensUpper (n+1) R)
    (hL : ∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ lower ↔ z ∈ jacobiLeftLensLower (n+1) R)
    (hside : (∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (w : ℂ), z ∈ jacobiLeftLensUpper (n+1) R) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] (w : ℂ),
        z ∉ jacobiLeftLensUpper (n+1) R ∧ z ∈ jacobiLeftLensLower (n+1) R))
    {p m : RHMatrix}
    (hp : Tendsto (jacobiLocalParametrix (n+1) a b Ψ) (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 p))
    (hm : Tendsto (jacobiLocalParametrix (n+1) a b Ψ) (𝓝[{z : ℂ | z.im < 0}] (w : ℂ)) (𝓝 m))
    (hDU : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (w : ℂ), (jacobiLocalParametrix (n+1) a b Ψ z).det = 1)
    (hDL : ∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] (w : ℂ), (jacobiLocalParametrix (n+1) a b Ψ z).det = 1)
    (hj : p = m * jacobiOuterJump (SymplecticOrthogonal.jacobiWeight a b w : ℂ)) :
    ∃ Q : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
        (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 Q) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
        (𝓝[{z : ℂ | z.im < 0}] (w : ℂ)) (𝓝 Q) := by
  let lU := 𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)
  let lL := 𝓝[{z : ℂ | z.im < 0}] (w : ℂ)
  let P := jacobiLocalParametrix (n+1) a b Ψ
  have hdet {l : Filter ℂ} [l.NeBot] {A : RHMatrix} (h : Tendsto P l (𝓝 A))
      (h1 : ∀ᶠ z in l, (P z).det = 1) : A.det = 1 := by
    exact tendsto_nhds_unique ((continuous_id.matrix_det.continuousAt.tendsto).comp h)
      (tendsto_const_nhds.congr' (h1.mono fun _ hz => hz.symm))
  have hUP : ∀ᶠ z in lU, z ∈ upper := hside.1.mono fun z hz => (hU z hz.1).mpr hz
  have hLP : ∀ᶠ z in lL, z ∉ upper ∧ z ∈ lower := hside.2.mono fun z hz =>
    ⟨mt (hU z hz.2.1).mp hz.1, (hL z hz.2.1).mpr hz.2⟩
  have hUeq : jacobiFiniteErrorParametrix a b R (n+1) Ψ =ᶠ[lU] P := by
    filter_upwards [hside.1] with z hz
    simp only [jacobiFiniteErrorParametrix, hz.1, ↓reduceIte, P]
  have hLeq : jacobiFiniteErrorParametrix a b R (n+1) Ψ =ᶠ[lL] P := by
    filter_upwards [hside.2] with z hz
    simp only [jacobiFiniteErrorParametrix, hz.2.1, ↓reduceIte, P]
  have : lU.NeBot := nhdsWithin_upper_real_neBot w
  have : lL.NeBot := nhdsWithin_lower_real_neBot w
  exact jacobiFiniteError_interval_common_trace ha hb ht n hw R Ψ upper lower hUP hLP
    hUeq hLeq hp hm hDU hDL (hdet hp hDU) (hdet hm hDL) hj

/-- The full Euclidean upper and lower traces of the literal finite ratio
coincide on the physical interval next to the left endpoint. -/
theorem jacobiLeftFiniteError_interval_common_trace
    {a b t x : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix} (hModel : ModelRH a x Ψ C)
    {R : ℝ} (hR : 0 < R) (upper lower : Set ℂ)
    (hU : ∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ upper ↔ z ∈ jacobiLeftLensUpper (n+1) R)
    (hL : ∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ lower ↔ z ∈ jacobiLeftLensLower (n+1) R) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ Q : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
        (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 Q) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
        (𝓝[{z : ℂ | z.im < 0}] (w : ℂ)) (𝓝 Q) := by
  have hN : 0 < n+1 := Nat.succ_pos n
  obtain ⟨δ, hδ, hP⟩ := exists_ball_jacobiLocalParametrix_analytic_det hN b hModel
  have hcast : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [jacobiLeftLens_interval_sides hN hR,
    jacobiLocalParametrix_interval_jump hN b hModel, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    hcast.eventually (Metric.ball_mem_nhds (0 : ℂ) hδ)] with w hside htrace hw hB
  let lU := 𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)
  let lL := 𝓝[{z : ℂ | z.im < 0}] (w : ℂ)
  let P := jacobiLocalParametrix (n+1) a b Ψ
  have hB' : ∀ᶠ z in 𝓝 (w : ℂ), z ∈ Metric.ball (0 : ℂ) δ := Metric.isOpen_ball.mem_nhds hB
  obtain ⟨p, m, hp, hm, hj⟩ := htrace
  have hDU : ∀ᶠ z in lU, (P z).det = 1 := by
    filter_upwards [hside.1, self_mem_nhdsWithin (s := {z : ℂ | 0 < z.im}),
      hB'.filter_mono nhdsWithin_le_nhds] with z hz hi hB
    exact (hP z ⟨hB, Or.inr (by simpa using (show 0 < z.im from hi).ne')⟩ hz.2.1).2
  have hDL : ∀ᶠ z in lL, (P z).det = 1 := by
    filter_upwards [hside.2, self_mem_nhdsWithin (s := {z : ℂ | z.im < 0}),
      hB'.filter_mono nhdsWithin_le_nhds] with z hz hi hB
    exact (hP z ⟨hB, Or.inr (by simpa using (show z.im < 0 from hi).ne)⟩ hz.2.2.1).2
  exact jacobiLeftFiniteError_interval_common_trace_of_data ha hb ht n hw R Ψ upper lower
    hU hL hside hp hm hDU hDL hj

private theorem analyticAt_matrix_inv_of_eventually_det_one {A : ℂ → RHMatrix} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hdet : ∀ᶠ w in 𝓝 z, (A w).det = 1) :
    AnalyticAt ℂ (fun w => (A w)⁻¹) z := by
  have h := analyticAt_rhQuotient (f := fun _ : ℂ => (1 : RHMatrix)) analyticAt_const hA
  apply h.congr
  filter_upwards [hdet] with w hw
  simp [rhQuotient, Matrix.inv_def, hw]

private theorem analyticAt_jacobiLocalOriginErrorCore
    {N : ℕ} {a b t : ℝ} (ha : -1 < a) (ht : 0 ≤ t) {z : ℂ}
    (hz : -z ∈ Complex.slitPlane) (hz₁ : 1-z ∈ Complex.slitPlane)
    (hξ : jacobiLocalCoordinate N z ∈ Complex.slitPlane)
    (hξA : AnalyticAt ℂ (jacobiLocalCoordinate N) z)
    {Y A : ℂ → RHMatrix} (hY : AnalyticAt ℂ Y z)
    (hA : AnalyticAt ℂ (fun w => A (jacobiLocalCoordinate N w)) z)
    (hAd : ∀ᶠ w in 𝓝 z, (A (jacobiLocalCoordinate N w)).det = 1)
    (hE : AnalyticAt ℂ (jacobiLocalAnalyticPrefactor N a b) z)
    (hEd : ∀ᶠ w in 𝓝 z, (jacobiLocalAnalyticPrefactor N a b w).det = 1) :
    AnalyticAt ℂ (jacobiLocalOriginErrorCore N a b t Y A) z := by
  have hz₀ : z ≠ 0 := fun h => by simp [h] at hz
  have hz₁' : z ≠ 1 := fun h => by simp [h] at hz₁
  have hξ₀ := Complex.slitPlane_ne_zero hξ
  let B := jacobiLocalOriginBalance N a b (t : ℂ)
  have hB : AnalyticAt ℂ B z := by
    unfold B jacobiLocalOriginBalance
    refine ((analyticAt_jacobiLocalWeightRoot a b hz hz₁).mul
      (hξA.cpow analyticAt_const hξ)).mul ?_
    exact ((analyticAt_const.div hξA hξ₀).sub
      (analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero two_ne_zero hz₀))).cexp
  have hBn : B z ≠ 0 := mul_ne_zero (mul_ne_zero (jacobiLocalWeightRoot_ne_zero a b hz₀ hz₁')
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hξ₀))) (Complex.exp_ne_zero _)
  have hD : AnalyticAt ℂ (fun w => Complex.I * B w) z := analyticAt_const.mul hB
  have hInv := hD.inv (mul_ne_zero Complex.I_ne_zero hBn)
  have hOrigin := ((analyticOnNhd_rhOriginCauchy ha (show 0 ≤ 2*(N:ℝ)^2*t by positivity))
    (jacobiLocalCoordinate N z) hξ).comp_of_eq hξA rfl
  exact ((((hY.mul (analyticAt_rhDiagonal_comp hD hInv)).mul
    (analyticAt_rhUpper_comp hOrigin.neg)).mul (analyticAt_matrix_inv_of_eventually_det_one hA hAd)).mul
    (analyticAt_matrix_inv_of_eventually_det_one hE hEd))

/-- The balanced origin formula gives the analytic continuation of the
literal finite error across the lateral rays, throughout a sufficiently
small physical slit disk. It also bounds that continuation there. -/
theorem exists_ball_jacobiLeftFiniteError_slit_extension
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (hModel : ModelRH a (2*((n+1:ℕ):ℝ)^2*t) Ψ C) :
    ∃ η > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) η, ∀ upper lower : Set ℂ,
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ upper ↔ z ∈ jacobiLeftLensUpper (n+1) R) →
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ lower ↔ z ∈ jacobiLeftLensLower (n+1) R) →
      ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ δ ≤ R ∧ ∃ F : ℂ → RHMatrix,
        AnalyticOnNhd ℂ F (jacobiLocalSlitDisk δ) ∧ (∀ z ∈ jacobiLocalSlitDisk δ, ‖F z‖ ≤ K) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) δ, jacobiLocalCoordinate (n+1) z ∈ rhDomain →
          F z = jacobiFiniteErrorMatrix ha hb ht.le n R Ψ upper lower z := by
  let N := n+1
  let ξ := jacobiLocalCoordinate N
  have hN : 0 < N := Nat.succ_pos n
  obtain ⟨ηg, hηg, hg⟩ := exists_ball_jacobiLeftLens_sector_coherence
  obtain ⟨ηp, hηp, hp⟩ := exists_ball_jacobiLocalCoordinate_offPhysicalCut
  refine ⟨min ηg ηp, lt_min hηg hηp, ?_⟩
  intro R hR upper lower hu hl
  let U := jacobiLeftLensUpper N R
  let L := jacobiLeftLensLower N R
  let D := rhDiagonal ((4:ℂ)^N) ((4:ℂ)^N)⁻¹
  let Y := jacobiFIKMatrix ha hb ht.le n
  obtain ⟨ε, A, hε, hA, hAd, hΨ⟩ := hModel.origin
  obtain ⟨δE, hδE, hE, hEd, _⟩ := exists_ball_jacobiLocalPrefactor hN a b
  have hξA : AnalyticAt ℂ ξ 0 := analyticAt_const.mul analyticAt_jacobiConformalPhase
  have hξ₀ : ξ 0 = 0 := by simp [ξ]
  have hABall : ∀ᶠ z in 𝓝 (0 : ℂ), ξ z ∈ Metric.ball 0 ε :=
    hξA.continuousAt.tendsto.eventually (by rw [hξ₀]; exact Metric.ball_mem_nhds _ hε)
  have hAd' : ∀ᶠ z in 𝓝 (0 : ℂ), (A z).det = 1 :=
    (show ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ Metric.ball 0 ε from Metric.ball_mem_nhds _ hε).mono hAd
  obtain ⟨δB, KB, hδB, hKB, hB⟩ := exists_ball_jacobiLocalOriginErrorCore_bound ha hb ht n
    (hA 0 (by simpa using hε)) hAd'
  have hξS : ∀ᶠ z in 𝓝 (0 : ℂ), -z ∈ Complex.slitPlane → ξ z ∈ Complex.slitPlane :=
    eventually_jacobiLocalCoordinate_slit.mono fun z h hz => h N hN hz
  let F := fun z => D * jacobiLocalOriginErrorCore N a b t Y A z
  let δ₀ := min R (min δB (min δE (1/2)))
  have hδ₀ : 0 < δ₀ := lt_min hR.1 (lt_min hδB (lt_min hδE (by norm_num)))
  obtain ⟨δ, hδ, hdata⟩ := Metric.eventually_nhds_iff.mp
    (hξA.eventually_analyticAt.and (hABall.and (hξS.and (Metric.ball_mem_nhds (0 : ℂ) hδ₀))))
  have hData {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (min δ δ₀)) :=
    hdata (y := z) (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hPhys {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) δ₀) (hs : -z ∈ Complex.slitPlane) :
      z ∈ jacobiOuterDomain ∧ 1-z ∈ Complex.slitPlane := by
    have hn : ‖z‖ < δ₀ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hnr : ‖z‖ < 1/2 := hn.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨hs.elim (fun h => Or.inr (Or.inl (by simpa using h))) (fun h =>
      Or.inl (by simpa using h)), Or.inl ?_⟩
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm z]
  refine ⟨min δ δ₀, (‖D‖ + 1)*KB, lt_min hδ hδ₀, by positivity,
    (min_le_right _ _).trans (min_le_left _ _), F, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hξAz, hAξ, hξSz, hBall⟩ := hData hz.1
    have hEB : z ∈ Metric.ball (0 : ℂ) δE := Metric.ball_subset_ball
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hBall
    have hYz := analyticOnNhd_jacobiFIKMatrix ha hb ht.le n z
      (mem_jacobiOuterDomain_iff.mp (hPhys hBall hz.2).1)
    have hAA := (hA _ hAξ).comp_of_eq hξAz rfl
    have hDA := hξAz.continuousAt.tendsto.eventually
      ((show ∀ᶠ w in 𝓝 (ξ z), w ∈ Metric.ball 0 ε from Metric.isOpen_ball.mem_nhds hAξ).mono hAd)
    have hDE := (show ∀ᶠ w in 𝓝 z, w ∈ Metric.ball 0 δE from Metric.isOpen_ball.mem_nhds hEB).mono hEd
    exact analyticAt_const.mul (analyticAt_jacobiLocalOriginErrorCore ha ht.le hz.2
      (hPhys hBall hz.2).2 (hξSz hz.2) hξAz hYz hAA hDA (hE z hEB) hDE)
  · intro z hz
    obtain ⟨_, _, hξSz, hBall⟩ := hData hz.1
    have hNB : ‖z‖ < δB := by
      simpa using Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hBall
    exact (norm_mul_le _ _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (hB z hNB hz.2 (mem_jacobiOuterDomain_iff.mp (hPhys hBall hz.2).1) (hξSz hz.2))
      (norm_nonneg _) (by positivity))
  · intro z hz hD
    obtain ⟨_, hAξ, _, hBall⟩ := hData hz
    have hRz : z ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball (min_le_left _ _) hBall
    have hEB : z ∈ Metric.ball (0 : ℂ) δE := Metric.ball_subset_ball
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hBall
    have hpz := hp hN z (Metric.ball_subset_ball (hR.2.le.trans (min_le_right _ _)) hRz) hD
    obtain ⟨hiU, hiL, hsec⟩ := hg R ⟨hR.1, hR.2.trans_le (min_le_left _ _)⟩ hN z hRz hD
    have he := jacobiLensS_eq_of_memberships ha hb ht.le n (hu z hRz) (hl z hRz)
    simpa only [jacobiFiniteErrorMatrix, jacobiFiniteErrorParametrix, hRz, ↓reduceIte, he] using
      (jacobiLensS_mul_localParametrix_inv ha hb ht.le n U L hpz.2 hiU hiL hD.1
        (hEd z hEB) (hAd _ hAξ) (hΨ _ ⟨hD,hAξ⟩) (hsec a)).symm

/-- At positive deformation time the left endpoint of the literal finite
Jacobi error is removable. The extension agrees with the left ratio on all
three actual model sectors. -/
theorem exists_ball_jacobiLeftFiniteError_analytic_extension
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (hModel : ModelRH a (2*((n+1:ℕ):ℝ)^2*t) Ψ C) :
    ∃ η > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) η, ∀ upper lower : Set ℂ,
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ upper ↔ z ∈ jacobiLeftLensUpper (n+1) R) →
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ lower ↔ z ∈ jacobiLeftLensLower (n+1) R) →
      ∃ δ > (0 : ℝ), δ ≤ R ∧ ∃ G : ℂ → RHMatrix,
        AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) δ) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) δ, jacobiLocalCoordinate (n+1) z ∈ rhDomain →
          G z = jacobiFiniteErrorMatrix ha hb ht.le n R Ψ upper lower z := by
  obtain ⟨η, hη, hF⟩ := exists_ball_jacobiLeftFiniteError_slit_extension ha hb ht n hModel
  obtain ⟨ηp, hηp, hp⟩ := exists_ball_jacobiLocalCoordinate_offPhysicalCut
  refine ⟨min η ηp, lt_min hη hηp, ?_⟩
  intro R hR upper lower hu hl
  let Q := jacobiFiniteErrorMatrix ha hb ht.le n R Ψ upper lower
  obtain ⟨δ, K, hδ, _, hδR, F, hFa, hFb, hFQ⟩ :=
    hF R ⟨hR.1, hR.2.trans_le (min_le_left _ _)⟩ upper lower hu hl
  have hTrace := jacobiLeftFiniteError_interval_common_trace ha hb ht.le n hModel hR.1 upper lower hu hl
  have hS := jacobiLeftLens_interval_sides (Nat.succ_pos n) hR.1
  obtain ⟨ε, hε, hTr⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp (hTrace.and hS)
  let d := min δ ε
  let U : Set ℂ := Metric.ball 0 d ∩ {z : ℂ | 0 < z.re}
  have hd : 0 < d := lt_min hδ hε
  have hdδ : d ≤ δ := min_le_left _ _
  have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hUnonreal {z : ℂ} (hz : z ∈ U) (hi : z.im ≠ 0) : AnalyticAt ℂ F z :=
    hFa z ⟨Metric.ball_subset_ball hdδ hz.1, Or.inr (by simpa using hi)⟩
  have hUTr (z : ℂ) (hz : z ∈ U) (hi : z.im = 0) : ∃ A : RHMatrix,
      Tendsto F (𝓝[{w : ℂ | 0 < w.im}] z) (𝓝 A) ∧
      Tendsto F (𝓝[{w : ℂ | w.im < 0}] z) (𝓝 A) := by
    have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using hi.symm)
    have hb : ‖z‖ < d := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1
    have hreal : z.re ∈ Ioo (0 : ℝ) ε :=
      ⟨hz.2, ((Complex.re_le_norm z).trans_lt hb).trans_le (min_le_right _ _)⟩
    obtain ⟨⟨A, hQu, hQl⟩, hSu, hSl⟩ := hTr hreal
    rw [hz'] at hQu hQl hSu hSl
    have hB : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (0 : ℂ) δ :=
      Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hdδ hz.1)
    refine ⟨A, hQu.congr' ?_, hQl.congr' ?_⟩
    · filter_upwards [hSu, hB.filter_mono nhdsWithin_le_nhds] with w hw hwB
      exact (hFQ w hwB hw.2.1).symm
    · filter_upwards [hSl, hB.filter_mono nhdsWithin_le_nhds] with w hw hwB
      exact (hFQ w hwB hw.2.2.1).symm
  obtain ⟨G, hGa, hGF, _⟩ := exists_analyticOnNhd_of_matching_horizontal_traces hU 0
    (fun z hz hi => hUnonreal hz hi) hUTr
  let H (z : ℂ) := if 0 < z.re then G z else F z
  have hHEq (z : ℂ) (hz : z ∈ jacobiLocalSlitDisk d) : H z = F z := by
    by_cases hRe : 0 < z.re
    · have hIm : z.im ≠ 0 := by
        rcases hz.2 with hneg | hnonreal
        · linarith [show 0 < (-z).re from hneg, Complex.neg_re z]
        · simpa using hnonreal
      simpa only [H, hRe, ↓reduceIte] using hGF z ⟨hz.1,hRe⟩ hIm
    · simp [H, hRe]
  have hHA : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) d \ {0}) := by
    intro z hz
    by_cases hRe : 0 < z.re
    · have hzU : z ∈ U := ⟨hz.1,hRe⟩
      apply (hGa z hzU).congr
      have hEv : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hzU
      filter_upwards [hEv] with w hw
      have hw' : 0 < w.re := hw.2
      simp [H, hw']
    · have hzS : -z ∈ Complex.slitPlane := by
        by_cases hi : z.im = 0
        · have hn : z.re ≠ 0 := fun he => hz.2 (mem_singleton_iff.mpr (Complex.ext (by simpa using he) (by simpa using hi)))
          exact Or.inl (by simpa only [Complex.neg_re, neg_pos] using lt_of_le_of_ne (not_lt.mp hRe) hn)
        · exact Or.inr (by simpa using hi)
      have ho : IsOpen (jacobiLocalSlitDisk d) :=
        Metric.isOpen_ball.inter (Complex.isOpen_slitPlane.preimage continuous_neg)
      have haF := hFa z ⟨Metric.ball_subset_ball hdδ hz.1, hzS⟩
      apply haF.congr
      have hEv : ∀ᶠ w in 𝓝 z, w ∈ jacobiLocalSlitDisk d := ho.mem_nhds ⟨hz.1, hzS⟩
      filter_upwards [hEv] with w hw
      exact (hHEq w hw).symm
  have hDense : Dense {w : ℂ | w.im ≠ 0} :=
    (dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im
  have hClos : Metric.ball (0 : ℂ) d \ {0} ⊆ closure (jacobiLocalSlitDisk d) := by
    intro z hz
    have hsub : Metric.ball 0 d ∩ {w : ℂ | w.im ≠ 0} ⊆ jacobiLocalSlitDisk d := by
      intro w hw
      exact ⟨hw.1, Or.inr (by simpa using hw.2)⟩
    apply closure_mono hsub
    rw [mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz.1))]
    exact mem_closure_iff_nhdsWithin_neBot.mp (hDense z)
  have hHB (z : ℂ) (hz : z ∈ jacobiLocalSlitDisk d) : ‖H z‖ ≤ K := by
    rw [hHEq z hz]
    exact hFb z ⟨Metric.ball_subset_ball hdδ hz.1, hz.2⟩
  have hExt := jacobiLocalOriginError_removable hd hHA hClos hHB
  refine ⟨d, hd, hdδ.trans hδR, _, hExt, ?_⟩
  intro z hz hD
  have hn : z ≠ 0 := fun h => hD.1 (by simp [h])
  have hzP := hp (Nat.succ_pos n) z (Metric.ball_subset_ball
    ((hdδ.trans hδR).trans (hR.2.le.trans (min_le_right _ _))) hz) hD
  rw [Function.update_of_ne hn, hHEq z ⟨hz, hzP.1⟩]
  exact hFQ z (Metric.ball_subset_ball hdδ hz) hD

/-- The full interval-side coordinate limits hold on one fixed interval
for every positive rank. -/
theorem exists_uniform_jacobiLocalCoordinate_full_cut_traces :
    ∃ δ > (0 : ℝ), ∀ w ∈ Ioo (0 : ℝ) δ, ∀ {N : ℕ}, 0 < N →
      Tendsto (jacobiLocalCoordinate N) (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ))
        (𝓝[rhSide 1 (-(jacobiHardEdgeRadius N w : ℂ)) false] (-(jacobiHardEdgeRadius N w : ℂ))) ∧
      Tendsto (jacobiLocalCoordinate N) (𝓝[{z : ℂ | z.im < 0}] (w : ℂ))
        (𝓝[rhSide 1 (-(jacobiHardEdgeRadius N w : ℂ)) true] (-(jacobiHardEdgeRadius N w : ℂ))) := by
  obtain ⟨δI, hδI, hI⟩ := exists_ball_jacobiLocalCoordinate_side_reversal (N := 1) (by decide)
  obtain ⟨δC, hδC, hC⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp jacobiLocalCoordinate_upperCut
  obtain ⟨δA, hδA, hA⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhase.eventually_analyticAt
  let δ := min δA (min δI δC)
  refine ⟨δ, lt_min hδA (lt_min hδI hδC), ?_⟩
  intro w hw N hN
  have hW : ‖(w : ℂ)‖ = w := by simp [abs_of_pos hw.1]
  have hwB : (w : ℂ) ∈ Metric.ball (0 : ℂ) δI := by
    simpa only [Metric.mem_ball, dist_zero_right, hW] using
      hw.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hwA : dist (w : ℂ) 0 < δA := by
    simpa only [dist_zero_right, hW] using hw.2.trans_le (min_le_left _ _)
  have hA' : AnalyticAt ℂ (jacobiLocalCoordinate N) (w : ℂ) :=
    analyticAt_const.mul (hA hwA)
  have hCoord := hA'.continuousAt.tendsto
  have hEq := hC ⟨hw.1, hw.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ N
  rw [hEq] at hCoord
  let ξ := -(jacobiHardEdgeRadius N w : ℂ)
  have hξr : ξ ∈ rhRay 1 := by
    refine ⟨jacobiHardEdgeRadius N w, jacobiHardEdgeRadius_pos hN hw.1, ?_⟩
    rw [rhRayDir_middle, mul_neg_one]
  obtain ⟨U, hU, hξU, hline⟩ := rhRay_local_line hξr
  have hNear := hCoord.eventually (hU.mem_nhds hξU)
  have hBall : ∀ᶠ z in 𝓝 (w : ℂ), z ∈ Metric.ball (0 : ℂ) δI := Metric.isOpen_ball.mem_nhds hwB
  have hIm (z : ℂ) : (jacobiLocalCoordinate N z).im = (N : ℝ)^2 * (jacobiLocalCoordinate 1 z).im := by
    have he : jacobiLocalCoordinate N z = (((N : ℝ)^2 : ℝ) : ℂ) * jacobiLocalCoordinate 1 z := by
      simp [jacobiLocalCoordinate]
    simp only [he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hp : 0 < (N : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hN) _
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨hCoord.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hNear,
      hBall.filter_mono nhdsWithin_le_nhds] with z hz hzU hzB
    have hi : (jacobiLocalCoordinate N z).im < 0 := by
      rw [hIm]; exact mul_neg_of_pos_of_neg hp ((hI z hzB).1 hz)
    have hdom := hline (jacobiLocalCoordinate N z) hzU (by
      simpa [rhRayDir_middle, div_neg, div_one, ξ] using neg_ne_zero.mpr hi.ne)
    exact ⟨hdom, by simpa [rhSide, rhRayDir_middle, ξ] using hi⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨hCoord.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hNear,
      hBall.filter_mono nhdsWithin_le_nhds] with z hz hzU hzB
    have hi : 0 < (jacobiLocalCoordinate N z).im := by
      rw [hIm]; exact mul_pos hp ((hI z hzB).2 hz)
    have hdom := hline (jacobiLocalCoordinate N z) hzU (by
      simpa [rhRayDir_middle, div_neg, div_one, ξ] using neg_ne_zero.mpr hi.ne')
    exact ⟨hdom, by simpa [rhSide, rhRayDir_middle, ξ] using hi⟩


private theorem jacobiLeftParametrix_interval_jump_of_trace {N : ℕ} (hN : 0 < N) {a b x w : ℝ}
    {Ψ : ℂ → RHMatrix} {C : RHMatrix} (hModel : ModelRH a x Ψ C)
    (hw : w ∈ Ioo 0 1) (hE : ContinuousAt (jacobiLocalAnalyticPrefactor N a b) (w : ℂ))
    (htrace : Tendsto (jacobiLocalCoordinate N) (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ))
          (𝓝[rhSide 1 (-(jacobiHardEdgeRadius N w : ℂ)) false] (-(jacobiHardEdgeRadius N w : ℂ))) ∧
        Tendsto (jacobiLocalCoordinate N) (𝓝[{z : ℂ | z.im < 0}] (w : ℂ))
          (𝓝[rhSide 1 (-(jacobiHardEdgeRadius N w : ℂ)) true] (-(jacobiHardEdgeRadius N w : ℂ)))) :
    ∃ U L : RHMatrix,
      Tendsto (jacobiLocalParametrix N a b Ψ) (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 U) ∧
      Tendsto (jacobiLocalParametrix N a b Ψ) (𝓝[{z : ℂ | z.im < 0}] (w : ℂ)) (𝓝 L) ∧
      U = L * jacobiOuterJump (SymplecticOrthogonal.jacobiWeight a b w : ℂ) := by
  have hr := jacobiHardEdgeRadius_pos hN hw.1
  have hξray : -(jacobiHardEdgeRadius N w : ℂ) ∈ rhRay 1 := by
    exact ⟨jacobiHardEdgeRadius N w, hr, by rw [rhRayDir_middle, mul_neg_one]⟩
  obtain ⟨m,p,hm,hp,hjump⟩ := hModel.jumps 1 _ hξray
  obtain ⟨hGu,hGl⟩ := jacobiLocalPhysicalGauge_boundary N a b hw
  refine ⟨jacobiLocalAnalyticPrefactor N a b (w : ℂ)*m*jacobiLocalGaugeCut N a b w true,
    jacobiLocalAnalyticPrefactor N a b (w : ℂ)*p*jacobiLocalGaugeCut N a b w false, ?_, ?_, ?_⟩
  · exact ((hE.tendsto.mono_left nhdsWithin_le_nhds).mul (hm.comp htrace.1)).mul hGu
  · exact ((hE.tendsto.mono_left nhdsWithin_le_nhds).mul (hp.comp htrace.2)).mul hGl
  · rw [hjump, SymplecticOrthogonal.jacobiWeight]
    simpa only [mul_assoc, Real.rpow_eq_pow] using congrArg
      (fun A : RHMatrix => jacobiLocalAnalyticPrefactor N a b (w : ℂ)*m*A)
      (jacobiLocalGaugeCut_interval_jump N a b hw).symm

/-- On one fixed sufficiently small left disk the actual finite error's
full Euclidean approach limits coincide at every point of the physical
interval, for every positive rank. -/
theorem exists_uniform_jacobiLeftFiniteError_interval_common_trace {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ η > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) η, ∀ n : ℕ, ∀ {t x : ℝ} (ht : 0 ≤ t)
      {Ψ : ℂ → RHMatrix} {C : RHMatrix}, ModelRH a x Ψ C → ∀ upper lower : Set ℂ,
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ upper ↔ z ∈ jacobiLeftLensUpper (n+1) R) →
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ lower ↔ z ∈ jacobiLeftLensLower (n+1) R) →
      ∀ w ∈ Ioo (0 : ℝ) R, ∃ Q : RHMatrix,
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
          (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 Q) ∧
        Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
          (𝓝[{z : ℂ | z.im < 0}] (w : ℂ)) (𝓝 Q) := by
  obtain ⟨δE, hδE, hhalf, hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δC, hδC, hC⟩ := exists_uniform_jacobiLocalCoordinate_full_cut_traces
  refine ⟨min δE δC, lt_min hδE hδC, ?_⟩
  intro R hR n t x ht Ψ C hModel upper lower hU hL w hw
  have hN : 0 < n + 1 := Nat.succ_pos n
  have hRE : R ≤ δE := hR.2.le.trans (min_le_left _ _)
  have hw' : w ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, (hw.2.trans_le (hRE.trans hhalf)).trans (by norm_num)⟩
  have hCoord := hC w ⟨hw.1, hw.2.trans (hR.2.trans_le (min_le_right _ _))⟩ hN
  have hside := jacobiLeftLens_interval_sides_of_trace hN hw.1 hw.2 hCoord
  obtain ⟨hEA, hEd, _⟩ := hE (n+1) hN
  have hwB : (w : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hw.1] using hw.2
  obtain ⟨p, m, hp, hm, hj⟩ := jacobiLeftParametrix_interval_jump_of_trace hN hModel hw'
    (hEA (w : ℂ) (Metric.ball_subset_ball hRE hwB)).continuousAt hCoord
  let lU := 𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)
  let lL := 𝓝[{z : ℂ | z.im < 0}] (w : ℂ)
  let P := jacobiLocalParametrix (n+1) a b Ψ
  have hD (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) (hi : z.im ≠ 0)
      (hξ : jacobiLocalCoordinate (n+1) z ∈ rhDomain) : (P z).det = 1 := by
    have ho : z ∈ jacobiOuterDomain := Or.inl hi
    simp only [P, jacobiLocalParametrix, Matrix.det_mul, hEd z (Metric.ball_subset_ball hRE hz),
      hModel.det_eq_one hξ, det_jacobiLocalPhysicalGauge _ _ _ (jacobiOuterDomain_ne_zero ho)
        (jacobiOuterDomain_ne_one ho), mul_one]
  have hDU : ∀ᶠ z in lU, (P z).det = 1 := by
    filter_upwards [hside.1, self_mem_nhdsWithin (s := {z : ℂ | 0 < z.im})] with z hz hi
    exact hD z hz.1 (show 0 < z.im from hi).ne' hz.2.1
  have hDL : ∀ᶠ z in lL, (P z).det = 1 := by
    filter_upwards [hside.2, self_mem_nhdsWithin (s := {z : ℂ | z.im < 0})] with z hz hi
    exact hD z hz.2.1 (show z.im < 0 from hi).ne hz.2.2.1
  exact jacobiLeftFiniteError_interval_common_trace_of_data ha hb ht n hw' R Ψ upper lower
    hU hL hside hp hm hDU hDL hj

private theorem jacobiLocalCoordinate_tendsto_lensSide (N : ℕ) (j : Fin 3) (ζ : ℂ)
    (hCont : ContinuousAt (jacobiLocalCoordinate N) ζ) (s : Bool) :
    Tendsto (jacobiLocalCoordinate N) (𝓝[jacobiLocalLensSide N j ζ s] ζ)
      (𝓝[rhSide j (jacobiLocalCoordinate N ζ) (!s)] (jacobiLocalCoordinate N ζ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨hCont.tendsto.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩

private theorem eventually_jacobiLeftLens_lateral_side_membership {N : ℕ} {R : ℝ} {j : Fin 3} {ζ : ℂ}
    (hz : ζ ∈ Metric.ball (0 : ℂ) R) (hCont : ContinuousAt (jacobiLocalCoordinate N) ζ)
    (hRay : jacobiLocalCoordinate N ζ ∈ rhRay j) (hj : j = 2 ∨ j = 0) :
    (∀ᶠ z in 𝓝[jacobiLocalLensSide N j ζ true] ζ,
      z ∉ jacobiLeftLensUpper N R ∧ (z ∈ jacobiLeftLensLower N R ↔ j = 0)) ∧
    (∀ᶠ z in 𝓝[jacobiLocalLensSide N j ζ false] ζ,
      (z ∈ jacobiLeftLensUpper N R ↔ j = 2) ∧ z ∉ jacobiLeftLensLower N R) := by
  let ξ := jacobiLocalCoordinate N ζ
  have hArg' := rhRay_arg hRay
  have hArg : ξ.arg = rhRayAngle j := hArg'
  have hξ₀ : ξ ≠ 0 := by
    obtain ⟨u,hu,he⟩ := hRay
    change ξ = _ at he
    rw [he]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne') (Complex.exp_ne_zero _)
  have hξS : ξ ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨?_, hξ₀⟩
    rw [hArg]
    rcases hj with rfl | rfl <;> simp [rhRayAngle] <;> linarith [Real.pi_pos]
  have hBall : ∀ᶠ z in 𝓝 ζ, z ∈ Metric.ball (0 : ℂ) R := Metric.isOpen_ball.mem_nhds hz
  have hMap := jacobiLocalCoordinate_tendsto_lensSide N j ζ hCont
  have hSide (s : Bool) : ∀ᶠ z in 𝓝[jacobiLocalLensSide N j ζ s] ζ,
      jacobiLocalCoordinate N z ∈ rhDomain :=
    (hMap s).eventually (mem_of_superset self_mem_nhdsWithin inter_subset_left)
  have hAng (s : Bool) : ∀ᶠ z in 𝓝[jacobiLocalLensSide N j ζ s] ζ,
      if !s then (jacobiLocalCoordinate N z).arg < rhRayAngle j
      else rhRayAngle j < (jacobiLocalCoordinate N z).arg :=
    (hMap s).eventually (eventually_arg_on_rhSide hRay hξS (!s))
  rcases hj with rfl | rfl
  · have hc : ξ.arg < 2*Real.pi/3 := by rw [hArg]; simp [rhRayAngle]; linarith [Real.pi_pos]
    have hpos : ∀ᶠ z in 𝓝 ζ, (jacobiLocalCoordinate N z).arg < 2*Real.pi/3 :=
      ((Complex.continuousAt_arg hξS).tendsto.comp hCont.tendsto).eventually (Iio_mem_nhds hc)
    constructor
    · filter_upwards [hAng true, hpos.filter_mono nhdsWithin_le_nhds] with z ha hp
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, rhRayAngle, Matrix.cons_val_two] at ha
      refine ⟨fun h => ?_, iff_of_false (fun h => (not_lt_of_ge hp.le) h.2.2) (by decide)⟩
      exact (not_lt_of_ge ha.le) h.2.2
    · filter_upwards [hAng false, hpos.filter_mono nhdsWithin_le_nhds, hBall.filter_mono nhdsWithin_le_nhds,
        hSide false] with z ha hp hb hd
      have ha' : (jacobiLocalCoordinate N z).arg < -2*Real.pi/3 := by simpa [rhRayAngle] using ha
      exact ⟨iff_of_true ⟨hb, hd, ha'⟩ rfl, fun h => (not_lt_of_ge hp.le) h.2.2⟩
  · have hc : -2*Real.pi/3 < ξ.arg := by rw [hArg]; simp [rhRayAngle]; linarith [Real.pi_pos]
    have hneg : ∀ᶠ z in 𝓝 ζ, -2*Real.pi/3 < (jacobiLocalCoordinate N z).arg :=
      ((Complex.continuousAt_arg hξS).tendsto.comp hCont.tendsto).eventually (Ioi_mem_nhds hc)
    constructor
    · filter_upwards [hAng true, hneg.filter_mono nhdsWithin_le_nhds, hBall.filter_mono nhdsWithin_le_nhds,
        hSide true] with z ha hn hb hd
      have ha' : 2*Real.pi/3 < (jacobiLocalCoordinate N z).arg := by simpa [rhRayAngle] using ha
      exact ⟨fun h => (not_lt_of_ge hn.le) h.2.2, iff_of_true ⟨hb, hd, ha'⟩ rfl⟩
    · filter_upwards [hAng false, hneg.filter_mono nhdsWithin_le_nhds] with z ha hn
      have ha' : (jacobiLocalCoordinate N z).arg < 2*Real.pi/3 := by simpa [rhRayAngle] using ha
      exact ⟨iff_of_false (fun h => (not_lt_of_ge hn.le) h.2.2) (by decide),
        fun h => (not_lt_of_ge ha'.le) h.2.2⟩

private theorem jacobiLocalLensSide_neBot_of_regular {N : ℕ} {j : Fin 3} {ζ : ℂ}
    (hA : AnalyticAt ℂ (jacobiLocalCoordinate N) ζ) (hD : deriv (jacobiLocalCoordinate N) ζ ≠ 0)
    (hRay : jacobiLocalCoordinate N ζ ∈ rhRay j) (s : Bool) :
    (𝓝[jacobiLocalLensSide N j ζ s] ζ).NeBot := by
  have hmap := hA.hasStrictDerivAt.map_nhds_eq hD
  have hξ₀ : jacobiLocalCoordinate N ζ ≠ 0 := by
    obtain ⟨r,hr,he⟩ := hRay
    rw [he]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hcircle := nhdsWithin_rhSide_circle_neBot hRay (norm_pos_iff.mpr hξ₀) rfl (!s)
  have hside : (𝓝[rhSide j (jacobiLocalCoordinate N ζ) (!s)] (jacobiLocalCoordinate N ζ)).NeBot :=
    hcircle.mono (nhdsWithin_mono _ inter_subset_left)
  apply Filter.NeBot.of_map (m := jacobiLocalCoordinate N)
  simpa only [jacobiLocalLensSide, nhdsWithin, map_inf_principal_preimage, hmap] using hside

/-- Both lateral rays cancel in the literal finite error on a single fixed
left disk, uniformly for all positive ranks. Trace signs follow the
outward-oriented physical lips. -/
theorem exists_uniform_jacobiLeftFiniteError_lateral_common_trace {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ η > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) η, ∀ n : ℕ, ∀ {t x : ℝ} (ht : 0 ≤ t)
      {Ψ : ℂ → RHMatrix} {C : RHMatrix}, ModelRH a x Ψ C → ∀ upper lower : Set ℂ,
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ upper ↔ z ∈ jacobiLeftLensUpper (n+1) R) →
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ lower ↔ z ∈ jacobiLeftLensLower (n+1) R) →
      ∀ (j : Fin 3) ζ, ζ ∈ Metric.ball (0 : ℂ) R →
        jacobiLocalCoordinate (n+1) ζ ∈ rhRay j →
        ((j = 2 ∧ 0 < ζ.im) ∨ (j = 0 ∧ ζ.im < 0)) →
        ∃ Q : RHMatrix,
          Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
            (𝓝[jacobiLocalLensSide (n+1) j ζ true] ζ) (𝓝 Q) ∧
          Tendsto (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower)
            (𝓝[jacobiLocalLensSide (n+1) j ζ false] ζ) (𝓝 Q) := by
  obtain ⟨δE, hδE, _, hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  have hF := analyticAt_jacobiConformalPhase
  have hFn : deriv jacobiConformalPhase 0 ≠ 0 := by rw [hasDerivAt_jacobiConformalPhase_zero.deriv]; norm_num
  obtain ⟨δF, hδF, hF⟩ := Metric.eventually_nhds_iff.mp
    (hF.eventually_analyticAt.and (hF.deriv.continuousAt.eventually_ne hFn))
  refine ⟨min δE δF, lt_min hδE hδF, ?_⟩
  intro R hR n t x ht Ψ C hModel upper lower hU hL j ζ hz hRay hcase
  let N := n+1
  have hN : 0 < N := Nat.succ_pos n
  have hR_E : R ≤ δE := hR.2.le.trans (min_le_left _ _)
  obtain ⟨hEA, hEd, _⟩ := hE N hN
  obtain ⟨hFa, hFd⟩ := hF (y := ζ) (Metric.ball_subset_ball (hR.2.le.trans (min_le_right _ _)) hz)
  have hCoord : AnalyticAt ℂ (jacobiLocalCoordinate N) ζ := analyticAt_const.mul hFa
  have hCoordD : deriv (jacobiLocalCoordinate N) ζ ≠ 0 := by
    have hd : HasDerivAt (jacobiLocalCoordinate N) ((N : ℂ)^2 * deriv jacobiConformalPhase ζ) ζ :=
      hFa.differentiableAt.hasDerivAt.const_mul _
    rw [hd.deriv]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')) hFd
  have hsign : ζ.im ≠ 0 := hcase.elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hJ := hcase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hGauge : rhJump a j * jacobiLocalPhysicalGauge N a b ζ *
      rhLower (jacobiLocalLensScalar N a b ζ) = jacobiLocalPhysicalGauge N a b ζ := by
    rcases hcase with ⟨rfl,hi⟩ | ⟨rfl,hi⟩
    · exact jacobiLocalPhysicalGauge_upper_lens N a b hi
    · exact jacobiLocalPhysicalGauge_lower_lens N a b hi
  obtain ⟨p,m,hp,hm,hjm⟩ := jacobiLocalParametrix_lens_trace hModel hRay hsign
    (hEA ζ (Metric.ball_subset_ball hR_E hz)).continuousAt hCoord.continuousAt hGauge
  let l (s : Bool) := 𝓝[jacobiLocalLensSide N j ζ s] ζ
  let P := jacobiLocalParametrix N a b Ψ
  let T := jacobiLensT ha hb ht n
  let S := jacobiLensS ha hb ht n upper lower
  let d := jacobiLensDecay N a b ζ
  have hl (s : Bool) : l s ≤ 𝓝 ζ := nhdsWithin_le_nhds
  have hGeo := eventually_jacobiLeftLens_lateral_side_membership hz hCoord.continuousAt hRay hJ
  have hD (s : Bool) : ∀ᶠ z in l s, jacobiLocalCoordinate N z ∈ rhDomain ∧
      z ∈ Metric.ball (0 : ℂ) R ∧ z.im ≠ 0 := by
    have hb : ∀ᶠ z in 𝓝 ζ, z ∈ Metric.ball (0 : ℂ) R := Metric.isOpen_ball.mem_nhds hz
    filter_upwards [self_mem_nhdsWithin (s := jacobiLocalLensSide N j ζ s), hb.filter_mono (hl s),
      (Complex.continuous_im.continuousAt.eventually_ne hsign).filter_mono (hl s)] with z hd hb hi
    exact ⟨hd.1, hb, hi⟩
  have hdetP (s : Bool) : ∀ᶠ z in l s, (P z).det = 1 := by
    filter_upwards [hD s] with z hz
    have ho : z ∈ jacobiOuterDomain := Or.inl hz.2.2
    simp only [P, jacobiLocalParametrix, Matrix.det_mul,
      hEd z (Metric.ball_subset_ball hR_E hz.2.1), hModel.det_eq_one hz.1,
      det_jacobiLocalPhysicalGauge _ _ _ (jacobiOuterDomain_ne_zero ho) (jacobiOuterDomain_ne_one ho), mul_one]
  have hdet {s : Bool} {M : RHMatrix} (hM : Tendsto P (l s) (𝓝 M)) : M.det = 1 := by
    have : (l s).NeBot := jacobiLocalLensSide_neBot_of_regular hCoord hCoordD hRay s
    exact tendsto_nhds_unique ((continuous_id.matrix_det.continuousAt.tendsto).comp hM)
      (tendsto_const_nhds.congr' ((hdetP s).mono fun _ hz => hz.symm))
  have hT := (analyticOnNhd_jacobiLensT ha hb ht n ζ (Or.inl hsign)).continuousAt.tendsto
  have hDec : Tendsto (jacobiLensDecay N a b) (𝓝 ζ) (𝓝 d) := by
    have ho : ζ ∈ jacobiOuterDomain := Or.inl hsign
    have hwn : jacobiLensWeight a b ζ ≠ 0 := jacobiLensWeight_ne_zero a b ho
    have hW := (analyticAt_jacobiLensWeight a b (Or.inr hsign)
      (Or.inr (by simpa using neg_ne_zero.mpr hsign))).continuousAt.tendsto
    exact ((((analyticOnNhd_jacobiLensPhase ζ ho).continuousAt.tendsto).pow _).inv₀
      (pow_ne_zero _ (jacobiLensPhase_ne_zero ho))).div hW hwn
  have hJmp (z : ℂ) (hz : z ∈ jacobiOuterDomain) := jacobiLensDecay_eq_localScalar N a b hz
  have hS : ∃ Sp Sm : RHMatrix, Tendsto S (l true) (𝓝 Sp) ∧ Tendsto S (l false) (𝓝 Sm) ∧
      Sp = Sm * rhLower d := by
    rcases hJ with rfl | rfl
    · refine ⟨T ζ, T ζ * rhLower (-d), ?_, ?_, ?_⟩
      · apply (hT.mono_left (hl true)).congr'
        filter_upwards [hD true, hGeo.1] with z hd hg
        have hu := mt (hU z hd.2.1).mp hg.1
        have hlo := mt (hL z hd.2.1).mp (mt hg.2.mp (by decide))
        simp [S, jacobiLensS, hu, hlo]
      · apply ((hT.mono_left (hl false)).mul (continuous_rhLower.continuousAt.tendsto.comp
          (hDec.mono_left (hl false)).neg)).congr'
        filter_upwards [hD false, hGeo.2] with z hd hg
        have hu := (hU z hd.2.1).mpr (hg.1.mpr rfl)
        simp [S, jacobiLensS, hu, N]
      · have hcancel : rhLower (-d) * rhLower d = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [rhLower, Matrix.mul_apply, Fin.sum_univ_two]
        rw [mul_assoc, hcancel, mul_one]
    · refine ⟨T ζ * rhLower d, T ζ, ?_, ?_, rfl⟩
      · apply ((hT.mono_left (hl true)).mul (continuous_rhLower.continuousAt.tendsto.comp
          (hDec.mono_left (hl true)))).congr'
        filter_upwards [hD true, hGeo.1] with z hd hg
        have hu := mt (hU z hd.2.1).mp hg.1
        have hlo := (hL z hd.2.1).mpr (hg.2.mpr rfl)
        simp [S, jacobiLensS, hu, hlo, N]
      · apply (hT.mono_left (hl false)).congr'
        filter_upwards [hD false, hGeo.2] with z hd hg
        have hu := mt (hU z hd.2.1).mp (mt hg.1.mp (by decide))
        have hlo := mt (hL z hd.2.1).mp hg.2
        simp [S, jacobiLensS, hu, hlo]
  obtain ⟨Sp, Sm, hSp, hSm, hSJump⟩ := hS
  have hPJump : p = m * rhLower d := by
    simpa only [d, hJmp ζ (Or.inl hsign)] using hjm
  have hJDet : IsUnit (rhLower d).det := by simp [rhLower, Matrix.det_fin_two]
  have hCancel : Sp * p⁻¹ = Sm * m⁻¹ := by
    rw [hSJump, hPJump]
    exact jacobiFiniteError_common_jump hJDet
  refine ⟨Sm*m⁻¹, ?_, ?_⟩
  · rw [← hCancel]
    apply (hSp.mul (tendsto_matrix_inv_of_det_one hp (hdetP true) (hdet hp))).congr'
    filter_upwards [hD true] with z hz
    simp only [jacobiFiniteErrorMatrix, jacobiFiniteErrorParametrix, hz.2.1, ↓reduceIte, S]
  · apply (hSm.mul (tendsto_matrix_inv_of_det_one hm (hdetP false) (hdet hm))).congr'
    filter_upwards [hD false] with z hz
    simp only [jacobiFiniteErrorMatrix, jacobiFiniteErrorParametrix, hz.2.1, ↓reduceIte, S]

private theorem exists_uniform_jacobiLocalCoordinate_im_sign :
    ∃ η > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) η, ∀ {N : ℕ}, 0 < N →
      ((jacobiLocalCoordinate N z).im < 0 ↔ 0 < z.im) ∧
      (0 < (jacobiLocalCoordinate N z).im ↔ z.im < 0) := by
  obtain ⟨δi, hδi, hi⟩ := exists_ball_jacobiLocalCoordinate_side_reversal (N := 1) (by decide)
  obtain ⟨δr, hδr, hr⟩ := exists_ball_jacobiLocalCoordinate_im_zero 1
  refine ⟨min δi δr, lt_min hδi hδr, ?_⟩
  intro z hz N hN
  have hp : 0 < (N : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hN) _
  have hIm : (jacobiLocalCoordinate N z).im = (N : ℝ)^2 * (jacobiLocalCoordinate 1 z).im := by
    simp only [jacobiLocalCoordinate_eq_real_mul N z, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  have hzI := hi z (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hzR := hr z (Metric.ball_subset_ball (min_le_right _ _) hz)
  have h1 (h : 0 < z.im) : (jacobiLocalCoordinate N z).im < 0 := by rw [hIm]; exact mul_neg_of_pos_of_neg hp (hzI.1 h)
  have h2 (h : z.im < 0) : 0 < (jacobiLocalCoordinate N z).im := by rw [hIm]; exact mul_pos hp (hzI.2 h)
  have h0 (h : z.im = 0) : (jacobiLocalCoordinate N z).im = 0 := by rw [hIm, hzR h, mul_zero]
  refine ⟨⟨fun h => ?_, h1⟩, ⟨fun h => ?_, h2⟩⟩
  · rcases lt_trichotomy z.im 0 with hn | he | hp
    · exact False.elim ((not_lt_of_ge (h2 hn).le) h)
    · rw [h0 he] at h; exact False.elim (lt_irrefl _ h)
    · exact hp
  · rcases lt_trichotomy z.im 0 with hn | he | hp
    · exact hn
    · rw [h0 he] at h; exact False.elim (lt_irrefl _ h)
    · exact False.elim ((not_lt_of_ge (h1 hp).le) h)

private theorem analyticAt_rhLower_comp {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => rhLower (f w)) z := by
  have he : (fun w => rhLower (f w)) =
      fun w => (1 : RHMatrix) + f w • Matrix.single 1 0 (1 : ℂ) := by
    funext w
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhLower]
  rw [he]
  exact analyticAt_const.add (hf.smul analyticAt_const)

private theorem jacobiLeftFiniteError_analyticAt_offContour
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    {Ψ : ℂ → RHMatrix} {C : RHMatrix} {x : ℝ} (hModel : ModelRH a x Ψ C)
    {R : ℝ} (upper lower : Set ℂ)
    (hu : ∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ upper ↔ z ∈ jacobiLeftLensUpper (n+1) R)
    (hl : ∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ lower ↔ z ∈ jacobiLeftLensLower (n+1) R)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) (hR : R ≤ 1/2)
    (hξ : jacobiLocalCoordinate (n+1) z ∈ rhDomain)
    (hS : -z ∈ Complex.slitPlane) (hOut : z ∈ jacobiOuterDomain)
    (hSide : (z ∈ upper → z.im ≠ 0) ∧ (z ∈ lower → z.im ≠ 0))
    (hCoord : AnalyticAt ℂ (jacobiLocalCoordinate (n+1)) z)
    (hE : AnalyticAt ℂ (jacobiLocalAnalyticPrefactor (n+1) a b) z)
    (hEd : ∀ w ∈ Metric.ball (0 : ℂ) R, (jacobiLocalAnalyticPrefactor (n+1) a b w).det = 1) :
    AnalyticAt ℂ (jacobiFiniteErrorMatrix ha hb ht n R Ψ upper lower) z := by
  let P := jacobiLocalParametrix (n+1) a b Ψ
  let T := jacobiLensT ha hb ht n
  let d := jacobiLensDecay (n+1) a b
  have hBall : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (0 : ℂ) R := Metric.isOpen_ball.mem_nhds hz
  have hDom := hCoord.continuousAt.tendsto.eventually (isOpen_rhDomain.mem_nhds hξ)
  have hSl : 1-z ∈ Complex.slitPlane := by
    apply Or.inl
    have hn : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm z]
  have hP : AnalyticAt ℂ P z :=
    (hE.mul ((hModel.analytic _ hξ).comp_of_eq hCoord rfl)).mul
      (analyticAt_jacobiLocalPhysicalGauge_left (n+1) a b hS hSl)
  have hPd : ∀ᶠ w in 𝓝 z, (P w).det = 1 := by
    have hOS : ∀ᶠ w in 𝓝 z, -w ∈ Complex.slitPlane :=
      (continuous_neg.continuousAt.tendsto).eventually (Complex.isOpen_slitPlane.mem_nhds hS)
    filter_upwards [hBall, hDom, hOS] with w hw hξw hSw
    have hOutw : w ∈ jacobiOuterDomain := hSw.elim
      (fun h => Or.inr (Or.inl (by simpa using h))) (fun h => Or.inl (by simpa using h))
    simp only [P, jacobiLocalParametrix, Matrix.det_mul, hEd w hw, hModel.det_eq_one hξw,
      det_jacobiLocalPhysicalGauge _ _ _ (jacobiOuterDomain_ne_zero hOutw)
        (jacobiOuterDomain_ne_one hOutw), mul_one]
  have hT : AnalyticAt ℂ T z := analyticOnNhd_jacobiLensT ha hb ht n z hOut
  have hconst := eventually_jacobiLeftLens_sectors hCoord.continuousAt hξ
  have hCut : ∀ᶠ w in 𝓝 z, (w ∈ upper ↔ z ∈ upper) ∧ (w ∈ lower ↔ z ∈ lower) := by
    filter_upwards [hBall, hconst.1, hconst.2] with w hw h₁ h₂
    rw [hu w hw, hu z hz, hl w hw, hl z hz]
    simpa only [jacobiLeftLensUpper, jacobiLeftLensLower, mem_inter_iff, hz, hw, true_and]
      using And.intro h₁ h₂
  have hS' : AnalyticAt ℂ (jacobiLensS ha hb ht n upper lower) z := by
    by_cases hu' : z ∈ upper
    · have hz' : z ∈ Complex.slitPlane := Or.inr (hSide.1 hu')
      have hW := analyticAt_jacobiLensWeight a b hz' hSl
      have hd : AnalyticAt ℂ d z :=
        ((((analyticOnNhd_jacobiLensPhase z hOut).pow _).inv
          (pow_ne_zero _ (jacobiLensPhase_ne_zero hOut))).div hW (jacobiLensWeight_ne_zero a b hOut))
      apply (hT.mul (analyticAt_rhLower_comp hd.neg)).congr
      filter_upwards [hCut] with w hw
      simp [jacobiLensS, hw.1.mpr hu', T, d]
    · by_cases hl' : z ∈ lower
      · have hz' : z ∈ Complex.slitPlane := Or.inr (hSide.2 hl')
        have hd : AnalyticAt ℂ d z :=
          ((((analyticOnNhd_jacobiLensPhase z hOut).pow _).inv
            (pow_ne_zero _ (jacobiLensPhase_ne_zero hOut))).div
              (analyticAt_jacobiLensWeight a b hz' hSl) (jacobiLensWeight_ne_zero a b hOut))
        apply (hT.mul (analyticAt_rhLower_comp hd)).congr
        filter_upwards [hCut] with w hw
        simp [jacobiLensS, mt hw.1.mp hu', hw.2.mpr hl', T, d]
      · apply hT.congr
        filter_upwards [hCut] with w hw
        simp [jacobiLensS, mt hw.1.mp hu', mt hw.2.mp hl', T]
  apply (hS'.mul (analyticAt_matrix_inv_of_eventually_det_one hP hPd)).congr
  filter_upwards [hBall] with w hw
  simp only [jacobiFiniteErrorMatrix, jacobiFiniteErrorParametrix, hw, ↓reduceIte, P, Pi.mul_apply]

/-- The actual finite error extends analytically through the whole fixed left
matching disk, uniformly in the rank. The radius depends only on the endpoint
shapes. The origin uses the positive-time endpoint continuation. -/
theorem exists_uniform_jacobiLeftFiniteError_analytic_extension {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    ∃ η > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) η, ∀ n : ℕ, ∀ {t : ℝ} (ht : 0 < t)
      {Ψ : ℂ → RHMatrix} {C : RHMatrix}, ModelRH a (2*((n+1:ℕ):ℝ)^2*t) Ψ C → ∀ upper lower : Set ℂ,
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ upper ↔ z ∈ jacobiLeftLensUpper (n+1) R) →
      (∀ z ∈ Metric.ball (0 : ℂ) R, z ∈ lower ↔ z ∈ jacobiLeftLensLower (n+1) R) →
      ∃ F : ℂ → RHMatrix, AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) R) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) R, jacobiLocalCoordinate (n+1) z ∈ rhDomain →
          F z = jacobiFiniteErrorMatrix ha hb ht.le n R Ψ upper lower z := by
  obtain ⟨ηi, hηi, hITr⟩ := exists_uniform_jacobiLeftFiniteError_interval_common_trace ha hb
  obtain ⟨ηl, hηl, hLTr⟩ := exists_uniform_jacobiLeftFiniteError_lateral_common_trace ha hb
  obtain ⟨ηa, hηa, hAh, hE⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨ηg, hηg, hGeo⟩ := exists_ball_jacobiLeftLens_sector_coherence
  obtain ⟨ηs, hηs, hsign⟩ := exists_uniform_jacobiLocalCoordinate_im_sign
  obtain ⟨ηp, hηp, hPhys⟩ := exists_ball_jacobiLocalCoordinate_offPhysicalCut
  obtain ⟨ηb, hηb, hB⟩ := exists_ball_jacobiLocalCoordinate_norm_bounds
  obtain ⟨ηv, ε, hηv, hε, hleft, hright⟩ := exists_uniform_jacobiLocalCoordinate_inverse
  obtain ⟨ηc, hηc, hCA⟩ := Metric.eventually_nhds_iff.mp analyticAt_jacobiConformalPhase.eventually_analyticAt
  let η := min ηi (min ηl (min ηa (min ηg (min ηs (min ηp (min ηb (min ηv (min ηc (ε/6)))))))))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro R hR n t ht Ψ C hModel upper lower hu hl
  obtain ⟨hi, hlr, haR, hg, hs, hp, hbR, hv, hc, hεR⟩ : R < ηi ∧ R < ηl ∧ R < ηa ∧ R < ηg ∧
      R < ηs ∧ R < ηp ∧ R < ηb ∧ R < ηv ∧ R < ηc ∧ R < ε/6 := by
    simpa only [η, lt_min_iff] using hR.2
  let N := n+1
  have hN : 0 < N := Nat.succ_pos n
  have hNs : 0 < (N : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hN) _
  let c := jacobiLocalCoordinate N
  let v := jacobiLocalCoordinateInverse N
  let Q := jacobiFiniteErrorMatrix ha hb ht.le n R Ψ upper lower
  let V : Set ℂ := Metric.ball (0 : ℂ) (ε*(N:ℝ)^2) ∩ v ⁻¹' Metric.ball (0 : ℂ) R
  let W := V ∩ rhDomain
  let q := Q ∘ v
  have hVa (ξ : ℂ) : AnalyticAt ℂ v ξ := analyticAt_jacobiLocalCoordinateInverse N ξ
  have hVo : IsOpen V := Metric.isOpen_ball.inter
    (Metric.isOpen_ball.preimage (continuous_iff_continuousAt.mpr (fun ξ => (hVa ξ).continuousAt)))
  have hWo : IsOpen W := hVo.inter isOpen_rhDomain
  have hca (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : AnalyticAt ℂ c z :=
    analyticAt_const.mul (hCA (Metric.ball_subset_ball hc.le hz))
  have hli (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : v (c z) = z :=
    hleft N hN z ((by simpa only [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < R).trans hv)
  have hri (ξ : ℂ) (hξ : ξ ∈ V) : c (v ξ) = ξ :=
    (hright N hN ξ (by simpa only [Metric.mem_ball, dist_zero_right] using hξ.1)).2
  have hcv (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : c z ∈ V := by
    have hn : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hnb := (hB N z (hn.trans hbR)).2
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      apply hnb.trans_lt
      calc
        6 * (N : ℝ)^2 * ‖z‖ = (6 * ‖z‖) * (N : ℝ)^2 := by ring
        _ < ε * (N : ℝ)^2 := mul_lt_mul_of_pos_right (by linarith) hNs
    · simpa only [mem_preimage, hli z hz] using hz
  have hv0 : v 0 = 0 := by simp [v, jacobiLocalCoordinateInverse]
  have hCh (ξ : ℂ) (hξ : ξ ∈ V) : ∀ᶠ w in 𝓝 ξ, w ∈ V := hVo.mem_nhds hξ
  have hsign' (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) :=
    hsign z (Metric.ball_subset_ball hs.le hz) hN
  obtain ⟨hEA, hEd, _⟩ := hE N hN
  have hQa (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) (hξ : c z ∈ rhDomain) : AnalyticAt ℂ Q z := by
    have hP := hPhys hN z (Metric.ball_subset_ball hp.le hz) hξ
    have hG := hGeo R ⟨hR.1,hg⟩ hN z hz hξ
    exact jacobiLeftFiniteError_analyticAt_offContour ha hb ht.le n hModel upper lower hu hl hz
      (haR.le.trans hAh) hξ hP.1 hP.2
      ⟨fun h => (hG.1 ((hu z hz).mp h)).ne', fun h => (hG.2.1 ((hl z hz).mp h)).ne⟩
      (hca z hz) (hEA z (Metric.ball_subset_ball haR.le hz))
      (fun w hw => hEd w (Metric.ball_subset_ball haR.le hw))
  have hqa (ξ : ℂ) (hξ : ξ ∈ W) : AnalyticAt ℂ q ξ :=
    (hQa (v ξ) hξ.1.2 (by rw [hri ξ hξ.1]; exact hξ.2)).comp (hVa ξ)
  have hLims (ξ : ℂ) (hξ : ξ ∈ V) : ∃ A : RHMatrix, Tendsto q (𝓝[W] ξ) (𝓝 A) := by
    by_cases hd : ξ ∈ rhDomain
    · exact ⟨q ξ, (hqa ξ ⟨hξ,hd⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    by_cases h0 : ξ = 0
    · subst ξ
      obtain ⟨ηo, hηo, hO⟩ := exists_ball_jacobiLeftFiniteError_analytic_extension ha hb ht n hModel
      let s := min R ηo / 2
      have hs₀ : 0 < s := half_pos (lt_min hR.1 hηo)
      have hsη : s < ηo := (half_lt_self (lt_min hR.1 hηo)).trans_le (min_le_right _ _)
      have hsR : s ≤ R := (half_le_self (lt_min hR.1 hηo).le).trans (min_le_left _ _)
      have hu' (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) s) : z ∈ upper ↔ z ∈ jacobiLeftLensUpper N s := by
        have hzR := Metric.ball_subset_ball hsR hz
        rw [hu z hzR]
        simp only [jacobiLeftLensUpper, mem_inter_iff, hz, hzR, true_and, N]
      have hl' (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) s) : z ∈ lower ↔ z ∈ jacobiLeftLensLower N s := by
        have hzR := Metric.ball_subset_ball hsR hz
        rw [hl z hzR]
        simp only [jacobiLeftLensLower, mem_inter_iff, hz, hzR, true_and, N]
      obtain ⟨ρ,hρ,hρs,H,hHa,hHe⟩ := hO s ⟨hs₀,hsη⟩ upper lower hu' hl'
      have hHv : AnalyticAt ℂ (H ∘ v) 0 := (hHa _ (by simpa [hv0] using hρ)).comp (hVa 0)
      refine ⟨H (v 0), (hHv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
      have hEv := (hVa 0).continuousAt.tendsto.eventually (by rw [hv0]; exact Metric.ball_mem_nhds _ hρ)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hEv] with w hw hvw
      have he := hHe (v w) hvw (by change c (v w) ∈ rhDomain; rw [hri w hw.1]; exact hw.2)
      have hvws := Metric.ball_subset_ball hρs hvw
      have hvwR := Metric.ball_subset_ball hsR hvws
      simpa only [q, Function.comp_apply, Q, jacobiFiniteErrorMatrix, jacobiFiniteErrorParametrix,
        hvws, hvwR, ↓reduceIte] using he
    obtain ⟨j,hj⟩ : ∃ j, ξ ∈ rhRay j := by
      by_contra! hh
      exact hd ⟨h0,hh⟩
    refine ?_
    have hfilter : 𝓝[W] ξ = 𝓝[rhDomain] ξ :=
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hVo.mem_nhds hξ))
    rw [hfilter, rhDomain_side_union_nhds hj, nhdsWithin_union]
    let z := v ξ
    have hz : z ∈ Metric.ball (0 : ℂ) R := hξ.2
    have hcz : c z = ξ := hri ξ hξ
    have hvC := (hVa ξ).continuousAt.tendsto
    have hVev (s : Bool) : ∀ᶠ w in 𝓝[rhSide j ξ s] ξ, w ∈ V := (hCh ξ hξ).filter_mono nhdsWithin_le_nhds
    have hLat (s : Bool) : Tendsto v (𝓝[rhSide j ξ s] ξ) (𝓝[jacobiLocalLensSide N j z (!s)] z) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hvC.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hVev s, self_mem_nhdsWithin] with w hVw hw
      change c (v w) ∈ rhSide j (c z) (!(!s))
      simpa only [hri w hVw, hcz, Bool.not_not] using hw
    have hLateral (hcase : (j = 2 ∧ 0 < z.im) ∨ (j = 0 ∧ z.im < 0)) :
        ∃ A, Tendsto q (𝓝[rhSide j ξ false] ξ ⊔ 𝓝[rhSide j ξ true] ξ) (𝓝 A) := by
      obtain ⟨A,hp,hm⟩ := hLTr R ⟨hR.1,hlr⟩ n ht.le hModel upper lower hu hl j z hz
        (by change c z ∈ rhRay j; rwa [hcz]) hcase
      exact ⟨A, tendsto_sup.mpr ⟨hp.comp (hLat false), hm.comp (hLat true)⟩⟩
    fin_cases j
    · apply hLateral (Or.inr ⟨rfl, (hsign' z hz).2.mp ?_⟩)
      change 0 < (c z).im
      rw [hcz]
      obtain ⟨u,hu,he⟩ := hj
      rw [he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hu jacobi_model_lens_ray_quadrants.2.1
    · change ξ ∈ rhRay 1 at hj
      obtain ⟨u,hu₁,he⟩ := hj
      have he' : ξ = -(u : ℂ) := by simpa only [rhRayDir_middle, mul_neg_one] using he
      let y := (1 - Real.cos (Real.sqrt (u/(N:ℝ)^2))) / 2
      have hzy : z = (y : ℂ) := by
        change jacobiPhaseInverse (ξ/(N:ℂ)^2) = _
        rw [he', ← Complex.ofReal_natCast, ← Complex.ofReal_pow, neg_div, ← Complex.ofReal_div]
        exact jacobiPhaseInverse_negative (div_nonneg hu₁.le hNs.le)
      have hy₀ : 0 < y := by
        have hnn : 0 ≤ y := div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num)
        refine lt_of_le_of_ne hnn (fun h => h0 ?_)
        have hz₀ : z = 0 := by rw [hzy, ← h, Complex.ofReal_zero]
        simpa [hz₀, c] using hcz.symm
      have hyR : y < R := by simpa [hzy, Metric.mem_ball, dist_zero_right, abs_of_pos hy₀] using hz
      obtain ⟨A,hp,hm⟩ := hITr R ⟨hR.1,hi⟩ n ht.le hModel upper lower hu hl y ⟨hy₀,hyR⟩
      rw [← hzy] at hp hm
      refine ⟨A, tendsto_sup.mpr ⟨hp.comp (tendsto_nhdsWithin_iff.mpr ⟨hvC.mono_left nhdsWithin_le_nhds, ?_⟩),
        hm.comp (tendsto_nhdsWithin_iff.mpr ⟨hvC.mono_left nhdsWithin_le_nhds, ?_⟩)⟩⟩
      · filter_upwards [hVev false, self_mem_nhdsWithin] with w hVw hw
        apply ((hsign' (v w) hVw.2).1).mp
        change (c (v w)).im < 0
        rw [hri w hVw]
        have hh : w ∈ rhSide 1 ξ false := hw
        simpa [rhSide, rhRayDir_middle, he'] using hh.2
      · filter_upwards [hVev true, self_mem_nhdsWithin] with w hVw hw
        apply ((hsign' (v w) hVw.2).2).mp
        change 0 < (c (v w)).im
        rw [hri w hVw]
        have hh : w ∈ rhSide 1 ξ true := hw
        simpa [rhSide, rhRayDir_middle, he'] using hh.2
    · apply hLateral (Or.inl ⟨rfl, (hsign' z hz).1.mp ?_⟩)
      change (c z).im < 0
      rw [hcz]
      obtain ⟨u,hu,he⟩ := hj
      rw [he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_neg_of_pos_of_neg hu jacobi_model_lens_ray_quadrants.2.2.2
  let B := extendFrom W q
  have hClose : V ⊆ closure W := by
    intro ξ hξ
    rw [mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hVo.mem_nhds hξ))]
    exact mem_closure_iff_nhdsWithin_neBot.mp (dense_rhDomain ξ)
  have hBc : ContinuousOn B V := continuousOn_extendFrom hClose hLims
  have hEq (ξ : ℂ) (hξ : ξ ∈ W) : B ξ = q ξ :=
    extendFrom_eq (hClose hξ.1) ((hqa ξ hξ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hBOff (ξ : ℂ) (hξ : ξ ∈ W) : DifferentiableAt ℂ B ξ := by
    apply (hqa ξ hξ).differentiableAt.congr_of_eventuallyEq
    have he : ∀ᶠ w in 𝓝 ξ, w ∈ W := hWo.mem_nhds hξ
    filter_upwards [he] with w hw using hEq w hw
  have hBP (ξ : ℂ) (hξ : ξ ∈ V) (hξ₀ : ξ ≠ 0) : DifferentiableAt ℂ B ξ := by
    by_cases hD : ξ ∈ rhDomain
    · exact hBOff ξ ⟨hξ,hD⟩
    obtain ⟨j,hj⟩ : ∃ j, ξ ∈ rhRay j := by by_contra! h; exact hD ⟨hξ₀,h⟩
    obtain ⟨U,hU,hξU,hLine⟩ := rhRay_local_line hj
    have hWξ : ξ ∈ U ∩ V := ⟨hξU,hξ⟩
    have hglue := differentiableOn_of_continuousOn_off_affine_line (hU.inter hVo)
      (hBc.mono inter_subset_right) ξ (rhRayDir j) (Complex.exp_ne_zero _)
      (fun w hw hwi => hBOff w ⟨hw.2, hLine w hw.1 hwi⟩)
    exact hglue.differentiableAt ((hU.inter hVo).mem_nhds hWξ)
  have hBA : AnalyticOnNhd ℂ B V := by
    apply DifferentiableOn.analyticOnNhd _ hVo
    intro ξ hξ
    apply DifferentiableAt.differentiableWithinAt
    by_cases he : ξ = 0
    · subst ξ
      apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (hBc.continuousAt (hVo.mem_nhds hξ))).differentiableAt
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hξ), self_mem_nhdsWithin] with w hw hn
      exact hBP w hw hn
    · exact hBP ξ hξ he
  refine ⟨B ∘ c, fun z hz => (hBA (c z) (hcv z hz)).comp (hca z hz), ?_⟩
  intro z hz hD
  simpa only [Function.comp_apply, q, hli z hz] using hEq (c z) ⟨hcv z hz,hD⟩

end PainleveOrthogonalSymplectic
