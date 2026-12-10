module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed-height rectangular contour and the straight homotopy
from the real unit interval. The real part is strictly increasing
before the terminal contour. The two endpoint bounds are uniform
through the terminal contour. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter
open scoped Topology

namespace SineBetaBKT.Selberg.Contour

def rectangleReal (t : ℝ) : ℝ := min 1 (max 0 (3*t-1))

def rectangleImag (t : ℝ) : ℝ := min 1 (min (3*t) (3*(1-t)))

/-- The path from zero to `i`, then to `1+i`, then to one.
The three segments use equal parameter intervals. -/
def rectangle (t : ℝ) : ℂ := ⟨rectangleReal t,rectangleImag t⟩

def rectangleSlope (t : ℝ) : ℂ :=
  if t ≤ 1/3 then 3*Complex.I else if t ≤ 2/3 then 3 else -3*Complex.I

def contourPoint (s t : ℝ) : ℂ := (1-(s:ℂ))*(t:ℂ)+(s:ℂ)*rectangle t

def contourTangent (s t : ℝ) : ℂ := (1-(s:ℂ))+(s:ℂ)*rectangleSlope t

def contourVelocity (t : ℝ) : ℂ := rectangle t-(t:ℂ)

/-- The oriented separation of two contour points, ordered by
their real parameters. It is symmetric in the parameter labels. -/
def gap (s t u : ℝ) : ℂ := contourPoint s (max t u)-contourPoint s (min t u)

theorem rectangle_left {t : ℝ} (ht : t ≤ 1/3) :
    rectangle t = Complex.I*((3*t:ℝ):ℂ) := by
  have hr : rectangleReal t = 0 := by
    unfold rectangleReal
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  have hi : rectangleImag t = 3*t := by
    unfold rectangleImag
    rw [min_eq_left (by linarith : 3*t ≤ 3*(1-t)), min_eq_right (by linarith)]
  apply Complex.ext <;> simp [rectangle,hr,hi,Complex.mul_re,Complex.mul_im]

theorem rectangle_middle {t : ℝ} (hl : 1/3 ≤ t) (hr : t ≤ 2/3) :
    rectangle t = ((3*t-1:ℝ):ℂ)+Complex.I := by
  have hRe : rectangleReal t = 3*t-1 := by
    unfold rectangleReal
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  have hIm : rectangleImag t = 1 := min_eq_left (le_min (by linarith) (by linarith))
  apply Complex.ext <;> simp [rectangle,hRe,hIm]

theorem rectangle_right {t : ℝ} (ht : 2/3 ≤ t) :
    rectangle t = 1+Complex.I*((3*(1-t):ℝ):ℂ) := by
  have hRe : rectangleReal t = 1 := by
    unfold rectangleReal
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hIm : rectangleImag t = 3*(1-t) := by
    unfold rectangleImag
    rw [min_eq_right (by linarith : 3*(1-t) ≤ 3*t), min_eq_right (by linarith)]
  apply Complex.ext <;> simp [rectangle,hRe,hIm,Complex.mul_re,Complex.mul_im]

theorem continuous_rectangle : Continuous rectangle := by
  rw [show rectangle = (fun t => (rectangleReal t:ℂ)+Complex.I*(rectangleImag t:ℂ)) from
    funext fun t => by apply Complex.ext <;> simp [rectangle,Complex.mul_re,Complex.mul_im]]
  unfold rectangleReal rectangleImag
  fun_prop

theorem continuous_contourPoint : Continuous (fun p : ℝ × ℝ => contourPoint p.1 p.2) := by
  unfold contourPoint
  exact (continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).mul
    (Complex.continuous_ofReal.comp continuous_snd) |>.add
    ((Complex.continuous_ofReal.comp continuous_fst).mul (continuous_rectangle.comp continuous_snd))

theorem continuous_contourVelocity : Continuous contourVelocity :=
  continuous_rectangle.sub Complex.continuous_ofReal

theorem contourPoint_zero (t : ℝ) : contourPoint 0 t = (t:ℂ) := by simp [contourPoint]
theorem contourPoint_one (t : ℝ) : contourPoint 1 t = rectangle t := by simp [contourPoint]
theorem contourTangent_zero (t : ℝ) : contourTangent 0 t = 1 := by simp [contourTangent]
theorem contourTangent_one (t : ℝ) : contourTangent 1 t = rectangleSlope t := by simp [contourTangent]
theorem contourVelocity_zero : contourVelocity 0 = 0 := by
  rw [contourVelocity,rectangle_left (by norm_num)]
  simp
theorem contourVelocity_one : contourVelocity 1 = 0 := by
  rw [contourVelocity,rectangle_right (by norm_num)]
  simp

theorem contourPoint_re (s t : ℝ) :
    (contourPoint s t).re = (1-s)*t+s*rectangleReal t := by
  simp [contourPoint,rectangle,Complex.mul_re]

theorem contourPoint_im (s t : ℝ) :
    (contourPoint s t).im = s*rectangleImag t := by
  simp [contourPoint,rectangle,Complex.mul_im]

theorem rectangleReal_monotone : Monotone rectangleReal := by
  intro t u h
  unfold rectangleReal
  exact min_le_min_left 1 (max_le_max_left 0 (by linarith))

theorem rectangle_bounds {t : ℝ} (ht : t ∈ Icc 0 1) :
    rectangleReal t ∈ Icc 0 1 ∧ rectangleImag t ∈ Icc 0 1 := by
  unfold rectangleReal rectangleImag
  exact ⟨⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩,
    ⟨le_min zero_le_one (le_min (by linarith [ht.1]) (by linarith [ht.2])),min_le_left _ _⟩⟩

theorem contourPoint_bounds {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    (contourPoint s t).re ∈ Icc 0 1 ∧ (contourPoint s t).im ∈ Icc 0 1 := by
  obtain ⟨ha,hb⟩ := rectangle_bounds ht
  rw [contourPoint_re,contourPoint_im]
  have hc : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  refine ⟨⟨add_nonneg (mul_nonneg hc ht.1) (mul_nonneg hs.1 ha.1),?_⟩,
    ⟨mul_nonneg hs.1 hb.1, (mul_le_of_le_one_right hs.1 hb.2).trans hs.2⟩⟩
  calc
    _ ≤ (1-s)*1+s*1 := add_le_add
      (mul_le_mul_of_nonneg_left ht.2 hc) (mul_le_mul_of_nonneg_left ha.2 hs.1)
    _ = 1 := by ring

private theorem rectangle_endpoint_geometry {t : ℝ} (ht : t ∈ Icc 0 1) :
    t ≤ rectangleReal t+rectangleImag t ∧
      1-t ≤ 1-rectangleReal t+rectangleImag t := by
  by_cases hl : t ≤ 1/3
  · have h := rectangle_left hl
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [rectangle,Complex.mul_re,Complex.mul_im] at hr hi
    constructor <;> linarith [ht.1]
  by_cases hr : t ≤ 2/3
  · have h := rectangle_middle (le_of_not_ge hl) hr
    have hRe := congrArg Complex.re h
    have hIm := congrArg Complex.im h
    simp [rectangle] at hRe hIm
    constructor <;> linarith [ht.1,ht.2]
  · have h := rectangle_right (le_of_not_ge hr)
    have hRe := congrArg Complex.re h
    have hIm := congrArg Complex.im h
    simp [rectangle,Complex.mul_re,Complex.mul_im] at hRe hIm
    constructor <;> linarith [ht.2]

/-- Uniform endpoint separation for the whole contour homotopy. -/
theorem contourEndpoint_lower {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    t/2 ≤ ‖contourPoint s t‖ ∧ (1-t)/2 ≤ ‖1-contourPoint s t‖ := by
  obtain ⟨hl,hr⟩ := rectangle_endpoint_geometry ht
  obtain ⟨hRe,hIm⟩ := contourPoint_bounds hs ht
  have hL := mul_le_mul_of_nonneg_left hl hs.1
  have hR := mul_le_mul_of_nonneg_left hr hs.1
  have A := Complex.abs_re_le_norm (contourPoint s t)
  have B := Complex.abs_im_le_norm (contourPoint s t)
  have C := Complex.abs_re_le_norm (1-contourPoint s t)
  have D := Complex.abs_im_le_norm (1-contourPoint s t)
  rw [abs_of_nonneg hRe.1,contourPoint_re] at A
  rw [abs_of_nonneg hIm.1,contourPoint_im] at B
  rw [Complex.sub_re,Complex.one_re,abs_of_nonneg (sub_nonneg.mpr hRe.2),contourPoint_re] at C
  rw [Complex.sub_im,Complex.one_im,zero_sub,abs_neg,abs_of_nonneg hIm.1,contourPoint_im] at D
  constructor <;> nlinarith

theorem contourEndpoints_slit {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Ioo 0 1) :
    contourPoint s t ∈ Complex.slitPlane ∧ 1-contourPoint s t ∈ Complex.slitPlane := by
  obtain ⟨hRe,hIm⟩ := contourPoint_bounds hs (Ioo_subset_Icc_self ht)
  obtain ⟨hl,hr⟩ := contourEndpoint_lower hs (Ioo_subset_Icc_self ht)
  have hg (z : ℂ) (hz : 0 ≤ z.re) (hn : 0 < ‖z‖) : z ∈ Complex.slitPlane := by
    by_cases hp : 0 < z.re
    · exact Or.inl hp
    · apply Or.inr
      intro hi
      have he : z=0 := Complex.ext (le_antisymm (le_of_not_gt hp) hz) hi
      simp only [he,norm_zero,lt_self_iff_false] at hn
  exact ⟨hg _ hRe.1 ((half_pos ht.1).trans_le hl),
    hg _ (by simp only [Complex.sub_re,Complex.one_re]; linarith [hRe.2])
      ((half_pos (sub_pos.mpr ht.2)).trans_le hr)⟩

theorem gap_lower {s t u : ℝ} (hs : s ∈ Icc 0 1) :
    (1-s)*|u-t| ≤ ‖gap s t u‖ := by
  unfold gap
  have h := Complex.abs_re_le_norm (contourPoint s (max t u)-contourPoint s (min t u))
  simp only [Complex.sub_re,contourPoint_re] at h
  have hR := mul_nonneg hs.1 (sub_nonneg.mpr (rectangleReal_monotone
    ((min_le_left t u).trans (le_max_left t u))))
  have he : max t u-min t u = |u-t| := by
    rcases le_total t u with htu|hut
    · rw [max_eq_right htu,min_eq_left htu,abs_of_nonneg (sub_nonneg.mpr htu)]
    · rw [max_eq_left hut,min_eq_right hut,abs_of_nonpos (sub_nonpos.mpr hut)]
      ring
  have h₀ : 0 ≤ (1-s)*|u-t| := mul_nonneg (sub_nonneg.mpr hs.2) (abs_nonneg _)
  have h₁ : (1-s)*(max t u)+(s*rectangleReal (max t u))-
        ((1-s)*(min t u)+(s*rectangleReal (min t u))) =
      (1-s)*|u-t|+s*(rectangleReal (max t u)-rectangleReal (min t u)) := by rw [← he]; ring
  rw [h₁,abs_of_nonneg (add_nonneg h₀ hR)] at h
  linarith

private theorem re_abs_lipschitz (t u : ℝ) : |rectangleReal t-rectangleReal u| ≤ 3*|t-u| := by
  unfold rectangleReal
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  apply max_le
  · simp
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  apply max_le
  · simp
  · rw [show 3*t-1-(3*u-1)=3*(t-u) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]

private theorem im_abs_lipschitz (t u : ℝ) : |rectangleImag t-rectangleImag u| ≤ 3*|t-u| := by
  unfold rectangleImag
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  apply max_le
  · simp
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  apply max_le
  · rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  · rw [show 3*(1-t)-3*(1-u)=3*(-(t-u)) by ring, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]

theorem contourVelocity_lipschitz_bound (t u : ℝ) :
    ‖contourVelocity t-contourVelocity u‖ ≤ 7*|t-u| := by
  have h : ‖rectangle t-rectangle u‖ ≤ (3:ℝ)*|t-u|+3*|t-u| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re,Complex.sub_im,rectangle]
    exact add_le_add (re_abs_lipschitz t u) (im_abs_lipschitz t u)
  unfold contourVelocity
  rw [show rectangle t-(t:ℂ)-(rectangle u-(u:ℂ)) =
    (rectangle t-rectangle u)-((t:ℂ)-(u:ℂ)) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  linarith

theorem contourVelocity_endpoint_bound {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖contourVelocity t‖ ≤ 14*(t*(1-t)) := by
  have hl := contourVelocity_lipschitz_bound t 0
  have hr := contourVelocity_lipschitz_bound t 1
  rw [contourVelocity_zero,sub_zero,sub_zero,abs_of_nonneg ht.1] at hl
  rw [contourVelocity_one,sub_zero,abs_of_nonpos (sub_nonpos.mpr ht.2)] at hr
  by_cases h : t ≤ 1/2
  · have hm := mul_nonneg ht.1 (show 0 ≤ 1/2-t by linarith)
    nlinarith
  · have hm := mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ t-1/2 by linarith)
    nlinarith

theorem rectangleSlope_norm (t : ℝ) : ‖rectangleSlope t‖ = 3 := by
  unfold rectangleSlope
  split_ifs <;> norm_num [norm_mul,Complex.norm_I]

theorem contourTangent_bound {s : ℝ} (hs : s ∈ Icc 0 1) (t : ℝ) :
    ‖contourTangent s t‖ ≤ 3 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,rectangleSlope_norm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hs.2),Real.norm_of_nonneg hs.1]
  linarith [hs.2]

theorem norm_rectangleSlope_sub_one_le (t : ℝ) : ‖rectangleSlope t-1‖ ≤ 4 := by
  exact (norm_sub_le _ _).trans_eq (by rw [rectangleSlope_norm,norm_one]; norm_num)

theorem hasDerivAt_contourPoint_shape (s t : ℝ) :
    HasDerivAt (fun a : ℝ => contourPoint a t) (contourVelocity t) s := by
  have h' : HasDerivAt (fun a : ℝ => (a:ℂ)) 1 s := by
    simpa using! (hasDerivAt_id' s).ofReal_comp
  convert ((h'.const_sub 1).mul_const (t:ℂ)).add (h'.mul_const (rectangle t)) using 1
  · ext a
    simp only [contourPoint,Pi.add_apply]
  · unfold contourVelocity
    ring

theorem hasDerivAt_contourTangent_shape (s t : ℝ) :
    HasDerivAt (fun a : ℝ => contourTangent a t) (rectangleSlope t-1) s := by
  have h' : HasDerivAt (fun a : ℝ => (a:ℂ)) 1 s := by
    simpa using! (hasDerivAt_id' s).ofReal_comp
  convert (h'.const_sub 1).add (h'.mul_const (rectangleSlope t)) using 1
  · ext a
    simp only [contourTangent,Pi.add_apply]
  · ring

private theorem hasDerivAt_rectangle {t : ℝ} (hL : t ≠ 1/3) (hR : t ≠ 2/3) :
    HasDerivAt rectangle (rectangleSlope t) t := by
  have ht : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := by
    simpa using! (hasDerivAt_id' t).ofReal_comp
  by_cases hl : t < 1/3
  · have he : rectangle =ᶠ[𝓝 t] fun u : ℝ => Complex.I*(3*(u:ℂ)) :=
      (eventually_lt_nhds hl).mono fun _ hu => by rw [rectangle_left hu.le]; push_cast; rfl
    convert ((ht.const_mul 3).const_mul Complex.I).congr_of_eventuallyEq he using 1
    rw [rectangleSlope,ite_eq_left hl.le]
    ring
  by_cases hr : t < 2/3
  · have hl' : 1/3 < t := lt_of_le_of_ne (le_of_not_gt hl) hL.symm
    have he : rectangle =ᶠ[𝓝 t] fun u : ℝ => 3*(u:ℂ)-1+Complex.I :=
      (((eventually_gt_nhds hl').and (eventually_lt_nhds hr)).mono fun _ hu => by
        rw [rectangle_middle hu.1.le hu.2.le]
        push_cast
        rfl)
    convert (((ht.const_mul 3).sub_const 1).add_const Complex.I).congr_of_eventuallyEq he using 1
    rw [rectangleSlope,ite_eq_right (not_le.mpr hl'),ite_eq_left hr.le]
    ring
  · have hr' : 2/3 < t := lt_of_le_of_ne (le_of_not_gt hr) hR.symm
    have he : rectangle =ᶠ[𝓝 t] fun u : ℝ => 1+Complex.I*(3*(1-(u:ℂ))) :=
      ((eventually_gt_nhds hr').mono fun _ hu => by
        rw [rectangle_right hu.le]
        push_cast
        rfl)
    convert ((((ht.const_sub 1).const_mul 3).const_mul Complex.I).const_add 1).congr_of_eventuallyEq he using 1
    rw [rectangleSlope,ite_eq_right (not_le.mpr (by linarith : 1/3 < t)),ite_eq_right (not_le.mpr hr')]
    ring

theorem hasDerivAt_contourPoint_parameter (s : ℝ) {t : ℝ} (hL : t ≠ 1/3) (hR : t ≠ 2/3) :
    HasDerivAt (contourPoint s) (contourTangent s t) t := by
  have ht : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := by
    simpa using! (hasDerivAt_id' t).ofReal_comp
  simpa only [contourPoint,contourTangent,mul_one] using!
    (ht.const_mul (1-(s:ℂ))).fun_add ((hasDerivAt_rectangle hL hR).const_mul (s:ℂ))

end SineBetaBKT.Selberg.Contour
