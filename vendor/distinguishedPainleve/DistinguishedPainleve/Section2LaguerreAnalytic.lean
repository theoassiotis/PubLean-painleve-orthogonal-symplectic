import DistinguishedPainleve.Section2NormalFamily
import CauchyMoments.OrthogonalEnsemble
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Vandermonde

/-! The integral estimates in (54)–(56) of arXiv:2009.04760v3. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

theorem measurableSet_positiveRows (N : ℕ) : MeasurableSet (positiveRows N) := by
  have h : positiveRows N = ⋂ j : Fin N, (fun y : JointMoments.Row N => y j) ⁻¹' Ioi 0 := by
    ext y
    simp only [mem_iInter, mem_preimage, mem_Ioi]
    rfl
  rw [h]
  exact MeasurableSet.iInter fun j => (measurable_pi_apply j) measurableSet_Ioi

theorem laguerreMassConstant_pos (N : ℕ) {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    0 < laguerreMassConstant N s := by
  unfold laguerreMassConstant
  refine mul_pos (by exact_mod_cast Nat.factorial_pos N) (Finset.prod_pos fun j _ => ?_)
  exact mul_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j.val]))

/-- The real positive-orthant integrand in (43). -/
def laguerreRealIntegrand (N : ℕ) (s u : ℝ) (y : JointMoments.Row N) : ℝ :=
  (CauchyMoments.eigenvalueVandermonde y) ^ 2 *
    ∏ j : Fin N, (y j + u) ^ s * (y j) ^ s * Real.exp (-(y j))

theorem laguerreRealIntegrand_nonneg (N : ℕ) (s : ℝ) {u : ℝ} (hu : 0 ≤ u)
    {y : JointMoments.Row N} (hy : y ∈ positiveRows N) : 0 ≤ laguerreRealIntegrand N s u y := by
  refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ => ?_)
  have : 0 < y j := hy j
  positivity

private def laguerreComplexIntegrand (N : ℕ) (s : ℝ) (u : ℂ) (y : JointMoments.Row N) : ℂ :=
  (CauchyMoments.eigenvalueVandermonde y : ℂ) ^ 2 *
    ∏ j : Fin N, ((y j : ℂ) + u) ^ (s : ℂ) * (y j : ℂ) ^ (s : ℂ) *
      Complex.exp (-(y j : ℂ))

private theorem laguerreComplexIntegrand_ofReal (N : ℕ) (s : ℝ) {u : ℝ} (hu : 0 ≤ u)
    {y : JointMoments.Row N} (hy : y ∈ positiveRows N) :
    laguerreComplexIntegrand N s (u : ℂ) y = (laguerreRealIntegrand N s u y : ℂ) := by
  unfold laguerreComplexIntegrand laguerreRealIntegrand
  push_cast
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← Complex.ofReal_add, ← Complex.ofReal_cpow (add_nonneg (hy j).le hu),
    ← Complex.ofReal_cpow (hy j).le]

theorem laguerreDeformationIntegral_ofReal (N : ℕ) {s u : ℝ} (hu : 0 ≤ u) :
    laguerreDeformationIntegral N (s : ℂ) (u : ℂ) =
      (↑(∫ y in positiveRows N, laguerreRealIntegrand N s u y) : ℂ) := by
  calc
    _ = ∫ y in positiveRows N, (laguerreRealIntegrand N s u y : ℂ) :=
      setIntegral_congr_fun (measurableSet_positiveRows N) fun y hy =>
        laguerreComplexIntegrand_ofReal N s hu hy
    _ = _ := integral_complex_ofReal

private theorem integrableOn_gammaWeight {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun x : ℝ => x ^ a * Real.exp (-x)) (Ioi 0) := by
  simpa only [add_sub_cancel_right, mul_comm] using
    (Real.GammaIntegral_convergent (s := a + 1) (by linarith))

private theorem rpow_add_shift_le {s u x : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hx : 0 < x) :
    (x + u) ^ s ≤ (1 + u) ^ s * (1 + x ^ s) := by
  by_cases h : x ≤ 1
  · calc
      (x + u) ^ s ≤ (1 + u) ^ s :=
        Real.rpow_le_rpow (by positivity) (by linarith) hs
      _ ≤ (1 + u) ^ s * (1 + x ^ s) := by
        exact le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg hx.le s])
  · have h₁ : 1 ≤ x := le_of_lt (lt_of_not_ge h)
    have hux : x + u ≤ (1 + u) * x := by nlinarith [mul_nonneg hu (sub_nonneg.mpr h₁)]
    calc
      (x + u) ^ s ≤ ((1 + u) * x) ^ s := Real.rpow_le_rpow (by positivity) hux hs
      _ = (1 + u) ^ s * x ^ s := Real.mul_rpow (by positivity) hx.le
      _ ≤ (1 + u) ^ s * (1 + x ^ s) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem integrableOn_laguerreWeight_monomial (k : ℕ) {s u : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hu : 0 ≤ u) :
    IntegrableOn (fun x : ℝ => x ^ k * ((x + u) ^ s * x ^ s * Real.exp (-x))) (Ioi 0) := by
  have hks : -1 < (k : ℝ) + s := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hkss : -1 < (k : ℝ) + s + s := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm : AEStronglyMeasurable (fun x : ℝ => x ^ k * ((x + u) ^ s * x ^ s * Real.exp (-x)))
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  by_cases h : s ≤ 0
  · refine (integrableOn_gammaWeight hkss).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_add hx', Real.rpow_add hx',
      Real.rpow_natCast]
    have hpower := Real.rpow_le_rpow_of_nonpos hx' (le_add_of_nonneg_right hu) h
    calc
      _ ≤ x ^ k * ((x ^ s * x ^ s) * Real.exp (-x)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpower (by positivity)) (by positivity)) (by positivity)
      _ = _ := by ring
  · have hpos : 0 ≤ s := (lt_of_not_ge h).le
    refine ((integrableOn_gammaWeight hks).add (integrableOn_gammaWeight hkss)
      |>.const_mul ((1 + u) ^ s)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ x ^ k * (((1 + u) ^ s * (1 + x ^ s)) * x ^ s * Real.exp (-x)) := by
        gcongr
        exact rpow_add_shift_le hpos hu hx'
      _ = _ := by
        simp only [Pi.add_apply, Real.rpow_add hx', Real.rpow_natCast]
        ring

theorem integrableOn_laguerreRealIntegrand (N : ℕ) {s u : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hu : 0 ≤ u) :
    IntegrableOn (laguerreRealIntegrand N s u) (positiveRows N) := by
  let w (x : ℝ) := (x + u) ^ s * x ^ s * Real.exp (-x)
  let wPositive := (Ioi (0 : ℝ)).indicator w
  let f (j : Fin N) (x : ℝ) := x ^ j.val
  have hpair (i j : Fin N) : Integrable (fun x => f i x * f j x * wPositive x) := by
    refine ((integrableOn_laguerreWeight_monomial (i.val + j.val) hs hu).integrable_indicator
      measurableSet_Ioi).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [wPositive, w, f, hx, pow_add]
  have h := (CauchyMoments.integrable_det_square_weight f wPositive hpair).integrableOn
    (s := positiveRows N)
  refine h.congr_fun (fun y hy => ?_) (measurableSet_positiveRows N)
  have hdet : CauchyMoments.evaluationDeterminant f y = CauchyMoments.eigenvalueVandermonde y := by
    change (Matrix.vandermonde y).transpose.det = _
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rfl
  change CauchyMoments.evaluationDeterminant f y ^ 2 * ∏ i, wPositive (y i) = _
  rw [hdet]
  unfold laguerreRealIntegrand
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact indicator_of_mem (hy j) _

theorem laguerrePhi_ofReal_eq (N : ℕ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    laguerrePhi N s (t : ℂ) =
      ((Real.exp (-t / 2) / laguerreMassConstant N s *
        (∫ y in positiveRows N, laguerreRealIntegrand N s (t / (N : ℝ)) y)) : ℝ) := by
  have hdiv : (t : ℂ) / (N : ℂ) = ((t / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  unfold laguerrePhi
  rw [hdiv, laguerreDeformationIntegral_ofReal N (div_nonneg ht (Nat.cast_nonneg N))]
  push_cast
  rfl

private theorem measurable_laguerreComplexIntegrand (N : ℕ) (s : ℝ) (u : ℂ) :
    Measurable (laguerreComplexIntegrand N s u) := by
  unfold laguerreComplexIntegrand CauchyMoments.eigenvalueVandermonde
  fun_prop

private theorem norm_laguerreComplexIntegrand_le (N : ℕ) (s : ℝ) {u : ℂ} (hu : 0 ≤ u.re)
    {R : ℝ} (hR : ‖u‖ ≤ R) {y : JointMoments.Row N} (hy : y ∈ positiveRows N) :
    ‖laguerreComplexIntegrand N s u y‖ ≤ laguerreRealIntegrand N s (if 0 < s then R else 0) y := by
  unfold laguerreComplexIntegrand laguerreRealIntegrand
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) (sq_nonneg _)
  intro j _
  have hj := hy j
  have hlow : y j ≤ ‖(y j : ℂ) + u‖ := by
    have h := Complex.re_le_norm ((y j : ℂ) + u)
    simp only [Complex.add_re, Complex.ofReal_re] at h
    linarith
  have hupp : ‖(y j : ℂ) + u‖ ≤ y j + R := by
    calc
      _ ≤ ‖(y j : ℂ)‖ + ‖u‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_of_nonneg hj.le]; linarith
  have hpow : ‖(y j : ℂ) + u‖ ^ s ≤ (y j + (if 0 < s then R else 0)) ^ s := by
    split_ifs with hs
    · exact Real.rpow_le_rpow (norm_nonneg _) hupp hs.le
    · rw [add_zero]
      exact Real.rpow_le_rpow_of_nonpos hj hlow (le_of_not_gt hs)
  simp only [norm_mul, Complex.norm_cpow_real, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  rw [Complex.norm_of_nonneg hj.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hj.le _))
    (Real.exp_nonneg _)

private theorem nonneg_laguerreRealShift {s R : ℝ} (hR : 0 ≤ R) :
    0 ≤ (if 0 < s then R else 0) := by split_ifs <;> positivity

private theorem norm_laguerreDeformationIntegral_le (N : ℕ) {s : ℝ} (hs : -(1 / 2 : ℝ) < s)
    {u : ℂ} (hu : 0 ≤ u.re) {R : ℝ} (hR : ‖u‖ ≤ R) :
    ‖laguerreDeformationIntegral N (s : ℂ) u‖ ≤
      ∫ y in positiveRows N, laguerreRealIntegrand N s (if 0 < s then R else 0) y := by
  apply norm_integral_le_of_norm_le
    (integrableOn_laguerreRealIntegrand N hs (nonneg_laguerreRealShift ((norm_nonneg u).trans hR)))
  filter_upwards [ae_restrict_mem (measurableSet_positiveRows N)] with y hy
  exact norm_laguerreComplexIntegrand_le N s hu hR hy

private theorem laguerreComplexIntegrand_hasDerivAt (N : ℕ) (s : ℝ) {u : ℂ} (hu : 0 ≤ u.re)
    {y : JointMoments.Row N} (hy : y ∈ positiveRows N) :
    HasDerivAt (fun w => laguerreComplexIntegrand N s w y)
      (laguerreComplexIntegrand N s u y * ∑ j : Fin N, (s : ℂ) / ((y j : ℂ) + u)) u := by
  let f (j : Fin N) (w : ℂ) := ((y j : ℂ) + w) ^ (s : ℂ) * (y j : ℂ) ^ (s : ℂ) *
    Complex.exp (-(y j : ℂ))
  let c (j : Fin N) := (s : ℂ) / ((y j : ℂ) + u)
  have hf (j : Fin N) : HasDerivAt (f j) (f j u * c j) u := by
    have hj : 0 < ((y j : ℂ) + u).re := by
      simpa only [Complex.add_re, Complex.ofReal_re] using add_pos_of_pos_of_nonneg (hy j) hu
    have hslit : ((y j : ℂ) + u) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hj)
    have h := ((hasDerivAt_id u).const_add (y j : ℂ)).cpow_const (c := (s : ℂ)) hslit
    convert (h.mul_const ((y j : ℂ) ^ (s : ℂ))).mul_const (Complex.exp (-(y j : ℂ))) using 1
    · rfl
    · unfold f c
      simp only [id_eq, mul_one, Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hslit),
        Complex.cpow_one]
      ring
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun j _ => hf j)
  have hsum : (∑ j : Fin N, (∏ k ∈ Finset.univ.erase j, f k u) * (f j u * c j)) =
      (∏ j : Fin N, f j u) * ∑ j : Fin N, c j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, Finset.prod_erase_mul _ _ hj]
  simp only [smul_eq_mul, hsum] at h
  simpa only [laguerreComplexIntegrand, f, c, mul_assoc] using
    h.const_mul ((CauchyMoments.eigenvalueVandermonde y : ℂ) ^ 2)

private theorem continuousWithinAt_laguerreDeformationIntegral_ofReal_zero
    (N : ℕ) {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    ContinuousWithinAt (fun t : ℝ => laguerreDeformationIntegral N (s : ℂ) (t : ℂ))
      (Ici 0) 0 := by
  let μ := (volume : Measure (JointMoments.Row N)).restrict (positiveRows N)
  have hyPos : ∀ᵐ y ∂μ, y ∈ positiveRows N := ae_restrict_mem (measurableSet_positiveRows N)
  let q : ℝ := if 0 < s then 1 else 0
  have hq : 0 ≤ q := nonneg_laguerreRealShift zero_le_one
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (laguerreRealIntegrand N s q) (Eventually.of_forall fun _ =>
      (measurable_laguerreComplexIntegrand N s _).aestronglyMeasurable) ?_
    (integrableOn_laguerreRealIntegrand N hs hq) ?_
  · have hl : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, t ∈ Ici (0 : ℝ) := self_mem_nhdsWithin
    have hh : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, t ∈ Iio (1 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hl, hh] with t ht ht'
    have ht₀ : 0 ≤ t := ht
    have ht₁ : t < 1 := ht'
    have htC : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_of_nonneg ht₀]; exact ht₁.le
    exact hyPos.mono fun y hy => norm_laguerreComplexIntegrand_le N s (by simpa using ht₀) htC hy
  · filter_upwards [hyPos] with y hy
    have h := (laguerreComplexIntegrand_hasDerivAt N s (u := 0) (by simp) hy).continuousAt
    have hcomp := h.comp_of_eq (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)))
      Complex.ofReal_zero
    simpa only [Function.comp_def, Complex.ofReal_zero, laguerreComplexIntegrand] using
      hcomp.continuousWithinAt.tendsto

/-- Right continuity of (43) at zero, by domination with the shift zero or one
according to the sign of `s`. -/
theorem continuousWithinAt_laguerrePhi_ofReal_zero (N : ℕ) {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) :
    ContinuousWithinAt (fun t : ℝ => laguerrePhi N s (t : ℂ)) (Ici 0) 0 := by
  have hD := continuousWithinAt_laguerreDeformationIntegral_ofReal_zero N hs
  have hscale : ContinuousWithinAt (fun t : ℝ => t / N) (Ici 0) 0 := by fun_prop
  have hmaps : MapsTo (fun t : ℝ => t / N) (Ici 0) (Ici 0) := by
    intro t ht
    change 0 ≤ t / (N : ℝ)
    exact div_nonneg ht (Nat.cast_nonneg N)
  have hComp := hD.comp_of_eq hscale hmaps (zero_div (N : ℝ))
  have hPrefactor : ContinuousWithinAt
      (fun t : ℝ => Complex.exp (-(t : ℂ) / 2) / (laguerreMassConstant N s : ℂ)) (Ici 0) 0 := by
    fun_prop
  have hComp' : ContinuousWithinAt
      (fun t : ℝ => laguerreDeformationIntegral N (s : ℂ) ((t : ℂ) / (N : ℂ))) (Ici 0) 0 := by
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using hComp
  exact hPrefactor.mul hComp'

/-- The deformed Laguerre integral is holomorphic on the open right half-plane.
The compact domination used in (55) also bounds the derivative on a smaller
neighborhood, thanks to the lower bound on each `‖y j + u‖`. -/
theorem analyticOnNhd_laguerreDeformationIntegral (N : ℕ) {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) :
    AnalyticOnNhd ℂ (laguerreDeformationIntegral N (s : ℂ)) rightHalfPlane := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_rightHalfPlane
  intro u hu
  have hu₀ : 0 < u.re := hu
  let δ := u.re / 2
  let R := ‖u‖ + 1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let W := {w : ℂ | δ < w.re ∧ ‖w‖ < R}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have huW : u ∈ W := ⟨by dsimp [δ]; linarith, by dsimp [R]; linarith⟩
  let μ := (volume : Measure (JointMoments.Row N)).restrict (positiveRows N)
  have hyPos : ∀ᵐ y ∂μ, y ∈ positiveRows N := ae_restrict_mem (measurableSet_positiveRows N)
  let b := laguerreRealIntegrand N s (if 0 < s then R else 0)
  have hb : Integrable b μ :=
    integrableOn_laguerreRealIntegrand N hs (nonneg_laguerreRealShift (by dsimp [R]; positivity))
  let D (w : ℂ) (y : JointMoments.Row N) :=
    laguerreComplexIntegrand N s w y * ∑ j : Fin N, (s : ℂ) / ((y j : ℂ) + w)
  have hInt : Integrable (laguerreComplexIntegrand N s u) μ := hb.mono'
    (measurable_laguerreComplexIntegrand N s u).aestronglyMeasurable
    (hyPos.mono fun _ hy => norm_laguerreComplexIntegrand_le N s hu₀.le huW.2.le hy)
  have hD_meas : AEStronglyMeasurable (D u) μ := by
    apply Measurable.aestronglyMeasurable
    exact (measurable_laguerreComplexIntegrand N s u).mul (by fun_prop)
  let C := (N : ℝ) * (‖(s : ℂ)‖ / δ)
  have hD_bound : ∀ᵐ y ∂μ, ∀ w ∈ W, ‖D w y‖ ≤ b y * C := by
    filter_upwards [hyPos] with y hy w hw
    have hw₁ : δ < w.re := hw.1
    have hsum : ‖∑ j : Fin N, (s : ℂ) / ((y j : ℂ) + w)‖ ≤ C := by
      calc
        _ ≤ ∑ j : Fin N, ‖(s : ℂ) / ((y j : ℂ) + w)‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin N, ‖(s : ℂ)‖ / δ := by
          apply Finset.sum_le_sum
          intro j _
          have hRe := Complex.re_le_norm ((y j : ℂ) + w)
          simp only [Complex.add_re, Complex.ofReal_re] at hRe
          have hnorm : δ ≤ ‖(y j : ℂ) + w‖ := by linarith [hy j]
          rw [norm_div]
          exact div_le_div_of_nonneg_left (norm_nonneg _) hδ hnorm
        _ = C := by simp [C, nsmul_eq_mul]
    have hF := norm_laguerreComplexIntegrand_le N s (hδ.trans hw₁).le hw.2.le hy
    change ‖laguerreComplexIntegrand N s w y * (∑ j : Fin N, (s : ℂ) / ((y j : ℂ) + w))‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hF hsum (norm_nonneg _) ((norm_nonneg _).trans hF)
  have hDeriv : ∀ᵐ y ∂μ, ∀ w ∈ W,
      HasDerivAt (fun v => laguerreComplexIntegrand N s v y) (D w y) w := by
    filter_upwards [hyPos] with y hy w hw
    exact laguerreComplexIntegrand_hasDerivAt N s (hδ.trans hw.1).le hy
  obtain ⟨_, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (hW.mem_nhds huW) (Eventually.of_forall fun w =>
      (measurable_laguerreComplexIntegrand N s w).aestronglyMeasurable)
    hInt hD_meas hD_bound (hb.mul_const C) hDeriv
  exact h.differentiableAt.differentiableWithinAt

private theorem complex_div_natCast_re (z : ℂ) (N : ℕ) :
    (z / (N : ℂ)).re = z.re / (N : ℝ) := by
  calc
    _ = (z * (((N : ℝ)⁻¹ : ℝ) : ℂ)).re := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv]
    _ = _ := by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, div_eq_mul_inv]

theorem analyticOnNhd_laguerrePhi {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) : AnalyticOnNhd ℂ (laguerrePhi N s) rightHalfPlane := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_rightHalfPlane
  unfold laguerrePhi
  refine DifferentiableOn.mul (by fun_prop) ?_
  refine (analyticOnNhd_laguerreDeformationIntegral N hs).differentiableOn.comp (by fun_prop) ?_
  intro z hz
  change 0 < (z / (N : ℂ)).re
  rw [complex_div_natCast_re]
  exact div_pos hz (by exact_mod_cast hN)

private theorem norm_exp_half_le_one {z : ℂ} (hz : 0 ≤ z.re) : ‖Complex.exp (-z / 2)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp [div_nonpos_of_nonpos_of_nonneg, hz]

/-- The compact-local estimate following (55). The comparison real shift is `R`
for positive `s` and is zero for nonpositive `s`. -/
theorem norm_laguerrePhi_le (hfinite : FiniteIntegralRepresentation) {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : -(1 / 2 : ℝ) < s) {z : ℂ} (hz : 0 ≤ z.re) {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖laguerrePhi N s z‖ ≤ Real.exp ((if 0 < s then R else 0) / 2) := by
  let t := if 0 < s then R else 0
  have hRN : 0 < (N : ℝ) := by exact_mod_cast hN
  have hMass := laguerreMassConstant_pos N hs
  have hR₀ := (norm_nonneg z).trans hR
  have ht : 0 ≤ t := nonneg_laguerreRealShift hR₀
  have htN := div_nonneg ht hRN.le
  let I := ∫ y in positiveRows N, laguerreRealIntegrand N s (t / (N : ℝ)) y
  have hI : 0 ≤ I := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (measurableSet_positiveRows N)] with y hy
    exact laguerreRealIntegrand_nonneg N s htN hy
  have hzN : 0 ≤ (z / (N : ℂ)).re := by
    rw [complex_div_natCast_re]
    exact div_nonneg hz hRN.le
  have hnormzN : ‖z / (N : ℂ)‖ ≤ R / N := by
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_of_nonneg hRN.le]
    exact div_le_div_of_nonneg_right hR hRN.le
  have hD := norm_laguerreDeformationIntegral_le N hs hzN hnormzN
  have hshift : (if 0 < s then R / (N : ℝ) else 0) = t / (N : ℝ) := by simp [t, ite_div]
  rw [hshift] at hD
  have hReal : ‖laguerrePhi N s (t : ℂ)‖ = Real.exp (-t / 2) / laguerreMassConstant N s * I := by
    rw [laguerrePhi_ofReal_eq N s ht, Complex.norm_of_nonneg (by positivity)]
  have hReal_le : ‖laguerrePhi N s (t : ℂ)‖ ≤ 1 := by
    rw [← hfinite N s t hN hs ht]
    exact norm_finitePhi_le_one N s t hN hs
  calc
    ‖laguerrePhi N s z‖ ≤ 1 / laguerreMassConstant N s * I := by
      unfold laguerrePhi
      rw [norm_mul, norm_div, Complex.norm_of_nonneg hMass.le]
      gcongr
      exact norm_exp_half_le_one hz
    _ = Real.exp (t / 2) * ‖laguerrePhi N s (t : ℂ)‖ := by
      rw [hReal]
      calc
        _ = (Real.exp (t / 2) * Real.exp (-t / 2)) / laguerreMassConstant N s * I := by
          rw [← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero]
        _ = _ := by ring
    _ ≤ Real.exp (t / 2) := by simpa using mul_le_mul_of_nonneg_left hReal_le (Real.exp_nonneg _)

theorem laguerrePhi_compact_bound (hfinite : FiniteIntegralRepresentation)
    (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (K : Set ℂ) (hK : IsCompact K) (hKsub : K ⊆ rightHalfPlane) :
    ∃ M : ℝ, ∀ n : ℕ, ∀ z ∈ K, ‖laguerrePhi (n + 1) s z‖ ≤ M := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  exact ⟨Real.exp ((if 0 < s then R else 0) / 2), fun n z hz =>
    norm_laguerrePhi_le hfinite (Nat.succ_pos n) hs (show 0 < z.re from hKsub hz).le (hR z hz)⟩

/-- Proposition 2.4, including convergence of all complex derivatives, follows
from the finite integral representation of (43). -/
theorem proposition2_4_of_finiteIntegral (hfinite : FiniteIntegralRepresentation) :
    Proposition2_4 :=
  proposition2_4_of_finiteIntegralRepresentation hfinite
    (fun _ hs n => analyticOnNhd_laguerrePhi (Nat.succ_pos n) hs)
    (laguerrePhi_compact_bound hfinite)

end

end DistinguishedPainleve
