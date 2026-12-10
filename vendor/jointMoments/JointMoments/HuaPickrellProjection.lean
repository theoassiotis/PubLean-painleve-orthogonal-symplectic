import JointMoments.ISDEKernel
import ISDE.Intertwiners.HuaPickrellExplicitEquilibrium
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import CauchyMoments.BesselSquareWeber
import CauchyMoments.BesselProductIntegrability

/-! Analytic prerequisites for Qiu, Proposition 3.7 (arXiv:1410.1167v1).
The checked finite projections and local kernel limit give the squared-row
norm inequality by Fatou. The full parameter-shift identity (59), the unit
norm of its actual Bessel vector, the reproduction of the rank-one term,
and the weighted angular bound (54) are also proved. The infinite kernel's
projection identity still requires the positive-parameter tail argument. -/

open Filter MeasureTheory Set Polynomial
open scoped ENNReal Topology

namespace JointMoments
noncomputable section

private theorem finite_rescaled_square_integrable (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (n : ℕ) (x : ℝ) :
    Integrable (fun y => ISDE.huaPickrellRescaledKernel s hs n (x, y) ^ 2) := by
  have hN : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have h := (ISDE.integrable_huaPickrellFiniteKernel_sq s (n + 1) hs
    (((n + 1 : ℕ) : ℝ) * x)).comp_mul_left' hN
  convert h.const_mul (((n + 1 : ℕ) : ℝ) ^ 2) using 1
  funext y
  simp only [ISDE.huaPickrellRescaledKernel, mul_pow]

private theorem integral_finite_rescaled_square (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (n : ℕ) (x : ℝ) :
    (∫ y, ISDE.huaPickrellRescaledKernel s hs n (x, y) ^ 2) =
      ISDE.huaPickrellRescaledKernel s hs n (x, x) := by
  have hN : 0 < (((n + 1 : ℕ) : ℝ)) := by positivity
  simp only [ISDE.huaPickrellRescaledKernel, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun y => ISDE.huaPickrellFiniteKernel s (n + 1) hs (((n + 1 : ℕ) : ℝ) * x) y ^ 2),
    ISDE.integral_huaPickrellFiniteKernel_sq, abs_of_pos (inv_pos.mpr hN), smul_eq_mul]
  field_simp

private theorem tendsto_gauged_kernel (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Tendsto (fun n => ISDE.huaPickrellGaugedKernel s hs n (x, y)) atTop
      (𝓝 (ISDE.huaPickrellBesselKernel s x y)) := by
  have hsub : ({x, y} : Set ℝ) ⊆ ISDE.huaPickrellPointSpace := by
    intro z hz
    rcases hz with rfl | hz
    · exact hx
    · simpa only [mem_singleton_iff] using (hz ▸ hy)
  exact (ISDE.huaPickrellKernelLimit s hs {x, y} ((finite_singleton y).insert x).isCompact hsub).tendsto_at
    ⟨by simp, by simp⟩

private theorem sign_abs_one {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

private theorem gauged_square_eq_rescaled (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (n : ℕ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ISDE.huaPickrellGaugedKernel s hs n (x, y) ^ 2 =
      ISDE.huaPickrellRescaledKernel s hs n (x, y) ^ 2 := by
  have habs : |ISDE.huaPickrellGaugedKernel s hs n (x, y)| =
      |ISDE.huaPickrellRescaledKernel s hs n (x, y)| := by
    simp only [ISDE.huaPickrellGaugedKernel, abs_mul, abs_pow,
      sign_abs_one hx, sign_abs_one hy, one_mul, one_pow]
  calc
    _ = |ISDE.huaPickrellGaugedKernel s hs n (x, y)| ^ 2 := (sq_abs _).symm
    _ = |ISDE.huaPickrellRescaledKernel s hs n (x, y)| ^ 2 := congrArg (fun z => z ^ 2) habs
    _ = _ := sq_abs _

private theorem gauged_diagonal_eq_rescaled (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ISDE.huaPickrellGaugedKernel s hs n (x, x) =
      ISDE.huaPickrellRescaledKernel s hs n (x, x) := by
  have hsign : Real.sign x * Real.sign x = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]
  simp only [ISDE.huaPickrellGaugedKernel, hsign, one_pow, one_mul]

/-- The actual Bessel kernel row is measurable; the excluded point has
no bearing on this assertion or its Lebesgue integral. -/
theorem measurable_huaPickrellKernel_row (s : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Measurable (fun y => huaPickrellKernel s x y) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro y hy
  have hy' : y ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hy
  simp_rw [huaPickrellKernel_eq_isde]
  exact ((ISDE.continuousAt_huaPickrellBesselKernel s hx hy').comp
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

/-- Fatou's lemma gives the inequality forced by the finite orthogonal
projections. Equality is the additional analytic content of Qiu 3.7. -/
theorem lintegral_huaPickrellKernel_row_sq_le (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x : ℝ} (hx : x ≠ 0) :
    (∫⁻ y, ENNReal.ofReal (huaPickrellKernel s x y ^ 2)) ≤
      ENNReal.ofReal (huaPickrellKernel s x x) := by
  have hs' : (-1 / 2 : ℝ) < s := by linarith
  let F (n : ℕ) (y : ℝ) := ENNReal.ofReal (ISDE.huaPickrellRescaledKernel s hs' n (x, y) ^ 2)
  have hmeas (n : ℕ) : Measurable (F n) :=
    (((ISDE.continuous_huaPickrellRescaledKernel s hs' n).comp
      (continuous_const.prodMk continuous_id)).pow 2).measurable.ennreal_ofReal
  have hnonzero : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
  have hlimit : ∀ᵐ y : ℝ, Tendsto (fun n => F n y) atTop
      (𝓝 (ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x y ^ 2))) := by
    filter_upwards [hnonzero] with y hy
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_gauged_kernel s hs' hx hy).pow 2)
    simpa only [F, Function.comp_def, gauged_square_eq_rescaled s hs' _ hx hy] using h
  have hdiag : Tendsto (fun n => ISDE.huaPickrellRescaledKernel s hs' n (x, x)) atTop
      (𝓝 (ISDE.huaPickrellBesselKernel s x x)) := by
    simpa only [gauged_diagonal_eq_rescaled s hs' _ hx] using tendsto_gauged_kernel s hs' hx hx
  have hint (n : ℕ) : (∫⁻ y, F n y) =
      ENNReal.ofReal (ISDE.huaPickrellRescaledKernel s hs' n (x, x)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (finite_rescaled_square_integrable s hs' n x)
      (Eventually.of_forall fun _ => sq_nonneg _), integral_finite_rescaled_square]
  have hIntLimit : Tendsto (fun n => ∫⁻ y, F n y) atTop
      (𝓝 (ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x))) := by
    simp_rw [hint]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiag
  simp_rw [huaPickrellKernel_eq_isde]
  calc
    _ = ∫⁻ y, liminf (fun n => F n y) atTop :=
      lintegral_congr_ae (hlimit.mono fun y hy => hy.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ y, F n y) atTop := lintegral_liminf_le hmeas
    _ = _ := hIntLimit.liminf_eq

/-- Every row of the actual infinite kernel has an integrable square. -/
theorem integrable_huaPickrellKernel_row_sq (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x : ℝ} (hx : x ≠ 0) : Integrable (fun y => huaPickrellKernel s x y ^ 2) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_huaPickrellKernel_row s hx).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)).mp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_huaPickrellKernel_row_sq_le s hs hx)


/-- The actual kernel rows define elements of the Lebesgue `L²` space. -/
theorem memLp_huaPickrellKernel_row (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x : ℝ} (hx : x ≠ 0) : MemLp (fun y => huaPickrellKernel s x y) 2 :=
  (memLp_two_iff_integrable_sq (measurable_huaPickrellKernel_row s hx).aestronglyMeasurable).mpr
    (integrable_huaPickrellKernel_row_sq s hs hx)

/-- The rank-one vector in Qiu's parameter-shift identity (59), before
normalization by the square root of `s + 1/2`. -/
def huaPickrellShiftVector (s x : ℝ) : ℝ :=
  Real.sign x / Real.sqrt |x| * CauchyMoments.realBesselJ (s + 1 / 2) (1 / |x|)

/-- The off-diagonal form of Qiu (59), for the literal receiving kernel. -/
theorem huaPickrellKernel_parameter_shift_of_ne (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    huaPickrellKernel s x y = Real.sign x * Real.sign y * huaPickrellKernel (s + 1) x y +
      (s + 1 / 2) * huaPickrellShiftVector s x * huaPickrellShiftVector s y := by
  have hrec (z : ℝ) (hz : z ≠ 0) :
      CauchyMoments.realBesselJ (s + 1 + 1 / 2) (1 / |z|) =
        2 * (s + 1 / 2) * |z| * CauchyMoments.realBesselJ (s + 1 / 2) (1 / |z|) -
          CauchyMoments.realBesselJ (s - 1 / 2) (1 / |z|) := by
    have h := ISDE.besselJ_recurrence_real_full (s - 1 / 2) (1 / |z|)
      (by linarith) (one_div_pos.mpr (abs_pos.mpr hz))
    rw [show s - 1 / 2 + 1 = s + 1 / 2 by ring,
      show s - 1 / 2 + 2 = s + 1 + 1 / 2 by ring] at h
    rw [div_div_eq_mul_div, div_one] at h
    linarith only [h]
  have hq (t : ℝ) : ISDE.qiuHuaPickrellBesselKernel t x y =
      (1 / 2) * (((1 / Real.sqrt |x|) * CauchyMoments.realBesselJ (t - 1 / 2) (1 / |x|)) *
        ((Real.sign y / Real.sqrt |y|) * CauchyMoments.realBesselJ (t + 1 / 2) (1 / |y|)) -
        ((1 / Real.sqrt |y|) * CauchyMoments.realBesselJ (t - 1 / 2) (1 / |y|)) *
        ((Real.sign x / Real.sqrt |x|) * CauchyMoments.realBesselJ (t + 1 / 2) (1 / |x|))) /
        (x - y) := by
    change (1 / 2) * (if x = y then _ else _) = _
    rw [ite_eq_right hxy]
    ring
  rw [huaPickrellKernel_eq_qiu s x y hs,
    huaPickrellKernel_eq_qiu (s + 1) x y (by linarith), hq, hq]
  rw [show s + 1 - 1 / 2 = s + 1 / 2 by ring, hrec x hx, hrec y hy]
  unfold huaPickrellShiftVector
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  all_goals
    simp only [abs_of_neg, abs_of_pos, Real.sign_of_neg, Real.sign_of_pos,
      hx', hy', one_mul, neg_mul, mul_neg, neg_neg]
    field_simp
    ring


private theorem shiftVector_square_reciprocal (s t : ℝ) (ht : 0 < t) :
    t ^ (-(2 : ℝ)) * huaPickrellShiftVector s t⁻¹ ^ 2 =
      t ^ (-(1 : ℝ)) * CauchyMoments.realBesselJ (s + 1 / 2) t *
        CauchyMoments.realBesselJ (s + 1 / 2) t := by
  unfold huaPickrellShiftVector
  rw [Real.sign_of_pos (inv_pos.mpr ht), abs_of_pos (inv_pos.mpr ht)]
  simp only [one_div, inv_inv, mul_pow, inv_pow, Real.sq_sqrt (inv_nonneg.mpr ht.le)]
  rw [Real.rpow_neg ht.le, Real.rpow_two, Real.rpow_neg_one]
  field_simp

private theorem integrableOn_shiftVector_square_pos (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    IntegrableOn (fun x => huaPickrellShiftVector s x ^ 2) (Ioi 0) := by
  have he := integrableOn_Ioi_comp_rpow_iff (fun x => huaPickrellShiftVector s x ^ 2)
    (p := -1) (by norm_num)
  norm_num only [abs_neg, abs_one, one_mul, show (-1 : ℝ) - 1 = -2 by norm_num,
    Real.rpow_neg_one, smul_eq_mul] at he
  apply he.mp
  apply (CauchyMoments.integrableOn_besselProduct (s + 1 / 2) (s + 1 / 2) 1
    (by linarith) (by linarith) (by norm_num) (by linarith)).congr_fun
    (fun t ht => (shiftVector_square_reciprocal s t ht).symm) measurableSet_Ioi

private theorem integral_shiftVector_square_pos (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    (∫ x in Ioi 0, huaPickrellShiftVector s x ^ 2) = 1 / (2 * (s + 1 / 2)) := by
  have he := integral_comp_rpow_Ioi (fun x => huaPickrellShiftVector s x ^ 2)
    (p := -1) (by norm_num)
  norm_num only [abs_neg, abs_one, one_mul, show (-1 : ℝ) - 1 = -2 by norm_num,
    Real.rpow_neg_one, smul_eq_mul] at he
  rw [← he]
  calc
    _ = ∫ t in Ioi 0, t ^ (-(1 : ℝ)) * CauchyMoments.realBesselJ (s + 1 / 2) t *
        CauchyMoments.realBesselJ (s + 1 / 2) t :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => shiftVector_square_reciprocal s t ht)
    _ = _ := by
      have ha : 0 < s + 1 / 2 := by linarith
      have hw := CauchyMoments.integral_besselSquare_weber (s + 1 / 2) 1 ha
        (by norm_num) (by linarith)
      norm_num only [sub_self, zero_div, add_zero, one_add_one_eq_two, div_self (by norm_num : (2 : ℝ) ≠ 0),
        Real.Gamma_one_half_eq, Real.Gamma_one] at hw
      rw [hw]
      rw [Real.Gamma_add_one ha.ne']
      have hG : 0 < Real.Gamma (s + 1 / 2) := Real.Gamma_pos_of_pos ha
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      ring

private theorem shiftVector_square_even (s x : ℝ) :
    huaPickrellShiftVector s (-x) ^ 2 = huaPickrellShiftVector s x ^ 2 := by
  simp only [huaPickrellShiftVector, Real.sign_neg, abs_neg, neg_div, neg_mul, neg_sq]

/-- The rank-one vector occurring in Qiu (59) is genuinely square
integrable on the full real parameter range. -/
theorem integrable_huaPickrellShiftVector_sq (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    Integrable (fun x => huaPickrellShiftVector s x ^ 2) := by
  have hp := integrableOn_shiftVector_square_pos s hs
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
  have hn : IntegrableOn (fun x => huaPickrellShiftVector s x ^ 2) (Iio 0) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 hp
    simpa only [hpre, Function.comp_def, shiftVector_square_even] using h
  have hcover : (Iio 0 ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
    simp only [mem_union, mem_Iio, mem_Ioi, mem_univ]
    exact propext ⟨fun _ => trivial, fun _ => lt_or_gt_of_ne hx⟩
  have hu := hn.union hp
  change Integrable (fun x => huaPickrellShiftVector s x ^ 2)
    (volume.restrict (Iio 0 ∪ Ioi 0)) at hu
  rw [Measure.restrict_congr_set hcover, Measure.restrict_univ] at hu
  exact hu

/-- Exact square norm of the unnormalized perturbation vector in Qiu (59). -/
theorem integral_huaPickrellShiftVector_sq (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    (∫ x, huaPickrellShiftVector s x ^ 2) = 1 / (s + 1 / 2) := by
  have hi := integrable_huaPickrellShiftVector_sq s hs
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
  have hneg : (∫ x in Iio 0, huaPickrellShiftVector s x ^ 2) =
      ∫ x in Ioi 0, huaPickrellShiftVector s x ^ 2 := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding
      ((Ioi 0).indicator (fun x => huaPickrellShiftVector s x ^ 2))
    have he (x : ℝ) : (Ioi 0).indicator (fun x => huaPickrellShiftVector s x ^ 2) (-x) =
        (Iio 0).indicator (fun x => huaPickrellShiftVector s x ^ 2) x := by
      by_cases hx : x < 0
      · rw [Set.indicator_of_mem (s := Ioi 0) (a := -x) (neg_pos.mpr hx),
          Set.indicator_of_mem (s := Iio 0) (a := x) hx, shiftVector_square_even]
      · rw [Set.indicator_of_notMem (s := Ioi 0) (a := -x) (by simpa only [mem_Ioi, neg_pos] using hx),
          Set.indicator_of_notMem (s := Iio 0) (a := x) hx]
    simp_rw [he] at h
    rwa [integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi] at h
  have hcover : (Iio 0 ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
    simp only [mem_union, mem_Iio, mem_Ioi, mem_univ]
    exact propext ⟨fun _ => trivial, fun _ => lt_or_gt_of_ne hx⟩
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← Measure.restrict_congr_set hcover]
  rw [setIntegral_union (disjoint_left.mpr (by
      intro x hx hx'
      have h₁ : x < 0 := hx
      have h₂ : 0 < x := hx'
      linarith))
    measurableSet_Ioi hi.integrableOn hi.integrableOn, hneg,
    integral_shiftVector_square_pos s hs]
  field_simp
  ring

/-- Thus the normalized perturbation has square integral exactly one. -/
theorem integral_normalized_huaPickrellShiftVector_sq (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    (∫ x, (Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x) ^ 2) = 1 := by
  have ha : 0 < s + 1 / 2 := by linarith
  simp_rw [mul_pow, Real.sq_sqrt ha.le]
  rw [integral_const_mul, integral_huaPickrellShiftVector_sq s hs]
  simpa only [one_div] using mul_inv_cancel₀ ha.ne'


private theorem continuousAt_huaPickrellShiftVector (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x : ℝ} (hx : x ≠ 0) : ContinuousAt (huaPickrellShiftVector s) x := by
  let c : ℝ := (2 : ℝ) ^ (2 * s + 1 / 2) * Real.Gamma (s + 3 / 2)
  have hc : c ≠ 0 := (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by linarith : 0 < s + 3 / 2))).ne'
  have he (y : ℝ) : ISDE.huaPickrellBesselY2 s y = c * huaPickrellShiftVector s y := by
    unfold ISDE.huaPickrellBesselY2 huaPickrellShiftVector c
    ring
  have h := (ISDE.contDiffAt_huaPickrellBesselY2 s hx).continuousAt.div_const c
  have he' : (fun y => ISDE.huaPickrellBesselY2 s y / c) = huaPickrellShiftVector s := by
    funext y
    rw [he, mul_div_cancel_left₀ _ hc]
  rwa [he'] at h

/-- Qiu's full parameter-shift identity (59), including the removable
kernel value on the diagonal. -/
theorem huaPickrellKernel_parameter_shift (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    huaPickrellKernel s x y = Real.sign x * Real.sign y * huaPickrellKernel (s + 1) x y +
      (s + 1 / 2) * huaPickrellShiftVector s x * huaPickrellShiftVector s y := by
  by_cases hxy : x = y
  · subst y
    let z (n : ℕ) : ℝ := x + 1 / ((n : ℝ) + 1)
    have hz : Tendsto z atTop (𝓝 x) := by
      have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      simpa only [z, one_div, add_zero, Function.comp_def] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp ht)
    have hnonzero : ∀ᶠ n in atTop, z n ≠ 0 := hz.eventually (eventually_ne_nhds hx)
    have hK (t : ℝ) : ContinuousAt (fun y => huaPickrellKernel t x y) x := by
      simp_rw [huaPickrellKernel_eq_isde]
      exact (ISDE.continuousAt_huaPickrellBesselKernel t hx hx).comp
        (continuous_const.prodMk continuous_id).continuousAt
    have hsign : ContinuousAt Real.sign x := by
      have he : ∀ᶠ y in 𝓝 x, Real.sign y = Real.sign x := by
        rcases lt_or_gt_of_ne hx with hx' | hx'
        · filter_upwards [gt_mem_nhds hx'] with y hy'
          rw [Real.sign_of_neg hy', Real.sign_of_neg hx']
        · filter_upwards [lt_mem_nhds hx'] with y hy'
          rw [Real.sign_of_pos hy', Real.sign_of_pos hx']
      exact tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
    have hvec := continuousAt_huaPickrellShiftVector s hs hx
    have hR : ContinuousAt (fun y => Real.sign x * Real.sign y * huaPickrellKernel (s + 1) x y +
        (s + 1 / 2) * huaPickrellShiftVector s x * huaPickrellShiftVector s y) x :=
      ((hsign.const_mul (Real.sign x)).mul (hK (s + 1))).add
        (hvec.const_mul ((s + 1 / 2) * huaPickrellShiftVector s x))
    have he : (fun n => huaPickrellKernel s x (z n)) =ᶠ[atTop]
        (fun n => Real.sign x * Real.sign (z n) * huaPickrellKernel (s + 1) x (z n) +
          (s + 1 / 2) * huaPickrellShiftVector s x * huaPickrellShiftVector s (z n)) := by
      filter_upwards [hnonzero] with n hn
      apply huaPickrellKernel_parameter_shift_of_ne s hs hx hn
      have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [z]
      linarith
    exact tendsto_nhds_unique ((hK s).tendsto.comp hz)
      ((hR.tendsto.comp hz).congr' he.symm)
  · exact huaPickrellKernel_parameter_shift_of_ne s hs hx hy hxy


/-- The uniform weighted angular-polynomial estimate (54) in Qiu's
positive-parameter projection argument follows from the proved Golinskii bound. -/
theorem huaPickrell_weightedAngularPolynomial_bound (s : ℝ) (hs : 0 ≤ s)
    (P : ℕ → ℂ[X]) (hG : ISDE.HuaPickrellGolinskiiAngularUpperBound s P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (θ : ℝ), θ ∈ Ioo (-Real.pi) Real.pi →
      ‖(P j).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ *
        ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ s ≤ C := by
  obtain ⟨C, hC, hbound⟩ := hG
  refine ⟨C, hC, fun j θ hθ => ?_⟩
  let w : ℝ := ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖
  let a : ℝ := 1 / ((j + 2 : ℕ) : ℝ)
  have hw : 0 ≤ w := norm_nonneg _
  have ha : 0 < a := by dsimp [a]; positivity
  have hwa : 0 < w + a := by positivity
  calc
    _ ≤ C * (w + a) ^ (-s) * w ^ s :=
      mul_le_mul_of_nonneg_right (hbound j θ hθ) (Real.rpow_nonneg hw _)
    _ ≤ C * (w + a) ^ (-s) * (w + a) ^ s :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw (by linarith) hs) (by positivity)
    _ = C := by
      rw [mul_assoc, ← Real.rpow_add hwa, neg_add_cancel, Real.rpow_zero, mul_one]

/-- There is an actual orthonormal angular sequence satisfying Qiu (54)
for every nonnegative real Hua–Pickrell parameter. -/
theorem exists_huaPickrellAngularSequence_weighted_bound (s : ℝ) (hs : 0 ≤ s) :
    ∃ P : ℕ → ℂ[X], ISDE.HuaPickrellAngularOrthonormalSequence s P ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (θ : ℝ), θ ∈ Ioo (-Real.pi) Real.pi →
        ‖(P j).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ *
          ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ s ≤ C := by
  obtain ⟨P, hP, hG⟩ := ISDE.huaPickrellGolinskiiAngularInput s (by linarith)
  exact ⟨P, hP, huaPickrell_weightedAngularPolynomial_bound s hs P hG⟩


/-- The actual rank-one perturbation kernel in Qiu (59). -/
def huaPickrellRankOneKernel (s x y : ℝ) : ℝ :=
  (s + 1 / 2) * huaPickrellShiftVector s x * huaPickrellShiftVector s y

/-- The rank-one perturbation has an absolutely integrable composition. -/
theorem integrable_huaPickrellRankOneKernel_comp (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (x y : ℝ) : Integrable (fun z => huaPickrellRankOneKernel s x z *
      huaPickrellRankOneKernel s z y) := by
  convert (integrable_huaPickrellShiftVector_sq s hs).const_mul
    ((s + 1 / 2) ^ 2 * huaPickrellShiftVector s x * huaPickrellShiftVector s y) using 1
  funext z
  unfold huaPickrellRankOneKernel
  ring

/-- The concrete rank-one term in the full-range parameter shift
reproduces itself; no infinite Hua–Pickrell projection is assumed here. -/
theorem integral_huaPickrellRankOneKernel_comp (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (x y : ℝ) : (∫ z, huaPickrellRankOneKernel s x z * huaPickrellRankOneKernel s z y) =
      huaPickrellRankOneKernel s x y := by
  have he (z : ℝ) : huaPickrellRankOneKernel s x z * huaPickrellRankOneKernel s z y =
      ((s + 1 / 2) ^ 2 * huaPickrellShiftVector s x * huaPickrellShiftVector s y) *
        huaPickrellShiftVector s z ^ 2 := by unfold huaPickrellRankOneKernel; ring
  simp_rw [he]
  rw [integral_const_mul, integral_huaPickrellShiftVector_sq s hs]
  unfold huaPickrellRankOneKernel
  have ha : s + 1 / 2 ≠ 0 := by linarith
  field_simp [ha]

/-- The rank-one perturbation kernel is exactly the outer product of
its unit-norm real Bessel vector. -/
theorem huaPickrellRankOneKernel_eq_normalized (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (x y : ℝ) : huaPickrellRankOneKernel s x y =
      (Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x) *
        (Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s y) := by
  have ha : 0 ≤ s + 1 / 2 := by linarith
  unfold huaPickrellRankOneKernel
  calc
    _ = Real.sqrt (s + 1 / 2) ^ 2 * huaPickrellShiftVector s x * huaPickrellShiftVector s y := by
      rw [Real.sq_sqrt ha]
    _ = _ := by ring

end
end JointMoments
