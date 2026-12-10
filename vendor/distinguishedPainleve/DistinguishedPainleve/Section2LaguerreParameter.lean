import DistinguishedPainleve.Section2
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MellinTransform

/-! Parameter analyticity of the deformed Laguerre moments in equation (50)
of arXiv:2009.04760v3. -/

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace DistinguishedPainleve

noncomputable section

private def laguerreParameterWeight (tilt t x : ℝ) : ℂ :=
  ((x + t) ^ tilt * Real.exp (-x) : ℝ)

private def laguerreComplexMomentIntegrand (k : ℕ) (tilt t : ℝ) (α : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (α + (k : ℂ)) * laguerreParameterWeight tilt t x

/-- Moment `q_k` of (50), using the actual Euler integral on the positive real axis. -/
def laguerreComplexMoment (k : ℕ) (tilt t : ℝ) (α : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), laguerreComplexMomentIntegrand k tilt t α x

private theorem continuousAt_laguerreParameterWeight (tilt t x : ℝ) (hx : 0 < x + t) :
    ContinuousAt (laguerreParameterWeight tilt t) x := by
  have h : ContinuousAt (fun y : ℝ => y + t) x := by fun_prop
  exact Complex.continuous_ofReal.continuousAt.comp'
    ((h.rpow_const (Or.inl hx.ne')).mul (by fun_prop))

private theorem locallyIntegrableOn_laguerreParameterWeight (tilt : ℝ) {t : ℝ} (ht : 0 < t) :
    LocallyIntegrableOn (laguerreParameterWeight tilt t) (Ioi 0) :=
  (continuousOn_of_forall_continuousAt fun x hx =>
    continuousAt_laguerreParameterWeight tilt t x (add_pos hx ht)).locallyIntegrableOn measurableSet_Ioi

private theorem isBigO_laguerreParameterWeight_atTop (tilt t : ℝ) :
    laguerreParameterWeight tilt t =O[atTop] fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x) := by
  have hShift : Tendsto (fun x : ℝ => x + t) atTop atTop :=
    tendsto_atTop_add_const_right atTop t tendsto_id
  have hPow : (fun x : ℝ => (x + t) ^ tilt) =O[atTop]
      fun x : ℝ => Real.exp ((1 / 2 : ℝ) * (x + t)) :=
    ((isLittleO_rpow_exp_pos_mul_atTop tilt (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      hShift).isBigO
  have hExp : (fun x : ℝ => Real.exp ((1 / 2 : ℝ) * (x + t)) * Real.exp (-x)) =O[atTop]
      fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x) := by
    apply IsBigO.of_bound (Real.exp (t / 2))
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_nonneg _),
      ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hReal := (hPow.mul (isBigO_refl (fun x : ℝ => Real.exp (-x)) atTop)).trans hExp
  rw [← isBigO_norm_left]
  simpa only [laguerreParameterWeight, Complex.norm_real] using hReal.norm_left

private theorem isBigO_laguerreParameterWeight_zero (tilt : ℝ) {t : ℝ} (ht : 0 < t) :
    laguerreParameterWeight tilt t =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x ^ (-(0 : ℝ)) := by
  have h := continuousAt_laguerreParameterWeight tilt t 0 (by simpa using ht)
  simpa only [neg_zero, Real.rpow_zero] using
    isBigO_const_of_tendsto (h.continuousWithinAt (s := Ioi 0).tendsto) (one_ne_zero : (1 : ℝ) ≠ 0)

private theorem laguerreComplexMoment_eq_mellin (k : ℕ) (tilt t : ℝ) (α : ℂ) :
    laguerreComplexMoment k tilt t α = mellin (laguerreParameterWeight tilt t) (α + (k : ℂ) + 1) := by
  simp only [laguerreComplexMoment, laguerreComplexMomentIntegrand, mellin,
    add_sub_cancel_right, smul_eq_mul]

private theorem laguerreComplexMoment_mellin_re_pos (k : ℕ) {α : ℂ} (hα : -1 < α.re) :
    0 < (α + (k : ℂ) + 1).re := by
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem integrableOn_laguerreComplexMomentIntegrand (k : ℕ) (tilt : ℝ) {t : ℝ}
    (ht : 0 < t) {α : ℂ} (hα : -1 < α.re) :
    IntegrableOn (laguerreComplexMomentIntegrand k tilt t α) (Ioi 0) := by
  have h := mellinConvergent_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 1 / 2)
    (locallyIntegrableOn_laguerreParameterWeight tilt ht) (isBigO_laguerreParameterWeight_atTop tilt t)
    (isBigO_laguerreParameterWeight_zero tilt ht) (laguerreComplexMoment_mellin_re_pos k hα)
  change IntegrableOn (fun x : ℝ => (x : ℂ) ^ (α + (k : ℂ)) *
    laguerreParameterWeight tilt t x) (Ioi 0)
  simpa only [MellinConvergent, add_sub_cancel_right, smul_eq_mul] using h

/-- The Mellin argument in (50) for the full half-plane `Re α > -1`. -/
theorem analyticOnNhd_laguerreComplexMoment (k : ℕ) (tilt : ℝ) {t : ℝ} (ht : 0 < t) :
    AnalyticOnNhd ℂ (laguerreComplexMoment k tilt t) {α : ℂ | -1 < α.re} := by
  apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt (-1))
  intro α hα
  have h := mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 1 / 2)
    (locallyIntegrableOn_laguerreParameterWeight tilt ht) (isBigO_laguerreParameterWeight_atTop tilt t)
    (isBigO_laguerreParameterWeight_zero tilt ht) (laguerreComplexMoment_mellin_re_pos k hα)
  have hComp := h.comp α (show DifferentiableAt ℂ (fun z : ℂ => z + (k : ℂ) + 1) α by fun_prop)
  rw [show laguerreComplexMoment k tilt t = _ from funext (laguerreComplexMoment_eq_mellin k tilt t)]
  exact hComp.differentiableWithinAt


 
theorem laguerreComplexMoment_ofReal (k : ℕ) (tilt t α : ℝ) :
    laguerreComplexMoment k tilt t (α : ℂ) =
      ((∫ x in Ioi (0 : ℝ), x ^ k * (x + t) ^ tilt * x ^ α * Real.exp (-x) : ℝ) : ℂ) := by
  calc
    _ = ∫ x in Ioi (0 : ℝ), ((x ^ k * (x + t) ^ tilt * x ^ α * Real.exp (-x) : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 0 < x := hx
      unfold laguerreComplexMomentIntegrand laguerreParameterWeight
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_cpow hx'.le,
        Real.rpow_add hx', Real.rpow_natCast]
      push_cast
      ring
    _ = _ := integral_complex_ofReal

private theorem laguerreComplexMomentIntegrand_measurable (k : ℕ) (tilt t : ℝ) (α : ℂ) :
    Measurable (laguerreComplexMomentIntegrand k tilt t α) := by
  unfold laguerreComplexMomentIntegrand laguerreParameterWeight
  fun_prop

private theorem norm_laguerreComplexMomentIntegrand (k : ℕ) (tilt t : ℝ) (α : ℂ) (x : ℝ)
    (hx : 0 ≤ x + t) :
    ‖laguerreComplexMomentIntegrand k tilt t α x‖ =
      ‖(x : ℂ) ^ (α + (k : ℂ))‖ * ((x + t) ^ tilt * Real.exp (-x)) := by
  unfold laguerreComplexMomentIntegrand laguerreParameterWeight
  rw [norm_mul, Complex.norm_of_nonneg (by positivity)]

private theorem laguerreComplexMomentIntegrand_hasDerivAt_shift
    (k : ℕ) (tilt : ℝ) (α : ℂ) {x t : ℝ} (hx : 0 < x + t) :
    HasDerivAt (fun u : ℝ => laguerreComplexMomentIntegrand k tilt u α x)
      ((tilt : ℂ) * laguerreComplexMomentIntegrand k (tilt - 1) t α x) t := by
  have h := ((hasDerivAt_id t).const_add x).rpow_const (p := tilt) (Or.inl hx.ne')
  have hC : HasDerivAt (fun u : ℝ => (((x + u) ^ tilt : ℝ) : ℂ))
      (↑(tilt * (x + t) ^ (tilt - 1)) : ℂ) t := by
    simpa only [id_eq, mul_one, one_mul] using h.ofReal_comp
  have hInt := (hC.mul_const (Real.exp (-x) : ℂ)).const_mul ((x : ℂ) ^ (α + (k : ℂ)))
  convert hInt using 1
  · funext u
    simp only [laguerreComplexMomentIntegrand, laguerreParameterWeight, Complex.ofReal_mul]
  · simp only [laguerreComplexMomentIntegrand, laguerreParameterWeight, Complex.ofReal_mul]
    ring

/-- Differentiate the moment in its positive real deformation parameter. The
same Euler integral appears with tilt decreased by one. -/
theorem hasDerivAt_laguerreComplexMoment_shift (k : ℕ) (tilt : ℝ) {α : ℂ} (hα : -1 < α.re)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => laguerreComplexMoment k tilt u α)
      ((tilt : ℂ) * laguerreComplexMoment k (tilt - 1) t α) t := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let W := Ioo (t / 2) (t + 1)
  have htW : W ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (lt_add_one _)
  have hxPos : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  let q := if 0 ≤ tilt - 1 then t + 1 else t / 2
  have hq : 0 < q := by dsimp only [q]; split_ifs <;> linarith
  let D (u x : ℝ) := (tilt : ℂ) * laguerreComplexMomentIntegrand k (tilt - 1) u α x
  let b (x : ℝ) := ‖(tilt : ℂ)‖ * ‖laguerreComplexMomentIntegrand k (tilt - 1) q α x‖
  have hb : Integrable b μ :=
    (integrableOn_laguerreComplexMomentIntegrand k (tilt - 1) hq hα).norm.const_mul _
  have hbound : ∀ᵐ x ∂μ, ∀ u ∈ W, ‖D u x‖ ≤ b x := by
    filter_upwards [hxPos] with x hx u hu
    have hx' : 0 < x := hx
    have hhalf : 0 < t / 2 := by positivity
    have hu' : 0 < u := hhalf.trans hu.1
    have hPower : (x + u) ^ (tilt - 1) ≤ (x + q) ^ (tilt - 1) := by
      dsimp only [q]
      split_ifs with hp
      · exact Real.rpow_le_rpow (by positivity) (by linarith [hu.2]) hp
      · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hu.1]) (le_of_not_ge hp)
    change ‖(tilt : ℂ) * laguerreComplexMomentIntegrand k (tilt - 1) u α x‖ ≤ _
    rw [norm_mul]
    dsimp only [b]
    rw [norm_laguerreComplexMomentIntegrand _ _ _ _ _ (by positivity),
      norm_laguerreComplexMomentIntegrand _ _ _ _ _ (by positivity)]
    gcongr
  have hD_meas : AEStronglyMeasurable (D t) μ := by
    apply Measurable.aestronglyMeasurable
    exact measurable_const.mul (laguerreComplexMomentIntegrand_measurable k (tilt - 1) t α)
  have hDeriv : ∀ᵐ x ∂μ, ∀ u ∈ W,
      HasDerivAt (fun v : ℝ => laguerreComplexMomentIntegrand k tilt v α x) (D u x) u := by
    filter_upwards [hxPos] with x hx u hu
    have hx' : 0 < x := hx
    have hu' : 0 < u := by linarith [hu.1]
    exact laguerreComplexMomentIntegrand_hasDerivAt_shift k tilt α (add_pos hx' hu')
  obtain ⟨_, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le htW
    (Eventually.of_forall fun u =>
      Measurable.aestronglyMeasurable (laguerreComplexMomentIntegrand_measurable k tilt u α))
    (integrableOn_laguerreComplexMomentIntegrand k tilt ht hα) hD_meas hbound hb hDeriv
  simpa only [D, integral_const_mul, laguerreComplexMoment] using h

/-- Iteration of the shift derivative, including the first three derivatives
needed to clear denominators in the sigma equation. -/
theorem iteratedDeriv_laguerreComplexMoment_shift (p k : ℕ) (tilt : ℝ) {α : ℂ} (hα : -1 < α.re)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv p (fun u : ℝ => laguerreComplexMoment k tilt u α) t =
      ((∏ j ∈ Finset.range p, (tilt - (j : ℝ)) : ℝ) : ℂ) *
        laguerreComplexMoment k (tilt - (p : ℝ)) t α := by
  induction p generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ p ih =>
    let c : ℂ := ((∏ j ∈ Finset.range p, (tilt - (j : ℝ)) : ℝ) : ℂ)
    have hnear : (fun u : ℝ => iteratedDeriv p (fun v : ℝ => laguerreComplexMoment k tilt v α) u)
        =ᶠ[𝓝 t] fun u => c * laguerreComplexMoment k (tilt - (p : ℝ)) u α := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact ih hu
    rw [iteratedDeriv_succ, hnear.deriv_eq]
    rw [((hasDerivAt_laguerreComplexMoment_shift k (tilt - (p : ℝ)) hα ht).const_mul c).deriv,
      Finset.prod_range_succ, Complex.ofReal_mul]
    have hTilt : tilt - (p : ℝ) - 1 = tilt - ((p + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hTilt]
    simp only [c, mul_assoc]

/-- Every positive-shift derivative of a moment is holomorphic in `α` on the
half-plane used to extend Proposition 2.3. -/
theorem analyticOnNhd_iteratedDeriv_laguerreComplexMoment_shift (p k : ℕ) (tilt : ℝ)
    {t : ℝ} (ht : 0 < t) :
    AnalyticOnNhd ℂ (fun α : ℂ => iteratedDeriv p (fun u : ℝ => laguerreComplexMoment k tilt u α) t)
      {α : ℂ | -1 < α.re} := by
  let c : ℂ := ((∏ j ∈ Finset.range p, (tilt - (j : ℝ)) : ℝ) : ℂ)
  have hc : AnalyticOnNhd ℂ (fun _ : ℂ => c) {α : ℂ | -1 < α.re} := analyticOnNhd_const
  refine AnalyticOnNhd.congr (Complex.isOpen_re_gt (-1))
    (hc.mul (analyticOnNhd_laguerreComplexMoment k (tilt - (p : ℝ)) ht)) ?_
  intro α hα
  exact (iteratedDeriv_laguerreComplexMoment_shift p k tilt hα ht).symm

private theorem contDiffOn_laguerreComplexMoment_shift (k : ℕ) (tilt : ℝ)
    {α : ℂ} (hα : -1 < α.re) :
    ContDiffOn ℝ ∞ (fun u : ℝ => laguerreComplexMoment k tilt u α) (Ioi 0) := by
  apply contDiffOn_of_differentiableOn_deriv
  intro p _ t ht
  let c : ℂ := ((∏ j ∈ Finset.range p, (tilt - (j : ℝ)) : ℝ) : ℂ)
  have ht' : 0 < t := ht
  have h := (hasDerivAt_laguerreComplexMoment_shift k (tilt - (p : ℝ)) hα ht').const_mul c
  refine (h.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [Ioi_mem_nhds ht'] with u hu
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hu]
  exact iteratedDeriv_laguerreComplexMoment_shift p k tilt hα hu

private theorem analyticOnNhd_iteratedDeriv_shift_mul
    {f g : ℝ → ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) {t : ℝ} (p : ℕ)
    (hfs : ∀ α ∈ S, ContDiffAt ℝ ∞ (fun u : ℝ => f u α) t)
    (hgs : ∀ α ∈ S, ContDiffAt ℝ ∞ (fun u : ℝ => g u α) t)
    (hf : ∀ q : ℕ, AnalyticOnNhd ℂ (fun α => iteratedDeriv q (fun u : ℝ => f u α) t) S)
    (hg : ∀ q : ℕ, AnalyticOnNhd ℂ (fun α => iteratedDeriv q (fun u : ℝ => g u α) t) S) :
    AnalyticOnNhd ℂ (fun α => iteratedDeriv p (fun u : ℝ => f u α * g u α) t) S := by
  have hA (j : ℕ) : AnalyticOnNhd ℂ (fun α => (p.choose j : ℂ) *
      iteratedDeriv j (fun u : ℝ => f u α) t * iteratedDeriv (p - j) (fun u : ℝ => g u α) t) S :=
    (analyticOnNhd_const.mul (hf j)).mul (hg (p - j))
  refine ((Finset.range (p + 1)).analyticOnNhd_fun_sum (fun j _ => hA j)).congr hS ?_
  intro α hα
  exact (iteratedDeriv_fun_mul ((hfs α hα).of_le (by simp))
    ((hgs α hα).of_le (by simp))).symm

private theorem analyticOnNhd_iteratedDeriv_shift_prod {ι : Type*}
    {f : ι → ℝ → ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) {t : ℝ} (J : Finset ι)
    (hfs : ∀ j ∈ J, ∀ α ∈ S, ContDiffAt ℝ ∞ (fun u : ℝ => f j u α) t)
    (hf : ∀ j ∈ J, ∀ p : ℕ, AnalyticOnNhd ℂ
      (fun α => iteratedDeriv p (fun u : ℝ => f j u α) t) S) (p : ℕ) :
    AnalyticOnNhd ℂ (fun α => iteratedDeriv p (fun u : ℝ => ∏ j ∈ J, f j u α) t) S := by
  classical
  induction J using Finset.induction_on generalizing p with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticOnNhd_const
  | insert j J hj ih =>
    simp only [Finset.prod_insert hj]
    have hfsJ (i : ι) (hi : i ∈ J) := hfs i (Finset.mem_insert_of_mem hi)
    have hfJ (i : ι) (hi : i ∈ J) := hf i (Finset.mem_insert_of_mem hi)
    exact analyticOnNhd_iteratedDeriv_shift_mul hS p (hfs j (Finset.mem_insert_self j J))
      (fun α hα => contDiffAt_prod (fun i hi => hfsJ i hi α hα))
      (hf j (Finset.mem_insert_self j J)) (ih hfsJ hfJ)

/-- The determinant in (48) with the exponent allowed to be complex as in (50). -/
def deformedLaguerreComplexHankel (N : ℕ) (tilt t : ℝ) (α : ℂ) : ℂ :=
  (Matrix.of (fun i j : Fin N => laguerreComplexMoment (i.val + j.val) tilt t α)).det

theorem deformedLaguerreComplexHankel_ofReal (N : ℕ) (α tilt t : ℝ) :
    deformedLaguerreComplexHankel N tilt t (α : ℂ) = (deformedLaguerreHankel N α tilt t : ℂ) := by
  unfold deformedLaguerreComplexHankel deformedLaguerreHankel
  simp_rw [laguerreComplexMoment_ofReal]
  exact (Complex.ofRealHom.map_det _).symm

/-- Each shift derivative of the determinant is holomorphic in the exponent.
Use the Leibniz expansion and differentiate its finite sums and products. -/
theorem analyticOnNhd_iteratedDeriv_deformedLaguerreComplexHankel (p N : ℕ) (tilt : ℝ)
    {t : ℝ} (ht : 0 < t) :
    AnalyticOnNhd ℂ
      (fun α : ℂ => iteratedDeriv p (fun u : ℝ => deformedLaguerreComplexHankel N tilt u α) t)
      {α : ℂ | -1 < α.re} := by
  let S := {α : ℂ | -1 < α.re}
  let F (σ : Equiv.Perm (Fin N)) (u : ℝ) (α : ℂ) :=
    (((Equiv.Perm.sign σ : ℤ) : ℂ)) *
      ∏ i : Fin N, laguerreComplexMoment ((σ i).val + i.val) tilt u α
  have hSmooth (σ : Equiv.Perm (Fin N)) (α : ℂ) (hα : α ∈ S) :
      ContDiffAt ℝ ∞ (fun u : ℝ => F σ u α) t := by
    refine contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
    exact (contDiffOn_laguerreComplexMoment_shift ((σ i).val + i.val) tilt hα).contDiffAt
      (Ioi_mem_nhds ht)
  have hTerm (σ : Equiv.Perm (Fin N)) : AnalyticOnNhd ℂ
      (fun α : ℂ => iteratedDeriv p (fun u : ℝ => F σ u α) t) S := by
    have hprod := analyticOnNhd_iteratedDeriv_shift_prod (Complex.isOpen_re_gt (-1))
      (f := fun i u α => laguerreComplexMoment ((σ i).val + i.val) tilt u α) (t := t) Finset.univ
      (fun i _ _ hα => (contDiffOn_laguerreComplexMoment_shift ((σ i).val + i.val) tilt hα).contDiffAt
        (Ioi_mem_nhds ht))
      (fun i _ q => analyticOnNhd_iteratedDeriv_laguerreComplexMoment_shift q ((σ i).val + i.val) tilt ht)
      p
    have hc : AnalyticOnNhd ℂ (fun _ : ℂ => (((Equiv.Perm.sign σ : ℤ) : ℂ))) S := analyticOnNhd_const
    simpa only [F, iteratedDeriv_const_mul_field] using hc.mul hprod
  refine (Finset.univ.analyticOnNhd_fun_sum (fun σ _ => hTerm σ)).congr (Complex.isOpen_re_gt (-1)) ?_
  intro α hα
  change (∑ σ : Equiv.Perm (Fin N), iteratedDeriv p (fun u : ℝ => F σ u α) t) =
    iteratedDeriv p (fun u : ℝ => deformedLaguerreComplexHankel N tilt u α) t
  rw [show (fun u : ℝ => deformedLaguerreComplexHankel N tilt u α) =
    (fun u : ℝ => ∑ σ : Equiv.Perm (Fin N), F σ u α) from by
      funext u
      simp only [deformedLaguerreComplexHankel, Matrix.det_apply', Matrix.of_apply, F]]
  exact (iteratedDeriv_fun_sum (fun σ _ => (hSmooth σ α hα).of_le (by simp))).symm

theorem contDiffOn_deformedLaguerreComplexHankel_shift (N : ℕ) (tilt : ℝ)
    {α : ℂ} (hα : -1 < α.re) :
    ContDiffOn ℝ ∞ (fun t : ℝ => deformedLaguerreComplexHankel N tilt t α) (Ioi 0) := by
  unfold deformedLaguerreComplexHankel
  simp only [Matrix.det_apply', Matrix.of_apply]
  apply ContDiffOn.sum
  intro σ _
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ =>
    contDiffOn_laguerreComplexMoment_shift ((σ i).val + i.val) tilt hα)

theorem contDiffOn_deformedLaguerreHankel_shift (N : ℕ) (α tilt : ℝ) (hα : -1 < α) :
    ContDiffOn ℝ ∞ (deformedLaguerreHankel N α tilt) (Ioi 0) := by
  have h := contDiffOn_deformedLaguerreComplexHankel_shift N tilt
    (α := α) (by simpa only [Complex.ofReal_re] using hα)
  have hEq : deformedLaguerreHankel N α tilt = fun t => (deformedLaguerreComplexHankel N tilt t (α : ℂ)).re :=
    funext fun t => by rw [deformedLaguerreComplexHankel_ofReal, Complex.ofReal_re]
  rw [hEq]
  exact Complex.reCLM.contDiff.comp_contDiffOn h

theorem differentiableAt_iteratedDeriv_of_contDiffOn_Ioi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (p : ℕ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (iteratedDeriv p f) t := by
  have hDiff := hf.differentiableOn_iteratedDerivWithin (m := p)
    (by exact_mod_cast WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top p)) isOpen_Ioi.uniqueDiffOn
  have h := hDiff.differentiableAt (Ioi_mem_nhds ht)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hu).symm

/-- Real restriction commutes with the positive-shift determinant derivatives. -/
theorem iteratedDeriv_deformedLaguerreComplexHankel_ofReal (p N : ℕ) (α tilt : ℝ) (hα : -1 < α)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv p (fun u : ℝ => deformedLaguerreComplexHankel N tilt u (α : ℂ)) t =
      ((iteratedDeriv p (deformedLaguerreHankel N α tilt) t : ℝ) : ℂ) := by
  induction p generalizing t with
  | zero => simpa only [iteratedDeriv_zero] using deformedLaguerreComplexHankel_ofReal N α tilt t
  | succ p ih =>
    have hEq : iteratedDeriv p (fun u : ℝ => deformedLaguerreComplexHankel N tilt u (α : ℂ))
        =ᶠ[𝓝 t] (fun u : ℝ => ((iteratedDeriv p (deformedLaguerreHankel N α tilt) u : ℝ) : ℂ)) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact ih hu
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hEq.deriv_eq]
    exact (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi
      (contDiffOn_deformedLaguerreHankel_shift N α tilt hα) p ht).hasDerivAt.ofReal_comp.deriv

end

end DistinguishedPainleve
