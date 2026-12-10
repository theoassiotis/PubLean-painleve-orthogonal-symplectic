module

public import SineBetaBKT.FangSelbergTrace
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! One-coordinate analytic flux lemmas for the singular Selberg density. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Fang
open Selberg

/-- FTC with finitely many interior collision points. Continuity makes the
boundary terms at those points cancel. -/
theorem integral_eq_sub_of_hasDerivAt_off_finset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ℝ) {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt f (f' t) t)
    (hi : IntervalIntegrable f' volume a b) :
    (∫ t in a..b, f' t) = f b - f a := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
        (fun t ht => hd t ht (by simp)) hi
  | @insert c s hcs ih =>
      by_cases hcI : c ∈ Ioo a b
      · have hac : a ≤ c := hcI.1.le
        have hcb : c ≤ b := hcI.2.le
        have hi₁ : IntervalIntegrable f' volume a c :=
          hi.mono_set (by simpa [uIcc_of_le hab, uIcc_of_le hac] using
            (Icc_subset_Icc le_rfl hcb))
        have hi₂ : IntervalIntegrable f' volume c b :=
          hi.mono_set (by simpa [uIcc_of_le hab, uIcc_of_le hcb] using
            (Icc_subset_Icc hac le_rfl))
        have h₁ := ih hac (hc.mono (Icc_subset_Icc le_rfl hcb))
          (fun t ht hs => hd t ⟨ht.1, ht.2.trans hcI.2⟩
            (by simp only [Finset.mem_insert, not_or]; exact ⟨ne_of_lt ht.2, hs⟩)) hi₁
        have h₂ := ih hcb (hc.mono (Icc_subset_Icc hac le_rfl))
          (fun t ht hs => hd t ⟨hcI.1.trans ht.1, ht.2⟩
            (by simp only [Finset.mem_insert, not_or]; exact ⟨ne_of_gt ht.1, hs⟩)) hi₂
        rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, h₁, h₂]
        abel
      · apply ih hab hc _ hi
        intro t ht hs
        apply hd t ht
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hcI (h ▸ ht), hs⟩

/-- A totalized derivative kernel for a positive collision power. -/
def collisionPowerDeriv (q c t : ℝ) : ℝ :=
  if t < c then -q * (c-t) ^ (q-1) else q * (t-c) ^ (q-1)

lemma hasDerivAt_collisionPower {q c t : ℝ} (ht : t ≠ c) :
    HasDerivAt (fun y : ℝ => |y-c| ^ q) (collisionPowerDeriv q c t) t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hd := (((hasDerivAt_const t c).sub (hasDerivAt_id t)).rpow_const
      (p := q) (Or.inl (sub_pos.mpr hlt).ne'))
    have he : (fun y : ℝ => |y-c| ^ q) =ᶠ[𝓝 t] (fun y => (c-y)^q) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      rw [abs_of_neg (sub_neg.mpr hy), neg_sub]
    convert hd.congr_of_eventuallyEq he using 1
    simp [collisionPowerDeriv, hlt]
  · have hd := (((hasDerivAt_id t).sub_const c).rpow_const
      (p := q) (Or.inl (sub_pos.mpr hgt).ne'))
    have he : (fun y : ℝ => |y-c| ^ q) =ᶠ[𝓝 t] (fun y => (y-c)^q) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      rw [abs_of_pos (sub_pos.mpr hy)]
    convert hd.congr_of_eventuallyEq he using 1
    simp [collisionPowerDeriv, not_lt.mpr hgt.le]

/-- Each collision singularity has exponent greater than `-1`. -/
lemma intervalIntegrable_collisionPowerDeriv {q c : ℝ} (hq : 0 < q)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (collisionPowerDeriv q c) volume 0 1 := by
  have hp : -1 < q-1 := by linarith
  have hl₀ := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hp).comp_sub_left c).symm
  have hl₁ : IntervalIntegrable (fun t : ℝ => (c-t)^(q-1)) volume 0 c := by
    simpa using hl₀
  have hl : IntervalIntegrable (collisionPowerDeriv q c) volume 0 c := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.1).mpr
    have hli : IntegrableOn (fun t : ℝ => -q*(c-t)^(q-1)) (Ioo 0 c) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hc.1).mp hl₁).const_mul (-q)
    apply hli.congr_fun _ measurableSet_Ioo
    intro t ht
    simp [collisionPowerDeriv, ht.2]
  have hr₀ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1-c) hp).comp_sub_right c
  have hr₁ : IntervalIntegrable (fun t : ℝ => (t-c)^(q-1)) volume c 1 := by
    simpa using hr₀
  have hr : IntervalIntegrable (collisionPowerDeriv q c) volume c 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.2).mpr
    have hri : IntegrableOn (fun t : ℝ => q*(t-c)^(q-1)) (Ioo c 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hc.2).mp hr₁).const_mul q
    apply hri.congr_fun _ measurableSet_Ioo
    intro t ht
    simp [collisionPowerDeriv, not_lt.mpr ht.1.le]
  exact hl.trans hr

/-- The regularized one-coordinate weight: multiplication by `t(1-t)`
raises the endpoint exponent from `1/m-1` to `1/m`. -/
def coordinateFluxCore {ι : Type*} (s : Finset ι) (m : ℕ) (v : ι → ℝ) (t : ℝ) : ℝ :=
  (t*(1-t)) ^ (1/(m : ℝ)) * ∏ j ∈ s, |t-v j| ^ differenceExponent m

def coordinateFluxCoreDeriv {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ℕ) (v : ι → ℝ) (t : ℝ) : ℝ :=
  ((1/(m : ℝ))*(1-2*t)*betaFactor m t) *
    (∏ j ∈ s, |t-v j| ^ differenceExponent m) +
  (t*(1-t)) ^ (1/(m : ℝ)) *
    ∑ j ∈ s, (∏ k ∈ s.erase j, |t-v k| ^ differenceExponent m) *
      collisionPowerDeriv (differenceExponent m) (v j) t

lemma continuousOn_coordinateFluxCore {ι : Type*} (s : Finset ι) {m : ℕ}
    (hm : 0 < m) (v : ι → ℝ) :
    ContinuousOn (coordinateFluxCore s m v) (Icc (0 : ℝ) 1) := by
  have hp : 0 ≤ 1/(m : ℝ) := by positivity
  have hq : 0 ≤ differenceExponent m := by unfold differenceExponent; positivity
  apply ContinuousOn.mul
  · exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).rpow_const
      (fun _ _ => Or.inr hp)
  · apply continuousOn_finsetProd
    intro j _
    exact ((continuous_id.sub continuous_const).abs.rpow_const
      (fun _ => Or.inr hq)).continuousOn

lemma hasDerivAt_coordinateFluxCore {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ℕ) (v : ι → ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hcol : ∀ j ∈ s, t ≠ v j) :
    HasDerivAt (coordinateFluxCore s m v) (coordinateFluxCoreDeriv s m v t) t := by
  have hB := ((hasDerivAt_id t).mul ((hasDerivAt_const t 1).sub (hasDerivAt_id t))).rpow_const
    (p := 1/(m : ℝ)) (Or.inl (mul_pos ht.1 (sub_pos.mpr ht.2)).ne')
  have hV := HasDerivAt.fun_finsetProd
    (fun j hj => hasDerivAt_collisionPower (q := differenceExponent m) (hcol j hj))
  convert hB.mul hV using 1
  · rfl
  · dsimp [coordinateFluxCoreDeriv, betaFactor, betaExponent]
    simp only [one_mul]
    ring

lemma continuous_collisionProduct {ι : Type*} (s : Finset ι) (m : ℕ) (v : ι → ℝ) :
    Continuous (fun t : ℝ => ∏ j ∈ s, |t-v j| ^ differenceExponent m) := by
  have hq : 0 ≤ differenceExponent m := by unfold differenceExponent; positivity
  apply continuous_finsetProd
  intro j _
  exact (continuous_id.sub continuous_const).abs.rpow_const (fun _ => Or.inr hq)

/-- The actual flux derivative is integrable, including all its endpoint and
collision singularities. The proof uses Beta integrability and the positive
collision exponent, with continuous factors on the compact interval. -/
lemma intervalIntegrable_coordinateFluxCoreDeriv {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {m : ℕ} (hm : 0 < m) (v : ι → ℝ)
    (hv : ∀ j ∈ s, v j ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (coordinateFluxCoreDeriv s m v) volume 0 1 := by
  have hB : ContinuousOn (fun t : ℝ => (t*(1-t))^(1/(m : ℝ))) (Icc 0 1) :=
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).rpow_const
      (fun _ _ => Or.inr (by positivity))
  have hbeta : IntervalIntegrable (betaFactor m) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (integrableOn_betaFactor hm)
  have hfirst : IntervalIntegrable (fun t : ℝ =>
      ((1/(m : ℝ))*(1-2*t)*betaFactor m t) *
        (∏ j ∈ s, |t-v j| ^ differenceExponent m)) volume 0 1 := by
    have hcoeff : Continuous (fun t : ℝ =>
        ((1/(m : ℝ))*(1-2*t)) * ∏ j ∈ s, |t-v j| ^ differenceExponent m) :=
      (by fun_prop : Continuous (fun t : ℝ => (1/(m : ℝ))*(1-2*t))).mul
        (continuous_collisionProduct s m v)
    have hh := hbeta.continuousOn_mul hcoeff.continuousOn
    convert hh using 1
    funext t
    ring
  have hsecond : IntervalIntegrable (fun t : ℝ =>
      (t*(1-t)) ^ (1/(m : ℝ)) *
        ∑ j ∈ s, (∏ k ∈ s.erase j, |t-v k| ^ differenceExponent m) *
          collisionPowerDeriv (differenceExponent m) (v j) t) volume 0 1 := by
    have hh : IntervalIntegrable (fun t : ℝ => ∑ j ∈ s,
        ((t*(1-t)) ^ (1/(m : ℝ)) *
          (∏ k ∈ s.erase j, |t-v k| ^ differenceExponent m)) *
          collisionPowerDeriv (differenceExponent m) (v j) t) volume 0 1 := by
      have hh := IntervalIntegrable.sum s (fun j hj =>
        (intervalIntegrable_collisionPowerDeriv
          (q := differenceExponent m) (by unfold differenceExponent; positivity)
          (hv j hj)).continuousOn_mul
            (by simpa only [uIcc_of_le zero_le_one] using
              hB.mul (continuous_collisionProduct (s.erase j) m v).continuousOn))
      convert hh using 1
      ext t
      simp only [Finset.sum_apply, Pi.mul_apply]
    convert hh using 1
    funext t
    simp_rw [Finset.mul_sum, mul_assoc]
  exact hfirst.add hsecond

@[simp] lemma coordinateFluxCore_zero {ι : Type*} (s : Finset ι) {m : ℕ}
    (hm : 0 < m) (v : ι → ℝ) : coordinateFluxCore s m v 0 = 0 := by
  have hp : 1/(m : ℝ) ≠ 0 := by positivity
  simp only [coordinateFluxCore, zero_mul, Real.zero_rpow hp]

@[simp] lemma coordinateFluxCore_one {ι : Type*} (s : Finset ι) {m : ℕ}
    (hm : 0 < m) (v : ι → ℝ) : coordinateFluxCore s m v 1 = 0 := by
  have hp : 1/(m : ℝ) ≠ 0 := by positivity
  simp only [coordinateFluxCore, sub_self, mul_zero, Real.zero_rpow hp, zero_mul]

/-- A fully justified scalar Selberg integration-by-parts identity. No
integration-by-parts or differential-equation conclusion is assumed. -/
theorem integral_coordinateFluxCoreDeriv_eq_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {m : ℕ} (hm : 0 < m) (v : ι → ℝ)
    (hv : ∀ j ∈ s, v j ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, coordinateFluxCoreDeriv s m v t) = 0 := by
  have hh := integral_eq_sub_of_hasDerivAt_off_finset (s.image v) zero_le_one
    (continuousOn_coordinateFluxCore s hm v)
    (fun t ht hn => hasDerivAt_coordinateFluxCore s m v ht
      (fun j hj h => hn (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)))
    (intervalIntegrable_coordinateFluxCoreDeriv s hm v hv)
  simpa only [coordinateFluxCore_one s hm v, coordinateFluxCore_zero s hm v, sub_self] using hh

def coordinatePhase {ι : Type*} (s : Finset ι) (m : ℕ) (v : ι → ℝ)
    (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I*z*((t + ∑ j ∈ s, v j - (m : ℝ) : ℝ) : ℂ))

def coordinateFlux {ι : Type*} (s : Finset ι) (m : ℕ) (v : ι → ℝ)
    (z : ℂ) (t : ℝ) : ℂ :=
  coordinatePhase s m v z t * (coordinateFluxCore s m v t : ℂ)

def coordinateFluxDeriv {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ℕ)
    (v : ι → ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (Complex.I*z)*coordinateFlux s m v z t +
    coordinatePhase s m v z t * (coordinateFluxCoreDeriv s m v t : ℂ)

@[fun_prop] lemma continuous_coordinatePhase {ι : Type*} (s : Finset ι) (m : ℕ)
    (v : ι → ℝ) (z : ℂ) : Continuous (coordinatePhase s m v z) := by
  unfold coordinatePhase
  fun_prop

lemma hasDerivAt_coordinatePhase {ι : Type*} (s : Finset ι) (m : ℕ)
    (v : ι → ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (coordinatePhase s m v z) ((Complex.I*z)*coordinatePhase s m v z t) t := by
  have hh := (((((hasDerivAt_id t).add_const (∑ j ∈ s, v j)).sub_const
    (m : ℝ)).ofReal_comp).const_mul (Complex.I*z)).cexp
  convert hh using 1
  · rfl
  · simp only [coordinatePhase, id, Complex.ofReal_one, mul_one]
    ring

lemma hasDerivAt_coordinateFlux {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ℕ) (v : ι → ℝ) (z : ℂ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hcol : ∀ j ∈ s, t ≠ v j) :
    HasDerivAt (coordinateFlux s m v z) (coordinateFluxDeriv s m v z t) t := by
  convert (hasDerivAt_coordinatePhase s m v z t).mul
    (hasDerivAt_coordinateFluxCore s m v ht hcol).ofReal_comp using 1
  · rfl
  · simp only [coordinateFluxDeriv, coordinateFlux]
    ring

lemma continuousOn_coordinateFlux {ι : Type*} (s : Finset ι) {m : ℕ}
    (hm : 0 < m) (v : ι → ℝ) (z : ℂ) :
    ContinuousOn (coordinateFlux s m v z) (Icc (0 : ℝ) 1) :=
  (continuous_coordinatePhase s m v z).continuousOn.mul
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_coordinateFluxCore s hm v))

lemma intervalIntegrable_coordinateFluxDeriv {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {m : ℕ} (hm : 0 < m) (v : ι → ℝ) (z : ℂ)
    (hv : ∀ j ∈ s, v j ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (coordinateFluxDeriv s m v z) volume 0 1 := by
  have hcore : IntervalIntegrable (fun t => (coordinateFluxCoreDeriv s m v t : ℂ)) volume 0 1 := by
    constructor
    · exact (intervalIntegrable_coordinateFluxCoreDeriv s hm v hv).1.ofReal
    · exact (intervalIntegrable_coordinateFluxCoreDeriv s hm v hv).2.ofReal
  have hflux : ContinuousOn (coordinateFlux s m v z) (uIcc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using continuousOn_coordinateFlux s hm v z
  exact (hflux.intervalIntegrable.const_mul _).add
    (hcore.continuousOn_mul (continuous_coordinatePhase s m v z).continuousOn)

/-- The complex oscillatory coordinate flux has zero integrated derivative.
The collision points are split by the finite-exception FTC, and the endpoint
fluxes vanish because `1/m > 0`. -/
theorem integral_coordinateFluxDeriv_eq_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {m : ℕ} (hm : 0 < m) (v : ι → ℝ) (z : ℂ)
    (hv : ∀ j ∈ s, v j ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, coordinateFluxDeriv s m v z t) = 0 := by
  have hh := integral_eq_sub_of_hasDerivAt_off_finset (s.image v) zero_le_one
    (continuousOn_coordinateFlux s hm v z)
    (fun t ht hn => hasDerivAt_coordinateFlux s m v z ht
      (fun j hj h => hn (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)))
    (intervalIntegrable_coordinateFluxDeriv s hm v z hv)
  simpa only [coordinateFlux, coordinateFluxCore_one s hm v, coordinateFluxCore_zero s hm v,
    Complex.ofReal_zero, mul_zero, sub_self] using hh

/-- Arbitrary factors independent of the integration coordinate, including
an omitted-coordinate elementary polynomial, can multiply the flux. -/
theorem integral_const_mul_coordinateFluxDeriv_eq_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {m : ℕ} (hm : 0 < m) (v : ι → ℝ) (z C : ℂ)
    (hv : ∀ j ∈ s, v j ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, C * coordinateFluxDeriv s m v z t) = 0 := by
  rw [intervalIntegral.integral_const_mul, integral_coordinateFluxDeriv_eq_zero s hm v z hv,
    mul_zero]

end SineBetaBKT.Fang
