module

public import SymplecticOrthogonal.Painleve
import SymplecticOrthogonal.BesselLaplaceRightDerivatives
import SymplecticOrthogonal.JacobiPowerSumAssembly
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.ExtendFrom

/-! One-dimensional Jacobi entry integrals in §4.2. -/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace SymplecticOrthogonal

noncomputable section

def jacobiReciprocalWeight (c b t x : ℝ) : ℝ :=
  x ^ c * (1 - x) ^ b * Real.exp (-t / x)

private theorem tendsto_rpow_mul_exp_neg_div (c t : ℝ) (ht : 0 < t) :
    Tendsto (fun x : ℝ => x ^ c * Real.exp (-t / x)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-c) t ht).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp [Real.inv_rpow hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]

/-- Reciprocal exponential decay permits arbitrary real powers at zero. -/
theorem integrableOn_jacobiReciprocalWeight (c : ℝ) {b t : ℝ}
    (hb : -1 < b) (ht : 0 < t) :
    IntegrableOn (jacobiReciprocalWeight c b t) (Ioo 0 1) := by
  let f (x : ℝ) := x ^ c * Real.exp (-t / x)
  have hc (x : ℝ) (hx : x ≠ 0) : ContinuousAt f x :=
    (continuousAt_id.rpow_const (Or.inl hx)).mul
      ((continuousAt_const.div continuousAt_id hx).rexp)
  have hf : ContinuousOn f (Ioo 0 1) :=
    fun x hx => (hc x hx.1.ne').continuousWithinAt
  have h1 : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) :=
    (hc 1 one_ne_zero).continuousWithinAt
  let u := extendFrom (Ioo (0 : ℝ) 1) f
  have hu : ContinuousOn u (Icc 0 1) :=
    continuousOn_Icc_extendFrom_Ioo hf (tendsto_rpow_mul_exp_neg_div c t ht) h1
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hu
  have hbeta : IntegrableOn (fun x : ℝ => (1 - x) ^ b) (Ioo 0 1) := by
    apply (integrableOn_jacobiWeight (a := 0) (by norm_num) hb).congr_fun _ measurableSet_Ioo
    intro x _
    simp [jacobiWeight, Real.rpow_zero]
  have hm : Measurable (jacobiReciprocalWeight c b t) := by
    exact ((measurable_id.pow_const c).mul ((measurable_const.sub measurable_id).pow_const b)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.div measurable_id))
  apply (hbeta.const_mul C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hU : u x = f x := extendFrom_eq (subset_closure hx) (hf x hx)
  have hB : f x ≤ C := hU ▸ hC (mem_image_of_mem _ (Ioo_subset_Icc_self hx))
  have hz : 0 ≤ (1 - x) ^ b := Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _
  have hF : 0 ≤ f x := mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_pos _).le
  rw [show jacobiReciprocalWeight c b t x = f x * (1 - x) ^ b by
    unfold jacobiReciprocalWeight f
    ring, Real.norm_of_nonneg (mul_nonneg hF hz)]
  exact mul_le_mul_of_nonneg_right hB hz

theorem hasDerivAt_jacobiReciprocalFlux {c b t x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (jacobiReciprocalWeight c (b + 1) t)
      (c * (jacobiReciprocalWeight (c - 1) b t x - jacobiReciprocalWeight c b t x) -
        (b + 1) * jacobiReciprocalWeight c b t x +
        t * (jacobiReciprocalWeight (c - 2) b t x - jacobiReciprocalWeight (c - 1) b t x)) x := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hp := Real.hasDerivAt_rpow_const (x := x) (p := c) (Or.inl hx0.ne')
  have hq : HasDerivAt (fun y : ℝ => (1 - y) ^ (b + 1))
      (-(b + 1) * (1 - x) ^ b) x := by
    simpa only [Pi.sub_apply, id_eq, zero_sub, neg_one_mul, add_sub_cancel_right] using
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const
        (p := b + 1) (Or.inl hx1.ne'))
  have he : HasDerivAt (fun y : ℝ => Real.exp (-t / y))
      (Real.exp (-t / x) * (t / x ^ 2)) x := by
    have hd := ((hasDerivAt_inv hx0.ne').const_mul (-t)).exp
    convert hd using 1 <;> simp only [div_eq_mul_inv, mul_neg, neg_mul, neg_neg]
  unfold jacobiReciprocalWeight
  convert (hp.fun_mul hq).fun_mul he using 1
  rw [Real.rpow_add hx1, Real.rpow_one]
  have hpow1 : x ^ (c - 1) * x = x ^ c := by
    calc
      _ = x ^ ((c - 1) + 1) := by rw [Real.rpow_add hx0, Real.rpow_one]
      _ = _ := by rw [sub_add_cancel]
  have hpow2 : x ^ (c - 2) * x = x ^ (c - 1) := by
    calc
      _ = x ^ ((c - 2) + 1) := by rw [Real.rpow_add hx0, Real.rpow_one]
      _ = _ := by congr 1; ring
  have hdiv : x ^ (c - 2) = x ^ c / x ^ (2 : ℕ) := by
    rw [Real.rpow_sub hx0, Real.rpow_two]
  have hExpDerivative : x ^ c * (t / x ^ (2 : ℕ)) = t * x ^ (c - 2) := by
    rw [hdiv]
    ring
  linear_combination
    c * (1 - x) ^ b * Real.exp (-t / x) * hpow1 +
    t * (1 - x) ^ b * Real.exp (-t / x) * hpow2 -
    (1 - x) ^ b * (1 - x) * Real.exp (-t / x) * hExpDerivative

theorem tendsto_jacobiReciprocalFlux_zero (c b t : ℝ) (ht : 0 < t) :
    Tendsto (jacobiReciprocalWeight c (b + 1) t) (𝓝[>] 0) (𝓝 0) := by
  have hq : ContinuousAt (fun x : ℝ => (1 - x) ^ (b + 1)) 0 := by
    apply (continuousAt_const.sub continuousAt_id).rpow_const
    left
    norm_num
  have h := (tendsto_rpow_mul_exp_neg_div c t ht).mul hq.continuousWithinAt
  change Tendsto _ _ (𝓝 (0 * (1 - (0 : ℝ)) ^ (b + 1))) at h
  rw [zero_mul] at h
  refine h.congr ?_
  intro x
  unfold jacobiReciprocalWeight
  ring

theorem tendsto_jacobiReciprocalFlux_one (c : ℝ) {b t : ℝ} (hb : -1 < b) :
    Tendsto (jacobiReciprocalWeight c (b + 1) t) (𝓝[<] 1) (𝓝 0) := by
  have hp : ContinuousAt (fun x : ℝ => x ^ c) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  have hq : ContinuousAt (fun x : ℝ => (1 - x) ^ (b + 1)) 1 :=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))
  have he : ContinuousAt (fun x : ℝ => Real.exp (-t / x)) 1 :=
    (continuousAt_const.div continuousAt_id one_ne_zero).rexp
  have h := ((hp.mul hq).mul he).continuousWithinAt (s := Iio 1)
  change Tendsto (jacobiReciprocalWeight c (b + 1) t) (𝓝[<] 1)
    (𝓝 ((1 : ℝ) ^ c * (1 - 1 : ℝ) ^ (b + 1) * Real.exp (-t / 1))) at h
  simpa only [sub_self, Real.zero_rpow (show b + 1 ≠ 0 by linarith), mul_zero, zero_mul] using h

/-- The scalar entry recurrence of Proposition 4.4 without higher times.
The time here is the unscaled argument of the entry integral. -/
theorem jacobiHankelEntry_recurrence (N : ℕ) (a : ℝ) {b t : ℝ} (j : ℕ)
    (hb : -1 < b) (ht : 0 < t) :
    t * jacobiHankelEntry N a b (j + 2) t =
      (a + 2 * (N : ℝ) + b - 1 - j) * jacobiHankelEntry N a b j t +
      (t - a - 2 * (N : ℝ) + 2 + j) * jacobiHankelEntry N a b (j + 1) t := by
  let c := a + 2 * (N : ℝ) - 2 - j
  let w (e : ℝ) := jacobiReciprocalWeight e b t
  have hi (e : ℝ) : IntegrableOn (w e) (Ioo 0 1) :=
    integrableOn_jacobiReciprocalWeight e hb ht
  let d (x : ℝ) := c * (w (c - 1) x - w c x) - (b + 1) * w c x +
    t * (w (c - 2) x - w (c - 1) x)
  have hd : IntegrableOn d (Ioo 0 1) :=
    ((((hi (c - 1)).sub (hi c)).const_mul c).sub ((hi c).const_mul (b + 1))).add
      (((hi (c - 2)).sub (hi (c - 1))).const_mul t)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ hx => hasDerivAt_jacobiReciprocalFlux (c := c) (b := b) (t := t) hx)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hd)
    (tendsto_jacobiReciprocalFlux_zero c b t ht)
    (tendsto_jacobiReciprocalFlux_one c (t := t) hb)
  change ∫ x in (0 : ℝ)..1, d x = 0 - 0 at h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_self] at h
  unfold d at h
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub, integral_sub] at h
  · have h0 : (∫ x in Ioo (0 : ℝ) 1, w c x) = jacobiHankelEntry N a b j t := rfl
    have h1 : (∫ x in Ioo (0 : ℝ) 1, w (c - 1) x) = jacobiHankelEntry N a b (j + 1) t := by
      simp only [w, c, jacobiReciprocalWeight, jacobiHankelEntry, Nat.cast_add, Nat.cast_one]
      congr 1
      funext x
      congr 3
      ring
    have h2 : (∫ x in Ioo (0 : ℝ) 1, w (c - 2) x) = jacobiHankelEntry N a b (j + 2) t := by
      simp only [w, c, jacobiReciprocalWeight, jacobiHankelEntry, Nat.cast_add, Nat.cast_ofNat]
      congr 1
      funext x
      congr 3
      ring
    rw [h0, h1, h2] at h
    dsimp [c] at h
    linear_combination h
  all_goals first
  | exact hi _
  | exact ((hi _).sub (hi _)).const_mul _
  | exact (((hi _).sub (hi _)).const_mul _).sub ((hi _).const_mul _)
  | exact (hi _).const_mul _

private theorem exp_neg_inv_mul_jacobiReciprocalWeight (c b t u x : ℝ) :
    Real.exp (-(u - t) * x⁻¹) * jacobiReciprocalWeight c b t x =
      jacobiReciprocalWeight c b u x := by
  unfold jacobiReciprocalWeight
  rw [mul_left_comm _ (x ^ c * (1 - x) ^ b), ← Real.exp_add]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  ring

/-- Differentiation in the unscaled first time shifts the entry index by
one. At positive time the derivative exists for every entry index. -/
theorem hasDerivAt_jacobiHankelEntry (N : ℕ) (a : ℝ) {b t : ℝ} (j : ℕ)
    (hb : -1 < b) (ht : 0 < t) :
    HasDerivAt (jacobiHankelEntry N a b j) (-jacobiHankelEntry N a b (j + 1) t) t := by
  let c := a + 2 * (N : ℝ) - 2 - j
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let w := jacobiReciprocalWeight c b (t / 2)
  let v := jacobiReciprocalWeight (c - 1) b (t / 2)
  have hpos : ∀ᵐ x ∂μ, 0 < x := (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => hx.1
  have hw : Integrable w μ := integrableOn_jacobiReciprocalWeight c hb (by linarith)
  have hv : Integrable v μ := integrableOn_jacobiReciprocalWeight (c - 1) hb (by linarith)
  have hweight : (fun x => -x⁻¹ * w x) =ᵐ[μ] (fun x => -v x) := by
    filter_upwards [hpos] with x hx
    dsimp only [w, v, jacobiReciprocalWeight]
    rw [Real.rpow_sub hx c 1, Real.rpow_one, div_eq_mul_inv]
    ring
  have ht' : 0 < t - t / 2 := by linarith
  have hd := (hasDerivWithinAt_exp_neg_mul_weight_integral measurable_id.inv
    (hpos.mono fun _ hx => (inv_pos.mpr hx).le) hw (hv.neg.congr hweight.symm)
    ht'.le).hasDerivAt (Ici_mem_nhds ht')
  have hds := hd.comp_sub_const t (t / 2)
  have hug : (fun u => ∫ x, Real.exp (-(u - t / 2) * x⁻¹) * w x ∂μ) =
      jacobiHankelEntry N a b j := by
    funext u
    exact integral_congr_ae (Eventually.of_forall (exp_neg_inv_mul_jacobiReciprocalWeight c b (t / 2) u))
  change HasDerivAt (fun u => ∫ x, Real.exp (-(u - t / 2) * x⁻¹) * w x ∂μ)
    (∫ x, Real.exp (-(t - t / 2) * x⁻¹) * (-x⁻¹ * w x) ∂μ) t at hds
  rw [hug] at hds
  convert hds using 1
  unfold jacobiHankelEntry
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [hweight] with x hx
  rw [hx, mul_neg, show v x = jacobiReciprocalWeight (c - 1) b (t / 2) x from rfl,
    exp_neg_inv_mul_jacobiReciprocalWeight]
  simp only [jacobiReciprocalWeight, c, Nat.cast_add, Nat.cast_one, Real.rpow_eq_pow]
  congr 3
  ring

end

end SymplecticOrthogonal
