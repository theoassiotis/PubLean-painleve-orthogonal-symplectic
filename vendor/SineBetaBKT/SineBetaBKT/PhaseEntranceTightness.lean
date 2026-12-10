module

public import SineBetaBKT.PhasePalmFourier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Coercivity of the Palm primitive and a monotone finite-start limit at
one time, under the uniform expected-primitive estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory SineBetaBKT.PhasePalmPrimitive
open scoped Topology ENNReal

namespace SineBetaBKT.PhaseEntranceTightness

/-- The Palm primitive is nondecreasing and vanishes at the origin. -/
theorem primitive_mono {a : ℝ} (ha : 0 ≤ a) : Monotone (primitive a 0) := by
  have hd (y : ℝ) : HasDerivAt (primitive a 0) (density a 0 y) y :=
    ((density_zero_continuous ha).integral_hasStrictDerivAt 0 y).hasDerivAt
  apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
  intro y
  rw [(hd y).deriv]
  apply Real.rpow_nonneg
  simp only [base, add_zero, sub_nonneg]
  exact Real.cos_le_one y

/-- A positive threshold always has positive primitive mass. -/
theorem primitive_pos {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) : 0 < primitive a 0 y := by
  let b := min y Real.pi
  have hb : 0 < b := lt_min hy Real.pi_pos
  have hby : b ≤ y := min_le_left _ _
  refine ((intervalIntegral.intervalIntegral_pos_of_pos_on
    ((density_zero_continuous ha).intervalIntegrable 0 b) ?_ hb) : 0 < primitive a 0 b).trans_le
      (primitive_mono ha hby)
  intro t ht
  have ht2 : t < 2*Real.pi := by linarith [ht.2, min_le_right y Real.pi, Real.pi_pos]
  have htne : Real.cos t ≠ 1 := fun h => ht.1.ne'
    ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [ht.1, Real.pi_pos]) ht2).mp h)
  exact Real.rpow_pos_of_pos (by simpa only [base, add_zero] using sub_pos.mpr ((Real.cos_le_one t).lt_of_ne htne)) _

/-- Periodicity and positive mean give coercivity of the Palm primitive. -/
theorem primitive_tendsto_atTop {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (primitive a 0) atTop atTop :=
  (density_periodic a 0).tendsto_atTop_intervalIntegral_of_pos
    (primitive_pos ha Real.two_pi_pos) Real.two_pi_pos

/-- The increment bound before taking the entrance limit. The exponential
endpoint terms telescope when successive finite source windows are patched. -/
theorem weighted_interval_upper {a x s t : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hst : s ≤ t)
    (F : ℝ → ℝ) (hF : ∀ r ∈ Icc s t, F r ≤ (3:ℝ)^a)
    (hI : IntervalIntegrable (fun r => (a*x/2*Real.exp (a*r/2))*F r) volume s t) :
    (∫ r in s..t, (a*x/2*Real.exp (a*r/2))*F r) ≤
      (3:ℝ)^a*x*(Real.exp (a*t/2)-Real.exp (a*s/2)) := by
  let g := fun r : ℝ => (a*x/2*Real.exp (a*r/2))*(3:ℝ)^a
  let G := fun r : ℝ => (3:ℝ)^a*x*Real.exp (a*r/2)
  have hg : Continuous g := by unfold g; fun_prop
  have hG (r : ℝ) : HasDerivAt G (g r) r := by
    have hr : HasDerivAt (fun r : ℝ => a*r/2) (a/2) r := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id r).const_mul a).div_const 2
    have h := hr.exp.const_mul ((3:ℝ)^a*x)
    convert h using 1
    unfold g
    ring
  calc
    _ ≤ ∫ r in s..t, g r := intervalIntegral.integral_mono_on hst hI
      (hg.intervalIntegrable s t) (fun r hr => mul_le_mul_of_nonneg_left (hF r hr) (by positivity))
    _ = G t-G s := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hG r) (hg.intervalIntegrable s t)
    _ = _ := by unfold G; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Markov's inequality in primitive coordinates, useful both near the
entrance threshold and at large angles. -/
theorem measure_tail_mul_le {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hY : ∀ᵐ w ∂μ, 0 ≤ Y w)
    (hI : Integrable (fun w => primitive a 0 (Y w)) μ) :
    primitive a 0 y * μ.real {w | y ≤ Y w} ≤ ∫ w, primitive a 0 (Y w) ∂μ := by
  have hN : 0 ≤ᵐ[μ] (fun w => primitive a 0 (Y w)) := hY.mono fun w hw => by
    change 0 ≤ primitive a 0 (Y w)
    simpa only [primitive, intervalIntegral.integral_same] using
      (primitive_mono ha hw : primitive a 0 0 ≤ primitive a 0 (Y w))
  have hS : {w | y ≤ Y w} ⊆ {w | primitive a 0 y ≤ primitive a 0 (Y w)} :=
    fun _ hw => primitive_mono ha hw
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hS) (primitive_pos ha hy).le).trans
    (mul_meas_ge_le_integral_of_nonneg hN hI (primitive a 0 y))

/-- Monotone finite starts at a fixed time have a finite almost-sure limit
whenever their nonnegative Palm expectations have one finite bound. -/
theorem exists_finite_monotone_limit {a : ℝ} (ha : 0 ≤ a) (Y : ℕ → Ω → ℝ)
    (hY : ∀ n, Measurable (Y n)) (hN : ∀ n, ∀ᵐ w ∂μ, 0 ≤ Y n w)
    (hInc : ∀ᵐ w ∂μ, Monotone (fun n => Y n w)) (K : ℝ)
    (hI : ∀ n, Integrable (fun w => primitive a 0 (Y n w)) μ)
    (hB : ∀ n, (∫ w, primitive a 0 (Y n w) ∂μ) ≤ K) :
    ∀ᵐ w ∂μ, ∃ y : ℝ, Tendsto (fun n => Y n w) atTop (𝓝 y) := by
  let F (n : ℕ) (w : Ω) := ENNReal.ofReal (primitive a 0 (Y n w))
  have hF (n : ℕ) : Measurable (F n) := (primitive_zero_continuous ha).measurable.comp (hY n) |>.ennreal_ofReal
  have hMem (n : ℕ) : ∀ᵐ w ∂μ, 0 ≤ primitive a 0 (Y n w) := (hN n).mono fun w hw => by
    simpa only [primitive, intervalIntegral.integral_same] using
      (primitive_mono ha hw : primitive a 0 0 ≤ primitive a 0 (Y n w))
  have hL (n : ℕ) : (∫⁻ w, F n w ∂μ) ≤ ENNReal.ofReal K := by
    exact (ofReal_integral_eq_lintegral_ofReal (hI n) (hMem n)).ge.trans (ENNReal.ofReal_le_ofReal (hB n))
  have hLF : (∫⁻ w, ⨆ n, F n w ∂μ) ≤ ENNReal.ofReal K := by
    rw [lintegral_iSup_ae hF (fun n => hInc.mono fun w hw =>
      ENNReal.ofReal_le_ofReal (primitive_mono ha (hw (Nat.le_succ n))))]
    exact iSup_le hL
  have hFinite : ∀ᵐ w ∂μ, (⨆ n, F n w) < ∞ :=
    ae_lt_top (Measurable.iSup hF) (hLF.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hFinite, hInc, ae_all_iff.mpr hMem] with w hw hi hp
  let C : ℝ := (⨆ n, F n w).toReal
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((primitive_tendsto_atTop ha).eventually (eventually_ge_atTop (C+1)))
  have hyb : BddAbove (range (fun n => Y n w)) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply le_of_not_gt
    intro hn
    have hprim : primitive a 0 (Y n w) ≤ C := by
      simpa only [F, ENNReal.toReal_ofReal (hp n)] using
        ENNReal.toReal_mono hw.ne (le_iSup (fun n => F n w) n)
    linarith [hR (Y n w) hn.le]
  exact ⟨_, tendsto_atTop_ciSup hi hyb⟩

end SineBetaBKT.PhaseEntranceTightness
