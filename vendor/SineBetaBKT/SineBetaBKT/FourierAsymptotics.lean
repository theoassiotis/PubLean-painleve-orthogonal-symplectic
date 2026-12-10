module

public import SineBetaBKT.FourierDecay
public import SineBetaBKT.FourierSeries
public import SineBetaBKT.Critical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proposition 3.3 of arXiv:2610.13484v1 from the moment hierarchy and Fourier bounds. -/

@[expose] public section

set_option autoImplicit false

open Filter Asymptotics
open scoped Asymptotics Topology

namespace SineBetaBKT.Fourier

open Complex

/-- The subcritical part of Proposition 3.3 for the truncated Fourier series. -/
theorem subcritical_fourier_series {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 1 ≤ x → q x 0 = 1)
    (hqBound : HasAllPowerBounds q 0) :
    (fun x : ℝ => fourierSeries a (q x) - (-decay a * (x⁻¹) ^ 2))
      =o[atTop] (fun x : ℝ => x ^ (-2 : ℝ)) := by
  obtain ⟨γ, hγ, h⟩ := subcritical_residual_decay ha ha1 hq hq0 hqBound
  obtain ⟨C, _, hC⟩ := h 0
  apply fourierSeries_subcritical_of_uniform_residual (C := C) ha hγ
  intro x hx n
  simpa only [pow_zero, one_mul] using hC x hx ((n + 1 : ℕ) : ℤ)

private noncomputable def tailWithoutFirst (u : Modes) : Modes :=
  fun n => if n = 1 then 0 else u n

private theorem fourierSeries_split_first {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {u : Modes}
    (hu : ∀ n : ℕ, ‖u (↑(n + 1) : ℤ)‖ ≤ C) :
    fourierSeries a u = 2 * fourierWeight a 1 * (u 1).re +
      fourierSeries a (tailWithoutFirst u) := by
  have htail (n : ℕ) : ‖tailWithoutFirst u (↑(n + 1) : ℤ)‖ ≤ C := by
    unfold tailWithoutFirst
    split_ifs
    · simpa using hC
    · exact hu n
  unfold fourierSeries
  rw [(summable_fourierSeries_terms ha hu).tsum_eq_zero_add,
    (summable_fourierSeries_terms ha htail).tsum_eq_zero_add]
  simp only [Nat.cast_one, tailWithoutFirst, ite_true, zero_re, mul_zero, zero_add]
  have hcast (n : ℕ) : ((n + 1 + 1 : ℕ) : ℤ) ≠ 1 := by omega
  simp only [ite_eq_right (hcast _)]
  ring

private theorem firstMode_isLittleO {a : ℝ} {q : ℝ → Modes} {L : ℂ}
    (hL : Tendsto (fun x => scalarIntegratingFactor 1 (decay a) x *
      (q x 1 - (x : ℂ)⁻¹ * coefficient a 1 1)) atTop (𝓝 L)) :
    (fun x : ℝ => q x 1 - (x : ℂ)⁻¹ * coefficient a 1 1 -
        L * exp (I * (x : ℂ)) * ((x ^ (-decay a) : ℝ) : ℂ))
      =o[atTop] (fun x : ℝ => x ^ (-decay a)) := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), (Metric.tendsto_nhds.mp hL) ε hε] with x hx hclose
  let A := scalarIntegratingFactor 1 (decay a) x
  let u := q x 1 - (x : ℂ)⁻¹ * coefficient a 1 1
  let v := L * exp (I * (x : ℂ)) * ((x ^ (-decay a) : ℝ) : ℂ)
  change ‖u - v‖ ≤ ε * ‖x ^ (-decay a)‖
  have hpow : ((x ^ decay a : ℝ) : ℂ) * ((x ^ (-decay a) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  have hexp : exp (-I * (x : ℂ)) * exp (I * (x : ℂ)) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  have hv : A * v = L := by
    simp only [A, v, scalarIntegratingFactor, Complex.ofReal_one, mul_one]
    calc
      _ = (exp (-I * (x : ℂ)) * exp (I * (x : ℂ))) *
        (((x ^ decay a : ℝ) : ℂ) * ((x ^ (-decay a) : ℝ) : ℂ)) * L := by ring
      _ = L := by rw [hexp, hpow, one_mul, one_mul]
  have hnorm : x ^ decay a * ‖u - v‖ ≤ ε := by
    rw [← norm_scalarIntegratingFactor 1 (decay a) hx.le, ← norm_mul, mul_sub, hv]
    exact le_of_lt (by simpa only [dist_eq_norm] using hclose)
  calc
    ‖u - v‖ = x ^ (-decay a) * (x ^ decay a * ‖u - v‖) := by
      rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ x ^ (-decay a) * ε := mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hx.le _)
    _ = ε * ‖x ^ (-decay a)‖ := by rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), mul_comm]

private theorem firstMode_remainder {a : ℝ} {q : ℝ → Modes} {L : ℂ}
    (hL : Tendsto (fun x => scalarIntegratingFactor 1 (decay a) x *
      (q x 1 - (x : ℂ)⁻¹ * coefficient a 1 1)) atTop (𝓝 L)) :
    (fun x : ℝ => 2 * fourierWeight a 1 * (q x 1).re -
      2 * (((fourierWeight a 1 : ℝ) : ℂ) * L * exp (I * (x : ℂ))).re * x ^ (-decay a))
      =o[atTop] (fun x : ℝ => x ^ (-decay a)) := by
  let err := fun x : ℝ => q x 1 - (x : ℂ)⁻¹ * coefficient a 1 1 -
    L * exp (I * (x : ℂ)) * ((x ^ (-decay a) : ℝ) : ℂ)
  have hre : (fun x => (err x).re) =O[atTop] err :=
    IsBigO.of_bound' (Eventually.of_forall (fun x => Complex.abs_re_le_norm (err x)))
  refine ((hre.trans_isLittleO (firstMode_isLittleO hL)).const_mul_left
    (2 * fourierWeight a 1)).congr ?_ (fun _ => rfl)
  intro x
  dsimp only [err]
  have h₁ : (coefficient a 1 1).re = 0 := by simp
  rw [← Complex.ofReal_inv]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    h₁, mul_zero, zero_mul, sub_zero, add_zero]
  ring

/-- The oscillatory part of Proposition 3.3, for any limit of the normalised first mode. -/
theorem supercritical_fourier_series_of_limit {a : ℝ} (ha1 : 1 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 1 ≤ x → q x 0 = 1)
    (hqBound : HasAllPowerBounds q 0) {L : ℂ}
    (hL : Tendsto (fun x => scalarIntegratingFactor 1 (decay a) x *
      (q x 1 - (x : ℂ)⁻¹ * coefficient a 1 1)) atTop (𝓝 L)) :
    (fun x : ℝ => fourierSeries a (q x) -
      2 * (((fourierWeight a 1 : ℝ) : ℂ) * L * exp (I * (x : ℂ))).re * x ^ (-decay a))
      =o[atTop] (fun x : ℝ => x ^ (-decay a)) := by
  have ha : 0 < a := zero_lt_one.trans ha1
  obtain ⟨γ, hγ, hh⟩ := supercritical_higher_decay ha1 hq hq0 hqBound
  obtain ⟨C, hC, htail⟩ := hh 0
  have ho := fourierSeries_isLittleO_of_uniform_rpow (C := C) ha hγ
    (error := fun x => tailWithoutFirst (q x)) (by
      intro x hx n
      unfold tailWithoutFirst
      split_ifs with hn
      · simpa only [norm_zero] using mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans hx) _)
      · have hn2 : (2 : ℤ) ≤ |((n + 1 : ℕ) : ℤ)| := by
          rw [abs_of_nonneg (by positivity)]
          omega
        simpa only [pow_zero, one_mul] using htail x hx (↑(n + 1) : ℤ) hn2)
  refine ((firstMode_remainder hL).add ho).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  obtain ⟨D, hD, hDq⟩ := hqBound 0
  have hb (n : ℕ) : ‖q x (↑(n + 1) : ℤ)‖ ≤ D := by
    simpa only [pow_zero, one_mul, neg_zero, Real.rpow_zero, mul_one] using hDq x hx (↑(n + 1) : ℤ)
  rw [fourierSeries_split_first ha hD hb]
  ring

/-- Proposition 3.3 also supplies the first-mode limit that determines its coefficient. -/
theorem supercritical_fourier_series {a : ℝ} (ha1 : 1 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 1 ≤ x → q x 0 = 1)
    (hqBound : HasAllPowerBounds q 0) :
    ∃ L : ℂ,
      Tendsto (fun x => scalarIntegratingFactor 1 (decay a) x *
        (q x 1 - (x : ℂ)⁻¹ * coefficient a 1 1)) atTop (𝓝 L) ∧
      (fun x : ℝ => fourierSeries a (q x) -
        2 * (((fourierWeight a 1 : ℝ) : ℂ) * L * exp (I * (x : ℂ))).re * x ^ (-decay a))
        =o[atTop] (fun x : ℝ => x ^ (-decay a)) := by
  obtain ⟨L, hL⟩ := supercritical_first_mode_limit ha1 hq hq0 hqBound
  exact ⟨L, hL, supercritical_fourier_series_of_limit ha1 hq hq0 hqBound hL⟩


/-- The moment hierarchy and its bounded entrance also imply the exact critical series. -/
theorem critical_fourier_series {q : ℝ → Modes} (hq : HasMomentHierarchy 1 q)
    (hq0 : ∀ x : ℝ, 0 < x → q x 0 = 1) (hqBound : ∀ x : ℝ, 0 < x → ‖q x 1‖ ≤ 1)
    {x : ℝ} (hx : 0 < x) :
    fourierSeries 1 (q x) = 2 * (Real.cos x - 1) / x ^ 2 := by
  have hode (t : ℝ) (ht : 0 < t) : HasDerivAt (fun y => q y 1)
      ((I - 2 / (t : ℂ)) * q t 1 + 2 / (t : ℂ)) t := by
    convert hq t ht 1 using 1
    simp [momentSlope, index, B_apply, diagonal, decay, lower, upper, hq0 t ht]
    ring
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[Set.Ioi 0] (0 : ℝ)) (fun t => ‖q t 1‖) := by
    apply isBoundedUnder_of_eventually_le (a := (1 : ℝ))
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact hqBound t ht
  have hSeries : fourierSeries 1 (q x) = -(q x 1).re := by
    unfold fourierSeries
    rw [tsum_eq_single (0 : ℕ)]
    · norm_num [fourierWeight_one]
      ring
    · intro n hn
      have htn := fourierWeight_eq_zero_of_nat_lt 1 (n + 1) (by omega)
      rw [show fourierWeight (1 : ℝ) (n + 1) = 0 by simpa only [Nat.cast_one] using htn,
        zero_mul]
  rw [hSeries]
  exact neg_re_of_critical_ode hode hb hx

end SineBetaBKT.Fourier
