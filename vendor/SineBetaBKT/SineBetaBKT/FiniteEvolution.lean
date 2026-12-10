module

public import SineBetaBKT.FiniteEnergy
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Energy-based evolution bounds for the finite hierarchy in §4.
The finite coordinate encoding is inherited from `FiniteEnergy`: rank N+1,
coordinates 0,...,N correspond to modes 1,...,N+1. -/

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT.FiniteEnergy

open scoped BigOperators Topology
open Set

noncomputable def finiteNorm (N : ℕ) (u : ℕ → ℂ) : ℝ := Real.sqrt (normSq N u)

noncomputable def kappa (a : ℂ) : ℝ := 1 - 33 * a⁻¹.re / 16

noncomputable def homogeneousSlope (a : ℂ) (N : ℕ) (s : ℝ) (u : ℕ → ℂ) (k : ℕ) : ℂ :=
  Complex.I * ((k : ℂ) + 1) * u k + (s : ℂ)⁻¹ * hierarchy a N u k

/-- The coordinatewise homogeneous finite hierarchy at one time. -/
def HasHomogeneousDerivAt (a : ℂ) (N : ℕ) (w : ℝ → ℕ → ℂ) (s : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ N → HasDerivAt (fun y => w y k) (homogeneousSlope a N s (w s) k) s

private theorem hasDerivAt_complex_normSq {f : ℝ → ℂ} {f' : ℂ} {s : ℝ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun y => Complex.normSq (f y)) (2 * (star (f s) * f').re) s := by
  have hr : HasDerivAt (fun y => (f y).re) f'.re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf
  have hi : HasDerivAt (fun y => (f y).im) f'.im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf
  convert (hr.pow 2).add (hi.pow 2) using 1
  · ext y
    simp [Complex.normSq_apply, pow_two]
  · simp [Complex.mul_re]
    ring

/-- Differentiate the finite squared ℓ² norm coordinatewise. -/
theorem hasDerivAt_normSq {N : ℕ} {w dw : ℝ → ℕ → ℂ} {s : ℝ}
    (hw : ∀ k : ℕ, k ≤ N → HasDerivAt (fun y => w y k) (dw s k) s) :
    HasDerivAt (fun y => normSq N (w y))
      (2 * (∑ k ∈ Finset.range (N + 1), star (w s k) * dw s k).re) s := by
  have hh := HasDerivAt.fun_sum (u := Finset.range (N + 1))
    (fun k hk => hasDerivAt_complex_normSq (hw k (by
      simp only [Finset.mem_range] at hk
      omega)))
  convert hh using 1
  · simp only [normSq]
  · rw [Complex.re_sum, Finset.mul_sum]

private theorem homogeneous_energy (a : ℂ) (N : ℕ) (s : ℝ) (u : ℕ → ℂ) :
    (∑ k ∈ Finset.range (N + 1), star (u k) * homogeneousSlope a N s u k).re =
      s⁻¹ * energy a N u := by
  simp only [homogeneousSlope, mul_add, Finset.sum_add_distrib, Complex.add_re,
    Complex.re_sum]
  have hskew : (∑ k ∈ Finset.range (N + 1),
      (star (u k) * (Complex.I * ((k : ℂ) + 1) * u k)).re) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [Complex.mul_re, Complex.mul_im]
    ring
  simp only [mul_add] at hskew
  rw [hskew, zero_add]
  simp only [energy, Complex.re_sum, ← Complex.ofReal_inv]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Equation (29) implies the squared-norm differential inequality. -/
theorem hasDerivAt_homogeneous_normSq {a : ℂ} {N : ℕ} {w : ℝ → ℕ → ℂ} {s : ℝ}
    (hw : HasHomogeneousDerivAt a N w s) :
    HasDerivAt (fun y => normSq N (w y)) (2 / s * energy a N (w s)) s := by
  have h := hasDerivAt_normSq (dw := fun y => homogeneousSlope a N y (w y)) hw
  rw [homogeneous_energy] at h
  convert h using 1
  ring

noncomputable def weightedNormSq (a : ℂ) (N : ℕ) (w : ℝ → ℕ → ℂ) (s : ℝ) : ℝ :=
  s ^ (-2 * kappa a) * normSq N (w s)

/-- Integrating factor for the squared-norm differential inequality. -/
theorem hasDerivAt_weightedNormSq {a : ℂ} {N : ℕ} {w : ℝ → ℕ → ℂ} {s : ℝ}
    (hs : 0 < s) (hw : HasHomogeneousDerivAt a N w s) :
    HasDerivAt (weightedNormSq a N w)
      (2 * s ^ (-2 * kappa a) / s *
        (energy a N (w s) - kappa a * normSq N (w s))) s := by
  have hp := Real.hasDerivAt_rpow_const (x := s) (p := -2 * kappa a) (Or.inl hs.ne')
  have hd := hp.mul (hasDerivAt_homogeneous_normSq hw)
  convert hd using 1
  · rfl
  · rw [Real.rpow_sub hs, Real.rpow_one]
    field_simp
    ring

/-- The weighted squared norm decreases along every homogeneous trajectory. -/
theorem homogeneous_weightedNormSq_le {a : ℂ} {N : ℕ} {w : ℝ → ℕ → ℂ}
    {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    (hσ0 : 0 ≤ a⁻¹.re) (hσ1 : a⁻¹.re ≤ 1)
    (hw : ∀ s ∈ Icc t x, HasHomogeneousDerivAt a N w s) :
    weightedNormSq a N w x ≤ weightedNormSq a N w t := by
  have hd (s : ℝ) (hs : s ∈ Icc t x) :=
    hasDerivAt_weightedNormSq (lt_of_lt_of_le ht hs.1) (hw s hs)
  have hn (s : ℝ) (hs : s ∈ Icc t x) :
      2 * s ^ (-2 * kappa a) / s *
        (energy a N (w s) - kappa a * normSq N (w s)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact div_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (ht.le.trans hs.1) _)) (ht.le.trans hs.1)
    · exact sub_nonpos.mpr (energy_le_kappa a N (w s) hσ0 hσ1)
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (D := Icc t x) (convex_Icc t x)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => hn s (interior_subset hs))
  exact hm ⟨le_rfl, htx⟩ ⟨htx, le_rfl⟩ htx

/-- Squared-norm version of the homogeneous propagator estimate (30). -/
theorem homogeneous_normSq_le {a : ℂ} {N : ℕ} {w : ℝ → ℕ → ℂ}
    {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    (hσ0 : 0 ≤ a⁻¹.re) (hσ1 : a⁻¹.re ≤ 1)
    (hw : ∀ s ∈ Icc t x, HasHomogeneousDerivAt a N w s) :
    normSq N (w x) ≤ (x / t) ^ (2 * kappa a) * normSq N (w t) := by
  have hx : 0 < x := ht.trans_le htx
  have h := homogeneous_weightedNormSq_le ht htx hσ0 hσ1 hw
  unfold weightedNormSq at h
  calc
    normSq N (w x) = x ^ (2 * kappa a) *
        (x ^ (-2 * kappa a) * normSq N (w x)) := by
      rw [← mul_assoc, ← Real.rpow_add hx]
      simp
    _ ≤ x ^ (2 * kappa a) * (t ^ (-2 * kappa a) * normSq N (w t)) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le _)
    _ = (x / t) ^ (2 * kappa a) * normSq N (w t) := by
      rw [Real.div_rpow hx.le ht.le]
      rw [show -2 * kappa a = -(2 * kappa a) by ring, Real.rpow_neg ht.le]
      ring

/-- Equation (30): every homogeneous finite trajectory obeys the uniform ℓ² bound. -/
theorem homogeneous_finiteNorm_le {a : ℂ} {N : ℕ} {w : ℝ → ℕ → ℂ}
    {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    (hσ0 : 0 ≤ a⁻¹.re) (hσ1 : a⁻¹.re ≤ 1)
    (hw : ∀ s ∈ Icc t x, HasHomogeneousDerivAt a N w s) :
    finiteNorm N (w x) ≤ (x / t) ^ kappa a * finiteNorm N (w t) := by
  have h := homogeneous_normSq_le ht htx hσ0 hσ1 hw
  have hpos : 0 ≤ x / t := div_nonneg (ht.le.trans htx) ht.le
  rw [show 2 * kappa a = kappa a * 2 by ring, Real.rpow_mul hpos, Real.rpow_two] at h
  have hn (u : ℕ → ℂ) : 0 ≤ normSq N u :=
    Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg (u k))
  have hxs := Real.sq_sqrt (hn (w x))
  have hts := Real.sq_sqrt (hn (w t))
  have hx0 := Real.sqrt_nonneg (normSq N (w x))
  have ht0 := Real.sqrt_nonneg (normSq N (w t))
  have hp := Real.rpow_nonneg hpos (kappa a)
  unfold finiteNorm
  nlinarith [mul_nonneg hp ht0]

/-- A squared differential inequality gives a norm estimate, including at zeros.
The proof regularizes the square root and then lets the regularization vanish. -/
theorem sqrt_le_integral_of_sq_deriv_le
    {E E' g : ℝ → ℝ} {t x : ℝ} (htx : t ≤ x)
    (hE : ∀ s ∈ Icc t x, 0 ≤ E s)
    (hd : ∀ s ∈ Icc t x, HasDerivAt E (E' s) s)
    (hg : ∀ s ∈ Icc t x, 0 ≤ g s)
    (hi : MeasureTheory.IntegrableOn g (Icc t x))
    (hb : ∀ s ∈ Icc t x, E' s ≤ 2 * Real.sqrt (E s) * g s) :
    Real.sqrt (E x) ≤ Real.sqrt (E t) + ∫ s in t..x, g s := by
  have hε (ε : ℝ) (hε : 0 < ε) :
      Real.sqrt (E x + ε) ≤ Real.sqrt (E t + ε) + ∫ s in t..x, g s := by
    have hdε (s : ℝ) (hs : s ∈ Icc t x) :
        HasDerivAt (fun y => Real.sqrt (E y + ε))
          (E' s / (2 * Real.sqrt (E s + ε))) s := by
      exact ((hd s hs).add_const ε).sqrt (ne_of_gt (by linarith [hE s hs]))
    have hbε (s : ℝ) (hs : s ∈ Icc t x) :
        E' s / (2 * Real.sqrt (E s + ε)) ≤ g s := by
      have hrootpos : 0 < Real.sqrt (E s + ε) := Real.sqrt_pos.mpr (by linarith [hE s hs])
      apply (div_le_iff₀ (mul_pos (by norm_num) hrootpos)).mpr
      have hroot : Real.sqrt (E s) ≤ Real.sqrt (E s + ε) :=
        Real.sqrt_le_sqrt (by linarith)
      have h := mul_le_mul_of_nonneg_right hroot (hg s hs)
      nlinarith [hb s hs]
    have hs := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le htx
      (fun s hs => (hdε s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hdε s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt)
      hi (fun s hs => hbε s ⟨hs.1.le, hs.2.le⟩)
    linarith
  have hleft : Filter.Tendsto (fun ε : ℝ => Real.sqrt (E x + ε))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt (E x))) := by
    simpa only [Function.comp_def, Pi.add_apply, id_eq, add_zero] using ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  have hright : Filter.Tendsto
      (fun ε : ℝ => Real.sqrt (E t + ε) + ∫ s in t..x, g s)
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt (E t) + ∫ s in t..x, g s)) := by
    simpa only [Function.comp_def, Pi.add_apply, id_eq, add_zero] using (((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).fun_add
      continuous_const).tendsto 0).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin] with ε hpos
  exact hε ε hpos

/-- Cauchy–Schwarz for the finite real inner product in the chosen encoding. -/
theorem real_inner_le_finiteNorm (N : ℕ) (u v : ℕ → ℂ) :
    (∑ k ∈ Finset.range (N + 1), star (u k) * v k).re ≤
      finiteNorm N u * finiteNorm N v := by
  have hpoint (k : ℕ) : (star (u k) * v k).re ≤ ‖u k‖ * ‖v k‖ := by
    exact (Complex.re_le_norm _).trans_eq (by simp)
  have hs := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => hpoint k)
  rw [← Complex.re_sum] at hs
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + 1))
    (fun k => ‖u k‖) (fun k => ‖v k‖)
  rw [← normSq_eq_sum_norm_sq, ← normSq_eq_sum_norm_sq] at hcs
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖u k‖ * ‖v k‖ := by positivity
  have hn (z : ℕ → ℂ) : 0 ≤ normSq N z :=
    Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg (z k))
  have hu := Real.sq_sqrt (hn u)
  have hv := Real.sq_sqrt (hn v)
  have hroot := mul_nonneg (Real.sqrt_nonneg (normSq N u)) (Real.sqrt_nonneg (normSq N v))
  unfold finiteNorm
  nlinarith

/-- The coordinatewise inhomogeneous finite hierarchy. -/
def HasInhomogeneousDerivAt (a : ℂ) (N : ℕ) (f w : ℝ → ℕ → ℂ) (s : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ N → HasDerivAt (fun y => w y k)
    (homogeneousSlope a N s (w s) k + f s k) s

/-- Exact weighted squared-norm derivative with an arbitrary source. -/
theorem hasDerivAt_inhomogeneous_weightedNormSq
    {a : ℂ} {N : ℕ} {f w : ℝ → ℕ → ℂ} {s : ℝ}
    (hs : 0 < s) (hw : HasInhomogeneousDerivAt a N f w s) :
    HasDerivAt (weightedNormSq a N w)
      (2 * s ^ (-2 * kappa a) / s *
        (energy a N (w s) - kappa a * normSq N (w s)) +
      2 * s ^ (-2 * kappa a) *
        (∑ k ∈ Finset.range (N + 1), star (w s k) * f s k).re) s := by
  have hn := hasDerivAt_normSq (dw := fun y k => homogeneousSlope a N y (w y) k + f y k) hw
  simp only [mul_add, Finset.sum_add_distrib, Complex.add_re, homogeneous_energy] at hn
  have hp := Real.hasDerivAt_rpow_const (x := s) (p := -2 * kappa a) (Or.inl hs.ne')
  convert hp.mul hn using 1
  · rfl
  · rw [Real.rpow_sub hs, Real.rpow_one]
    field_simp
    ring

private theorem weighted_sqrt_eq (a : ℂ) (N : ℕ) (w : ℝ → ℕ → ℂ)
    {s : ℝ} (hs : 0 < s) :
    Real.sqrt (weightedNormSq a N w s) = s ^ (-kappa a) * finiteNorm N (w s) := by
  have hpow : s ^ (-2 * kappa a) = (s ^ (-kappa a)) ^ 2 := by
    rw [show -2 * kappa a = (-kappa a) * 2 by ring, Real.rpow_mul hs.le, Real.rpow_two]
  unfold weightedNormSq finiteNorm
  rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hs.le _)]

/-- Weighted differential inequality after the homogeneous energy contribution is dropped. -/
theorem inhomogeneous_weightedNormSq_deriv_le
    {a : ℂ} {N : ℕ} {f w : ℝ → ℕ → ℂ} {s : ℝ}
    (hs : 0 < s) (hσ0 : 0 ≤ a⁻¹.re) (hσ1 : a⁻¹.re ≤ 1) :
    2 * s ^ (-2 * kappa a) / s *
        (energy a N (w s) - kappa a * normSq N (w s)) +
      2 * s ^ (-2 * kappa a) *
        (∑ k ∈ Finset.range (N + 1), star (w s k) * f s k).re ≤
      2 * Real.sqrt (weightedNormSq a N w s) *
        (s ^ (-kappa a) * finiteNorm N (f s)) := by
  have he : 2 * s ^ (-2 * kappa a) / s *
      (energy a N (w s) - kappa a * normSq N (w s)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hs.le _)) hs.le
    · exact sub_nonpos.mpr (energy_le_kappa a N (w s) hσ0 hσ1)
  have hc := mul_le_mul_of_nonneg_left (real_inner_le_finiteNorm N (w s) (f s))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hs.le (-2 * kappa a)))
  rw [weighted_sqrt_eq a N w hs]
  have hp : s ^ (-2 * kappa a) = (s ^ (-kappa a)) ^ 2 := by
    rw [show -2 * kappa a = (-kappa a) * 2 by ring, Real.rpow_mul hs.le, Real.rpow_two]
  rw [hp] at he hc ⊢
  nlinarith

/-- Inhomogeneous version of equation (30), with the actual weighted source norm.
Only integrability of that source envelope is required; no propagator existence
or differentiability of the norm at zero is assumed. -/
theorem inhomogeneous_finiteNorm_le
    {a : ℂ} {N : ℕ} {f w : ℝ → ℕ → ℂ} {t x : ℝ}
    (ht : 0 < t) (htx : t ≤ x)
    (hσ0 : 0 ≤ a⁻¹.re) (hσ1 : a⁻¹.re ≤ 1)
    (hw : ∀ s ∈ Icc t x, HasInhomogeneousDerivAt a N f w s)
    (hi : MeasureTheory.IntegrableOn
      (fun s : ℝ => s ^ (-kappa a) * finiteNorm N (f s)) (Icc t x)) :
    finiteNorm N (w x) ≤ (x / t) ^ kappa a * finiteNorm N (w t) +
      x ^ kappa a * ∫ s in t..x, s ^ (-kappa a) * finiteNorm N (f s) := by
  have hn (u : ℕ → ℂ) : 0 ≤ normSq N u :=
    Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg (u k))
  have h := sqrt_le_integral_of_sq_deriv_le htx
    (E := weightedNormSq a N w)
    (E' := fun s => 2 * s ^ (-2 * kappa a) / s *
        (energy a N (w s) - kappa a * normSq N (w s)) +
      2 * s ^ (-2 * kappa a) *
        (∑ k ∈ Finset.range (N + 1), star (w s k) * f s k).re)
    (g := fun s => s ^ (-kappa a) * finiteNorm N (f s))
    (fun s hs => mul_nonneg (Real.rpow_nonneg (ht.le.trans hs.1) _) (hn (w s)))
    (fun s hs => hasDerivAt_inhomogeneous_weightedNormSq (ht.trans_le hs.1) (hw s hs))
    (fun s hs => mul_nonneg (Real.rpow_nonneg (ht.le.trans hs.1) _) (Real.sqrt_nonneg _))
    hi (fun s hs => inhomogeneous_weightedNormSq_deriv_le (ht.trans_le hs.1) hσ0 hσ1)
  have hx : 0 < x := ht.trans_le htx
  rw [weighted_sqrt_eq a N w hx, weighted_sqrt_eq a N w ht] at h
  have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le (kappa a))
  have hxprod : x ^ kappa a * x ^ (-kappa a) = 1 := by
    rw [← Real.rpow_add hx]
    simp
  have htratio : x ^ kappa a * t ^ (-kappa a) = (x / t) ^ kappa a := by
    rw [Real.div_rpow hx.le ht.le, Real.rpow_neg ht.le]
    ring
  simp only [mul_add, ← mul_assoc] at hh
  rw [hxprod, htratio, one_mul] at hh
  exact hh

end SineBetaBKT.FiniteEnergy
