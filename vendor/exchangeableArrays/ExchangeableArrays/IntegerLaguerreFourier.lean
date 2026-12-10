import ExchangeableArrays.IntegerLaguerreEntries
import ExchangeableArrays.ShiftedFourierIntegrals
import DistinguishedPainleve.WinnEntry

/-! Scalar Cauchy Fourier moments and the finite Laguerre entries in (43).
The Winn identity supplies the unshifted entry. The differentiated Fourier phase
then supplies all shifts in the strict moment range. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace ExchangeableArrays

/-- The scalar Fourier weight before scaling time by the matrix rank. -/
def integerLaguerreFourierWeight (d : ℕ) (t x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) / (1 + (x : ℂ)^2)^(d + 1)

/-- The common scalar Fourier factor for all shifted entries. -/
def integerLaguerreFourierScale (d : ℕ) : ℂ :=
  (Real.pi : ℂ) / ((2 : ℂ)^(2 * d) * (d.factorial : ℂ))

private theorem complex_bracket_eq_ofReal (x : ℝ) :
    1 + (x : ℂ)^2 = ((1 + x^2 : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem complex_bracket_ne_zero (x : ℝ) : 1 + (x : ℂ)^2 ≠ 0 := by
  rw [complex_bracket_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

@[fun_prop] theorem continuous_integerLaguerreFourierWeight (d : ℕ) (t : ℝ) :
    Continuous (integerLaguerreFourierWeight d t) := by
  unfold integerLaguerreFourierWeight
  exact Continuous.div (by fun_prop) (by fun_prop)
    (fun x => pow_ne_zero _ (complex_bracket_ne_zero x))

private theorem norm_integerLaguerreFourierWeight (d : ℕ) (t x : ℝ) :
    ‖integerLaguerreFourierWeight d t x‖ = 1 / (1 + x^2)^(d+1) := by
  rw [integerLaguerreFourierWeight, norm_div, norm_fourierPhase, norm_pow,
    complex_bracket_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem norm_integerLaguerreFourierPower (d m : ℕ) (t x : ℝ) :
    ‖((x : ℂ)-Complex.I)^m * integerLaguerreFourierWeight d t x‖ =
      (1+x^2)^(-((d : ℝ)+1-(m : ℝ)/2)) := by
  have hb : 0 < 1 + x^2 := by positivity
  rw [norm_mul, norm_pow, norm_ofReal_sub_I, norm_integerLaguerreFourierWeight,
    ← Real.rpow_natCast _ m, ← Real.rpow_mul hb.le, ← Real.rpow_natCast _ (d+1)]
  rw [one_div ((1+x^2)^((d+1 : ℕ) : ℝ)), ← Real.rpow_neg hb.le, ← Real.rpow_add hb]
  push_cast
  congr 1
  ring

/-- Shifted scalar powers are integrable through the strict scalar moment budget. -/
theorem integrable_integerLaguerreFourierPower (d m : ℕ) (t : ℝ)
    (hm : m < 2*d+1) :
    Integrable (fun x : ℝ => ((x : ℂ)-Complex.I)^m * integerLaguerreFourierWeight d t x) := by
  have hm' : (m : ℝ) < 2*(d : ℝ)+1 := by exact_mod_cast hm
  refine (integrable_one_add_sq_rpow (a := (d : ℝ)+1-(m : ℝ)/2)
    (by linarith)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    fun_prop
  · exact ae_of_all _ fun x => (norm_integerLaguerreFourierPower d m t x).le

private def fourierPower (d m : ℕ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ)-Complex.I)^m * integerLaguerreFourierWeight d t x

private theorem continuous_fourierPower (d m : ℕ) (hm : m < 2*d+1) :
    Continuous (fourierPower d m) := by
  have h := continuous_integral_fourier_mul (x := fun x : ℝ => x) measurable_id
    (integrable_integerLaguerreFourierPower d m 0 hm)
  convert h using 1
  funext t
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [integerLaguerreFourierWeight, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, div_eq_mul_inv]
  ring

private theorem hasDerivAt_fourierPower (d m : ℕ) (t : ℝ) (hm : m+1 < 2*d+1) :
    HasDerivAt (fourierPower d m) (fourierPower d m t - Complex.I * fourierPower d (m+1) t) t := by
  let F (u x : ℝ) := ((x : ℂ)-Complex.I)^m * integerLaguerreFourierWeight d u x
  let D (u x : ℝ) := (-Complex.I * (x : ℂ)) * F u x
  have hi (u : ℝ) : Integrable (F u) := integrable_integerLaguerreFourierPower d m u (by omega)
  have hmeas (u : ℝ) : AEStronglyMeasurable (D u) volume :=
    ((by fun_prop : Continuous (fun x : ℝ => -Complex.I * (x : ℂ))).aestronglyMeasurable).mul
      (hi u).aestronglyMeasurable
  have hbound : ∀ᵐ x, ∀ u ∈ (univ : Set ℝ), ‖D u x‖ ≤
      ‖((x : ℂ)-Complex.I)^(m+1) * integerLaguerreFourierWeight d 0 x‖ := by
    refine ae_of_all _ fun x u _ => ?_
    have hx : ‖(x : ℂ)‖ ≤ ‖(x : ℂ)-Complex.I‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        Complex.abs_re_le_norm ((x : ℂ)-Complex.I)
    let b := ‖(x : ℂ) - Complex.I‖
    calc
      ‖D u x‖ = ‖(x : ℂ)‖ * (b^m * ‖integerLaguerreFourierWeight d u x‖) := by
        simp [D, F, b, norm_pow]
      _ ≤ b * (b^m * ‖integerLaguerreFourierWeight d u x‖) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      _ = _ := by
        rw [norm_mul, norm_pow, pow_succ', norm_integerLaguerreFourierWeight,
          norm_integerLaguerreFourierWeight, mul_assoc]
  have hdiff : ∀ᵐ x, ∀ u ∈ (univ : Set ℝ), HasDerivAt (fun v => F v x) (D u x) u := by
    refine ae_of_all _ fun x u _ => ?_
    have hphase := ((((hasDerivAt_id u).ofReal_comp.const_mul (-Complex.I)).mul_const
      (x : ℂ)).cexp)
    have h := ((hphase.div_const ((1 + (x : ℂ)^2)^(d+1))).const_mul
      (((x : ℂ)-Complex.I)^m))
    convert h using 1 <;> dsimp [D, F, integerLaguerreFourierWeight]
    all_goals ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (s := univ) Filter.univ_mem (Eventually.of_forall fun u => (hi u).aestronglyMeasurable)
    (hi t) (hmeas t) hbound (integrable_integerLaguerreFourierPower d (m+1) 0 hm).norm hdiff).2
  have heq : D t = fun x => F t x - Complex.I *
      (((x : ℂ)-Complex.I)^(m+1) * integerLaguerreFourierWeight d t x) := by
    funext x
    have hx : -Complex.I * (x : ℂ) = 1 - Complex.I * ((x : ℂ) - Complex.I) := by
      linear_combination -Complex.I_mul_I
    dsimp only [D, F]
    rw [hx, pow_succ']
    ring
  rw [heq, integral_sub (hi t) ((integrable_integerLaguerreFourierPower d (m+1) t hm).const_mul _),
    integral_const_mul] at h
  exact h

private def gammaMonomial (k : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ)^k * Complex.exp (-(x : ℂ))

private theorem integrableOn_gammaMonomial (k : ℕ) :
    IntegrableOn (gammaMonomial k) (Ioi 0) := by
  have hk : 0 < ((k : ℂ)+1).re := by simp; positivity
  change IntegrableOn (fun x : ℝ => (x : ℂ)^k * Complex.exp (-(x : ℂ))) (Ioi 0)
  simpa [Complex.cpow_natCast, Complex.ofReal_exp, mul_comm] using
    Complex.GammaIntegral_convergent hk

private theorem integral_gammaMonomial (k : ℕ) :
    (∫ x in Ioi 0, gammaMonomial k x) = (k.factorial : ℂ) := by
  have hk : 0 < ((k : ℂ)+1).re := by simp; positivity
  rw [← Complex.Gamma_nat_eq_factorial, Complex.Gamma_eq_integral hk, Complex.GammaIntegral]
  simp [gammaMonomial, Complex.cpow_natCast, Complex.ofReal_exp, mul_comm]

private theorem integral_laguerreGammaPolynomial (d : ℕ) (t : ℂ) :
    (∫ y in Ioi (0 : ℝ), ((y : ℂ)+2*t)^d * (y : ℂ)^d * Complex.exp (-(y : ℂ))) =
      (d.factorial : ℂ) * (integerLaguerrePolynomial d ((d : ℂ)+1)).eval t := by
  let c (k : Fin (d+1)) : ℂ := (d.choose k.val : ℂ) * (2*t)^k.val
  have hexpand (y : ℝ) :
      ((y : ℂ)+2*t)^d * (y : ℂ)^d * Complex.exp (-(y : ℂ)) =
        ∑ k : Fin (d+1), c k * gammaMonomial (d+(d-k.val)) y := by
    rw [add_comm (y : ℂ), add_pow, ← Fin.sum_univ_eq_sum_range,
      Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [c, gammaMonomial, pow_add]
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun k _ => (integrableOn_gammaMonomial _).const_mul _),
    eval_integerLaguerrePolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, integral_gammaMonomial]
  have hk := factorial_mul_ascPochhammer ℂ d (d-k.val)
  change (d.factorial : ℂ) * laguerreRising ((d : ℂ)+1) (d-k.val) = _ at hk
  rw [show (d.factorial : ℂ) * ((d.choose k.val : ℂ) *
      laguerreRising ((d : ℂ)+1) (d-k.val) * (2*t)^k.val) =
      c k * ((d.factorial : ℂ) * laguerreRising ((d : ℂ)+1) (d-k.val)) by
    dsimp [c]
    ring, hk]

private theorem fourierPower_zero_eq (d : ℕ) (t : ℝ) (ht : 0 < t) :
    fourierPower d 0 t = integerLaguerreFourierScale d * integerLaguerrePhi d 0 (t : ℂ) := by
  have hd : (0 : ℝ) < (d : ℝ)+1 := by positivity
  have h := DistinguishedPainleve.winnEntry ((d : ℂ)+1) ((d : ℂ)+1) t
    (by simpa using hd) (by simpa using hd) (by simp; linarith : _) ht
  have hphase :
      (∫ x : ℝ, integerLaguerreFourierWeight d t x) =
        ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) /
          ((1 + Complex.I * (x : ℂ)) ^ ((d : ℂ)+1) *
            (1 - Complex.I * (x : ℂ)) ^ ((d : ℂ)+1)) := by
    rw [← integral_neg_eq_self (integerLaguerreFourierWeight d t) volume]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    have hc := Complex.cpow_natCast (1 + Complex.I * (x : ℂ)) (d+1)
    have hc' := Complex.cpow_natCast (1 - Complex.I * (x : ℂ)) (d+1)
    push_cast at hc hc'
    dsimp only
    rw [hc, hc', ← mul_pow]
    have hden : (1 + Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ)) =
        1 + (x : ℂ)^2 := by
      linear_combination -((x : ℂ)^2) * Complex.I_mul_I
    simp [integerLaguerreFourierWeight, hden]
  have hp : (1 : ℂ)-((d : ℂ)+1)-((d : ℂ)+1) = -((2*d+1 : ℕ) : ℂ) := by
    push_cast
    ring
  simp only [add_sub_cancel_right, Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial,
    hp, Complex.cpow_neg, pow_succ, integral_laguerreGammaPolynomial] at h
  simp only [fourierPower, pow_zero, one_mul]
  rw [hphase, h, integerLaguerreFourierScale, integerLaguerrePhi, Nat.cast_zero, sub_zero]
  have hf : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp

private theorem fourierPower_eq_of_pos (d m : ℕ) (t : ℝ) (ht : 0 < t) (hm : m < 2*d+1) :
    fourierPower d m t =
      integerLaguerreFourierScale d * (-2 * Complex.I)^m * integerLaguerrePhi d m (t : ℂ) := by
  induction m generalizing t with
  | zero =>
    simpa only [pow_zero, mul_one] using fourierPower_zero_eq d t ht
  | succ m ih =>
    have heq : fourierPower d m =ᶠ[𝓝 t] fun u =>
        integerLaguerreFourierScale d * (-2 * Complex.I)^m *
          integerLaguerrePhi d m (u : ℂ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact ih u hu (by omega)
    have h₁ := hasDerivAt_fourierPower d m t hm
    have h₂ := ((hasDerivAt_integerLaguerrePhi d m (t : ℂ)).comp_ofReal).const_mul
      (integerLaguerreFourierScale d * (-2 * Complex.I)^m)
    have h := h₁.unique (h₂.congr_of_eventuallyEq heq)
    rw [ih t ht (by omega : m < 2*d+1)] at h
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [pow_succ]
    linear_combination -h +
      2 * integerLaguerreFourierScale d * (-2 * Complex.I)^m *
        integerLaguerrePhi d (m+1) (t : ℂ) * Complex.I_mul_I

/-- The scalar shifted Fourier integral equals the Laguerre entry, including the
right endpoint. The phase factor converts the shifted power to the shift in (43). -/
theorem integral_integerLaguerreFourierPower_eq (d m : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hm : m < 2*d+1) :
    (∫ x : ℝ, ((x : ℂ)-Complex.I)^m * integerLaguerreFourierWeight d t x) =
      integerLaguerreFourierScale d * (-2 * Complex.I)^m * integerLaguerrePhi d m (t : ℂ) := by
  let g (u : ℝ) := integerLaguerreFourierScale d * (-2 * Complex.I)^m *
    integerLaguerrePhi d m (u : ℂ)
  have heq : EqOn (fourierPower d m) g (Ioi 0) :=
    fun u hu => fourierPower_eq_of_pos d m u hu hm
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    exact (((hasDerivAt_integerLaguerrePhi d m (u : ℂ)).comp_ofReal).const_mul _).continuousAt
  apply heq.closure (continuous_fourierPower d m hm) hg
  rwa [closure_Ioi]

/-- The rank-scaled form used in the finite Hankel determinant. -/
theorem integral_integerLaguerreFourierPower_eq_entry (N d m : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hm : m < 2*d+1) :
    (∫ x : ℝ, ((x : ℂ)-Complex.I)^m * integerLaguerreFourierWeight d (t/(N : ℝ)) x) =
      integerLaguerreFourierScale d * (-2 * Complex.I)^m * integerLaguerreEntry N d m (t : ℂ) := by
  rw [integral_integerLaguerreFourierPower_eq d m _ (by positivity) hm,
    Complex.ofReal_div, Complex.ofReal_natCast, integerLaguerreEntry]

end ExchangeableArrays
