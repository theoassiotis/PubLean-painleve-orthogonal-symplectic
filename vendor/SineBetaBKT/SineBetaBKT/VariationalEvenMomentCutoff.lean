module

public import SineBetaBKT.VariationalFourthMoment
public import MatrixBougerol.ScalarFiniteDriverContinuousIto

/-! Bounded smooth polynomial cutoffs for moment production without a priori
state moments. The canonical Itô adapter is kept separate from the checked
L² and L⁴ estimates. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators

namespace SineBetaBKT.VariationalEvenMomentCutoff

/-- A bounded approximation to the even power `x^(2m)`. -/
def powerCutoff (p : ℕ) (ε x : ℝ) : ℝ := x^p/(1+ε*x^p)

def powerCutoffDeriv (p : ℕ) (ε x : ℝ) : ℝ :=
  (p : ℝ)*x^(p-1)/(1+ε*x^p)^2

def powerCutoffSecond (p : ℕ) (ε x : ℝ) : ℝ :=
  (p : ℝ)*(p-1)*x^(p-2)/(1+ε*x^p)^2-
    2*ε*(p : ℝ)^2*(x^(p-1)*x^(p-1))/(1+ε*x^p)^3

lemma even_power_nonneg (m : ℕ) (x : ℝ) : 0 ≤ x^(2*m) := by
  rw [pow_mul]
  positivity

lemma cutoff_denominator_pos (m : ℕ) (ε x : ℝ) (hε : 0 ≤ ε) :
    0 < 1+ε*x^(2*m) := by have := even_power_nonneg m x; positivity

lemma powerCutoff_nonneg (m : ℕ) (ε x : ℝ) (hε : 0 ≤ ε) :
    0 ≤ powerCutoff (2*m) ε x :=
  div_nonneg (even_power_nonneg m x) (cutoff_denominator_pos m ε x hε).le

lemma powerCutoff_le_power (m : ℕ) (ε x : ℝ) (hε : 0 ≤ ε) :
    powerCutoff (2*m) ε x ≤ x^(2*m) := by
  apply div_le_self (even_power_nonneg m x)
  have := mul_nonneg hε (even_power_nonneg m x)
  linarith

lemma powerCutoff_le_inv (m : ℕ) (ε x : ℝ) (hε : 0 < ε) :
    powerCutoff (2*m) ε x ≤ ε⁻¹ := by
  unfold powerCutoff
  apply (div_le_iff₀ (cutoff_denominator_pos m ε x hε.le)).mpr
  rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  linarith [inv_pos.mpr hε]

lemma powerCutoff_contDiff (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ContDiff ℝ ⊤ (powerCutoff (2*m) ε) := by
  exact (contDiff_id.pow _).div
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow _)))
    (fun x => (cutoff_denominator_pos m ε x hε).ne')

lemma powerCutoff_hasDerivAt (m : ℕ) (ε x : ℝ) (hε : 0 ≤ ε) :
    HasDerivAt (powerCutoff (2*m) ε) (powerCutoffDeriv (2*m) ε x) x := by
  have hn := (hasDerivAt_id x).pow (2*m)
  have hd := (hasDerivAt_const x (1 : ℝ)).add (hn.const_mul ε)
  convert hn.div hd (cutoff_denominator_pos m ε x hε).ne' using 1
  · rfl
  · unfold powerCutoffDeriv
    simp only [Pi.pow_apply, Pi.add_apply, id_eq, mul_one, zero_add]
    field_simp [(cutoff_denominator_pos m ε x hε).ne']
    ring

lemma powerCutoffDeriv_hasDerivAt (m : ℕ) (hm : 1 ≤ m) (ε x : ℝ) (hε : 0 ≤ ε) :
    HasDerivAt (powerCutoffDeriv (2*m) ε) (powerCutoffSecond (2*m) ε x) x := by
  have hn := ((hasDerivAt_id x).pow (2*m-1)).const_mul (2*m : ℝ)
  have hd := ((hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_id x).pow (2*m)).const_mul ε)).pow 2
  have hne := pow_ne_zero 2 (cutoff_denominator_pos m ε x hε).ne'
  have hsub : 2*m-1-1 = 2*m-2 := by omega
  have hcast : ((2*m-1 : ℕ) : ℝ) = (2*m : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
    norm_num
  convert hn.div hd hne using 1
  · norm_cast
  · unfold powerCutoffSecond
    rw [hsub, hcast]
    push_cast
    simp only [Pi.pow_apply, Pi.add_apply, id_eq, mul_one, zero_add, pow_one]
    field_simp [(cutoff_denominator_pos m ε x hε).ne']


lemma powerCutoff_tendsto (m : ℕ) (x : ℝ) :
    Tendsto (fun n : ℕ => powerCutoff (2*m) (1/((n : ℝ)+1)) x) atTop (𝓝 (x^(2*m))) := by
  have hε : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hd := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).add (hε.mul_const (x^(2*m)))
  have hh := (tendsto_const_nhds (x := x^(2*m)) (f := atTop)).div hd (show (1 : ℝ)+0*x^(2*m) ≠ 0 by simp)
  simp only [zero_mul, add_zero, div_one] at hh
  convert hh using 1
  funext n
  rfl

lemma norm_powerCutoffDeriv (m : ℕ) (ε x : ℝ) (_hε : 0 ≤ ε) :
    ‖powerCutoffDeriv (2*m) ε x‖ = (2*m : ℝ)*|x|^(2*m-1)/(1+ε*x^(2*m))^2 := by
  unfold powerCutoffDeriv
  rw [norm_div, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  push_cast
  rfl

lemma abs_even_power (m : ℕ) (x : ℝ) : |x|^(2*m) = x^(2*m) := by
  rw [← abs_pow, abs_of_nonneg (even_power_nonneg m x)]

/-- The key state-linear part is controlled by the cutoff itself, uniformly
in its regularization parameter. -/
lemma norm_mul_powerCutoffDeriv_le (m : ℕ) (hm : 1 ≤ m) (ε x : ℝ) (hε : 0 ≤ ε) :
    ‖x*powerCutoffDeriv (2*m) ε x‖ ≤ (2*m : ℝ)*powerCutoff (2*m) ε x := by
  have hd := cutoff_denominator_pos m ε x hε
  have hd1 : 1 ≤ 1+ε*x^(2*m) := by have := mul_nonneg hε (even_power_nonneg m x); linarith
  have hp : |x| * |x|^(2*m-1) = x^(2*m) := by
    rw [← pow_succ']
    convert abs_even_power m x using 1; congr 1; omega
  rw [norm_mul, Real.norm_eq_abs, norm_powerCutoffDeriv m ε x hε]
  calc
    _ = ((2*m : ℝ)*(|x| * |x|^(2*m-1)))/(1+ε*x^(2*m))^2 := by ring
    _ = (2*m : ℝ)*x^(2*m)/(1+ε*x^(2*m))^2 := by rw [hp]
    _ ≤ (2*m : ℝ)*x^(2*m)/(1+ε*x^(2*m)) := by
      apply div_le_div_of_nonneg_left (mul_nonneg (by positivity) (even_power_nonneg m x)) hd
      nlinarith only [hd1]
    _ = _ := by unfold powerCutoff; ring


lemma norm_powerCutoffSecond_le (m : ℕ) (hm : 1 ≤ m) (ε x : ℝ) (hε : 0 ≤ ε) :
    ‖powerCutoffSecond (2*m) ε x‖ ≤
      3*(2*m : ℝ)^2*|x|^(2*m-2)/(1+ε*x^(2*m))^2 := by
  let d := 1+ε*x^(2*m)
  have hd : 0 < d := cutoff_denominator_pos m ε x hε
  have hq : 0 ≤ (2*m : ℝ)-1 := by
    have hh : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hp : |x|^(2*m-1)*|x|^(2*m-1) = |x|^(2*m-2)*x^(2*m) := by
    rw [← abs_even_power m x, ← pow_add, ← pow_add]
    congr 1
    omega
  have hnorm : ‖powerCutoffSecond (2*m) ε x‖ ≤
      (2*m : ℝ)*((2*m : ℝ)-1)*|x|^(2*m-2)/d^2+
        2*ε*(2*m : ℝ)^2*(|x|^(2*m-1)*|x|^(2*m-1))/d^3 := by
    have hh := norm_sub_le ((2*m : ℝ)*((2*m : ℝ)-1)*x^(2*m-2)/d^2)
      (2*ε*(2*m : ℝ)^2*(x^(2*m-1)*x^(2*m-1))/d^3)
    simpa only [powerCutoffSecond, d, norm_div, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
      abs_of_nonneg hε, abs_of_nonneg (by positivity : 0 ≤ (2*m : ℝ)),
      abs_of_nonneg hq, abs_of_pos (cutoff_denominator_pos m ε x hε),
      Nat.cast_mul, Nat.cast_ofNat, abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m)] using hh
  have hratio : ε*x^(2*m)/d ≤ 1 := by
    apply (div_le_one hd).mpr
    dsimp only [d]
    linarith
  have hfactor : 0 ≤ 2*(2*m : ℝ)^2*|x|^(2*m-2)/d^2 := by positivity
  have hterm : 2*ε*(2*m : ℝ)^2*(|x|^(2*m-1)*|x|^(2*m-1))/d^3 ≤
      2*(2*m : ℝ)^2*|x|^(2*m-2)/d^2 := by
    calc
      _ = (2*(2*m : ℝ)^2*|x|^(2*m-2)/d^2)*(ε*x^(2*m)/d) := by
        rw [hp]
        field_simp
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio hfactor
  have hfirst : (2*m : ℝ)*((2*m : ℝ)-1)*|x|^(2*m-2)/d^2 ≤
      (2*m : ℝ)^2*|x|^(2*m-2)/d^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [show (0 : ℝ) ≤ 2*m by positivity]
  calc
    _ ≤ (2*m : ℝ)^2*|x|^(2*m-2)/d^2+2*(2*m : ℝ)^2*|x|^(2*m-2)/d^2 :=
      hnorm.trans (add_le_add hfirst hterm)
    _ = _ := by dsimp only [d]; ring


lemma norm_sq_mul_powerCutoffSecond_le (m : ℕ) (hm : 1 ≤ m) (ε x : ℝ) (hε : 0 ≤ ε) :
    ‖x^2*powerCutoffSecond (2*m) ε x‖ ≤ 3*(2*m : ℝ)^2*powerCutoff (2*m) ε x := by
  have hd := cutoff_denominator_pos m ε x hε
  have hd1 : 1 ≤ 1+ε*x^(2*m) := by have := mul_nonneg hε (even_power_nonneg m x); linarith
  have hp : x^2*|x|^(2*m-2) = x^(2*m) := by
    rw [← sq_abs, ← pow_add]
    convert abs_even_power m x using 1; congr 1; omega
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ x^2*(3*(2*m : ℝ)^2*|x|^(2*m-2)/(1+ε*x^(2*m))^2) :=
      mul_le_mul_of_nonneg_left (norm_powerCutoffSecond_le m hm ε x hε) (sq_nonneg x)
    _ = (3*(2*m : ℝ)^2*x^(2*m))/(1+ε*x^(2*m))^2 := by
      calc
        _ = (3*(2*m : ℝ)^2*(x^2*|x|^(2*m-2)))/(1+ε*x^(2*m))^2 := by ring
        _ = _ := by rw [hp]
    _ ≤ (3*(2*m : ℝ)^2*x^(2*m))/(1+ε*x^(2*m)) := by
      apply div_le_div_of_nonneg_left (mul_nonneg (by positivity) (even_power_nonneg m x)) hd
      nlinarith only [hd1]
    _ = _ := by unfold powerCutoff; ring

lemma cutoff_denominator_sq_ge_one (m : ℕ) (ε x : ℝ) (hε : 0 ≤ ε) :
    1 ≤ (1+ε*x^(2*m))^2 := by
  have hh := mul_nonneg hε (even_power_nonneg m x)
  nlinarith only [hh, sq_nonneg (ε*x^(2*m))]

lemma norm_powerCutoffDeriv_le_unregularized (m : ℕ) (ε x : ℝ) (hε : 0 ≤ ε) :
    ‖powerCutoffDeriv (2*m) ε x‖ ≤ (2*m : ℝ)*|x|^(2*m-1) := by
  rw [norm_powerCutoffDeriv m ε x hε]
  exact div_le_self (by positivity) (cutoff_denominator_sq_ge_one m ε x hε)

lemma norm_powerCutoffSecond_le_unregularized (m : ℕ) (hm : 1 ≤ m) (ε x : ℝ) (hε : 0 ≤ ε) :
    ‖powerCutoffSecond (2*m) ε x‖ ≤ 3*(2*m : ℝ)^2*|x|^(2*m-2) :=
  (norm_powerCutoffSecond_le m hm ε x hε).trans
    (div_le_self (by positivity) (cutoff_denominator_sq_ge_one m ε x hε))

/-- Additive drift forcing is absorbed with its matching even power. -/
lemma norm_powerCutoffDeriv_mul_le (m : ℕ) (hm : 1 ≤ m) (ε x b : ℝ) (hε : 0 ≤ ε) :
    ‖powerCutoffDeriv (2*m) ε x*b‖ ≤
      (2*m : ℝ)*(powerCutoff (2*m) ε x+|b|^(2*m)) := by
  by_cases hb : |b| ≤ |x|
  · calc
      _ = ‖powerCutoffDeriv (2*m) ε x‖*|b| := by simp only [norm_mul, Real.norm_eq_abs]
      _ ≤ ‖powerCutoffDeriv (2*m) ε x‖*|x| := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = ‖x*powerCutoffDeriv (2*m) ε x‖ := by simp only [norm_mul, Real.norm_eq_abs, mul_comm]
      _ ≤ (2*m : ℝ)*powerCutoff (2*m) ε x := norm_mul_powerCutoffDeriv_le m hm ε x hε
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [pow_nonneg (abs_nonneg b) (2*m)]
  · have hx := (le_of_not_ge hb : |x| ≤ |b|)
    calc
      _ = ‖powerCutoffDeriv (2*m) ε x‖*|b| := by simp only [norm_mul, Real.norm_eq_abs]
      _ ≤ ((2*m : ℝ)*|x|^(2*m-1))*|b| :=
        mul_le_mul_of_nonneg_right (norm_powerCutoffDeriv_le_unregularized m ε x hε) (abs_nonneg b)
      _ ≤ ((2*m : ℝ)*|b|^(2*m-1))*|b| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity)) (abs_nonneg b)
      _ = (2*m : ℝ)*|b|^(2*m) := by
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [powerCutoff_nonneg m ε x hε]

/-- Additive diffusion forcing is absorbed with the same matching even power. -/
lemma norm_powerCutoffSecond_mul_sq_le (m : ℕ) (hm : 1 ≤ m) (ε x b : ℝ) (hε : 0 ≤ ε) :
    ‖powerCutoffSecond (2*m) ε x*b^2‖ ≤
      3*(2*m : ℝ)^2*(powerCutoff (2*m) ε x+|b|^(2*m)) := by
  by_cases hb : |b| ≤ |x|
  · calc
      _ = ‖powerCutoffSecond (2*m) ε x‖*|b|^2 := by simp only [norm_mul, norm_pow, Real.norm_eq_abs]
      _ ≤ ‖powerCutoffSecond (2*m) ε x‖*|x|^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg b) hb 2) (norm_nonneg _)
      _ = ‖x^2*powerCutoffSecond (2*m) ε x‖ := by simp only [norm_mul, norm_pow, Real.norm_eq_abs, mul_comm]
      _ ≤ 3*(2*m : ℝ)^2*powerCutoff (2*m) ε x := norm_sq_mul_powerCutoffSecond_le m hm ε x hε
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [pow_nonneg (abs_nonneg b) (2*m)]
  · have hx := (le_of_not_ge hb : |x| ≤ |b|)
    calc
      _ = ‖powerCutoffSecond (2*m) ε x‖*|b|^2 := by simp only [norm_mul, norm_pow, Real.norm_eq_abs]
      _ ≤ (3*(2*m : ℝ)^2*|x|^(2*m-2))*|b|^2 :=
        mul_le_mul_of_nonneg_right (norm_powerCutoffSecond_le_unregularized m hm ε x hε) (sq_nonneg _)
      _ ≤ (3*(2*m : ℝ)^2*|b|^(2*m-2))*|b|^2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity)) (sq_nonneg _)
      _ = 3*(2*m : ℝ)^2*|b|^(2*m) := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [powerCutoff_nonneg m ε x hε]


lemma lower_power_le_one_add (a : ℝ) (ha : 0 ≤ a) (r q : ℕ) (hrq : r ≤ q) :
    a^r ≤ 1+a^q := by
  by_cases ha1 : a ≤ 1
  · exact (pow_le_one₀ ha ha1).trans (le_add_of_nonneg_right (pow_nonneg ha q))
  · exact (pow_le_pow_right₀ (le_of_not_ge ha1) hrq).trans (le_add_of_nonneg_left zero_le_one)

lemma regularized_lower_power_le (m r : ℕ) (hr : r ≤ 2*m) (ε x : ℝ) (hε : 0 < ε) :
    |x|^r/(1+ε*x^(2*m))^2 ≤ 1+ε⁻¹ := by
  have hd := cutoff_denominator_pos m ε x hε.le
  have hd1 : 1 ≤ 1+ε*x^(2*m) := by have := mul_nonneg hε.le (even_power_nonneg m x); linarith
  have hp : |x|^r ≤ 1+x^(2*m) := by simpa only [abs_even_power] using lower_power_le_one_add |x| (abs_nonneg x) r (2*m) hr
  calc
    _ ≤ (1+x^(2*m))/(1+ε*x^(2*m))^2 := div_le_div_of_nonneg_right hp (sq_nonneg _)
    _ ≤ (1+x^(2*m))/(1+ε*x^(2*m)) := by
      apply div_le_div_of_nonneg_left (by have := even_power_nonneg m x; positivity) hd
      nlinarith only [hd1]
    _ = 1/(1+ε*x^(2*m))+powerCutoff (2*m) ε x := by unfold powerCutoff; ring
    _ ≤ 1+ε⁻¹ := add_le_add (div_le_self zero_le_one hd1) (powerCutoff_le_inv m ε x hε)

lemma norm_powerCutoffDeriv_bound (m : ℕ) (ε x : ℝ) (hε : 0 < ε) :
    ‖powerCutoffDeriv (2*m) ε x‖ ≤ (2*m : ℝ)*(1+ε⁻¹) := by
  rw [norm_powerCutoffDeriv m ε x hε.le, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (regularized_lower_power_le m (2*m-1) (by omega) ε x hε) (by positivity)

lemma norm_powerCutoffSecond_bound (m : ℕ) (hm : 1 ≤ m) (ε x : ℝ) (hε : 0 < ε) :
    ‖powerCutoffSecond (2*m) ε x‖ ≤ 3*(2*m : ℝ)^2*(1+ε⁻¹) := by
  apply (norm_powerCutoffSecond_le m hm ε x hε.le).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (regularized_lower_power_le m (2*m-2) (by omega) ε x hε) (by positivity)


/-- Drift growth of a linear SDE produces a uniform-in-cutoff generator bound. -/
lemma norm_cutoff_drift_growth (m : ℕ) (hm : 1 ≤ m) (ε x d b M : ℝ)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hd : ‖d‖ ≤ M*‖x‖+‖b‖) :
    ‖powerCutoffDeriv (2*m) ε x*d‖ ≤
      (2*m : ℝ)*(M+1)*powerCutoff (2*m) ε x+(2*m : ℝ)*|b|^(2*m) := by
  have hg := norm_mul_powerCutoffDeriv_le m hm ε x hε
  have hb := norm_powerCutoffDeriv_mul_le m hm ε x b hε
  have hh := mul_le_mul_of_nonneg_left hd (norm_nonneg (powerCutoffDeriv (2*m) ε x))
  have hhM := mul_le_mul_of_nonneg_left hg hM
  simp only [norm_mul, Real.norm_eq_abs] at hh hg hb hhM ⊢
  nlinarith only [hh, hb, hhM]

/-- The diffusion part has the same matching forcing power. -/
lemma norm_cutoff_diffusion_growth (m : ℕ) (hm : 1 ≤ m) (ε x k c M : ℝ)
    (hε : 0 ≤ ε) (hk : ‖k‖ ≤ M*‖x‖+‖c‖) :
    ‖powerCutoffSecond (2*m) ε x*k^2‖ ≤
      6*(2*m : ℝ)^2*(M^2+1)*powerCutoff (2*m) ε x+6*(2*m : ℝ)^2*|c|^(2*m) := by
  have hk2 := SineBetaBKT.VariationalFourthMoment.norm_linear_growth_sq x k M ‖c‖ hk
  have hg := norm_sq_mul_powerCutoffSecond_le m hm ε x hε
  have hc := norm_powerCutoffSecond_mul_sq_le m hm ε x c hε
  have hh := mul_le_mul_of_nonneg_left hk2 (norm_nonneg (powerCutoffSecond (2*m) ε x))
  have hhM := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*M^2 by positivity)
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, sq_abs] at hh hg hc hhM ⊢
  nlinarith only [hh, hc, hhM]

/-- For each fixed cutoff the transformed diffusion has a true L² envelope
in terms of the additive forcing alone. -/
lemma norm_cutoff_noise_growth (m : ℕ) (hm : 1 ≤ m) (ε x k c M : ℝ)
    (hε : 0 < ε) (hM : 0 ≤ M) (hk : ‖k‖ ≤ M*‖x‖+‖c‖) :
    ‖powerCutoffDeriv (2*m) ε x*k‖ ≤
      M*(2*m : ℝ)*ε⁻¹+(2*m : ℝ)*(1+ε⁻¹)*‖c‖ := by
  have hg := norm_mul_powerCutoffDeriv_le m hm ε x hε.le
  have hgb := powerCutoff_le_inv m ε x hε
  have hb := norm_powerCutoffDeriv_bound m ε x hε
  have hh := mul_le_mul_of_nonneg_left hk (norm_nonneg (powerCutoffDeriv (2*m) ε x))
  have hhM := mul_le_mul_of_nonneg_left hg hM
  have hbig := mul_le_mul_of_nonneg_left hgb (show 0 ≤ M*(2*m : ℝ) by positivity)
  have hbc := mul_le_mul_of_nonneg_right hb (norm_nonneg c)
  simp only [norm_mul, Real.norm_eq_abs] at hh hg hhM hb hbc ⊢
  nlinarith only [hh, hhM, hbig, hbc]


lemma powerCutoffDeriv_continuous (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    Continuous (powerCutoffDeriv (2*m) ε) := by
  unfold powerCutoffDeriv
  exact (continuous_const.mul (continuous_id.pow _)).div
    ((continuous_const.add (continuous_const.mul (continuous_id.pow _))).pow 2)
    (fun x => pow_ne_zero 2 (cutoff_denominator_pos m ε x hε).ne')

lemma powerCutoffSecond_continuous (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    Continuous (powerCutoffSecond (2*m) ε) := by
  unfold powerCutoffSecond
  apply Continuous.sub
  · exact ((continuous_const.mul continuous_const).mul (continuous_id.pow _)).div
      ((continuous_const.add (continuous_const.mul (continuous_id.pow _))).pow 2)
      (fun x => pow_ne_zero 2 (cutoff_denominator_pos m ε x hε).ne')
  · exact (((continuous_const.mul continuous_const).mul continuous_const).mul
      ((continuous_id.pow _).mul (continuous_id.pow _))).div
      ((continuous_const.add (continuous_const.mul (continuous_id.pow _))).pow 3)
      (fun x => pow_ne_zero 3 (cutoff_denominator_pos m ε x hε).ne')

end SineBetaBKT.VariationalEvenMomentCutoff
