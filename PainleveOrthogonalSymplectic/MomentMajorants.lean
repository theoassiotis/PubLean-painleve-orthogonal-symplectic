module

public import PainleveOrthogonalSymplectic.Statements
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Scalar majorants for the small-time derivatives and the moment integral. -/

open MeasureTheory Set
open scoped Classical

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private def rhoLogFactor (a x : ℝ) : ℝ :=
  if isNonnegativeInteger a then |Real.log x| else 1

private theorem rhoLogFactor_nonneg (a x : ℝ) : 0 ≤ rhoLogFactor a x := by
  unfold rhoLogFactor
  split_ifs <;> positivity

private theorem measurable_abs_log : Measurable (fun x : ℝ => |Real.log x|) := by
  simpa only [Real.norm_eq_abs] using Real.measurable_log.norm

private theorem measurable_rhoLogFactor (a : ℝ) : Measurable (rhoLogFactor a) := by
  by_cases ha : isNonnegativeInteger a
  · unfold rhoLogFactor
    simp only [ite_eq_left ha]
    exact measurable_abs_log
  · unfold rhoLogFactor
    simp only [ite_eq_right ha]
    exact measurable_const

theorem rho_one_le (a : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ rho a k x := by
  change 1 ≤ 1 + x ^ (a + 1 - (k : ℝ)) * rhoLogFactor a x
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hx _) (rhoLogFactor_nonneg a x))

theorem rho_nonneg (a : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rho a k x :=
  zero_le_one.trans (rho_one_le a k hx)

theorem measurable_rho (a : ℝ) (k : ℕ) : Measurable (rho a k) := by
  change Measurable (fun x : ℝ => 1 + x ^ (a + 1 - (k : ℝ)) * rhoLogFactor a x)
  exact measurable_const.add ((measurable_id.pow_const _).mul (measurable_rhoLogFactor a))

theorem rho_mono_index (a : ℝ) {j k : ℕ} (hjk : j ≤ k) {x : ℝ} (hx : 0 < x)
    (hx₁ : x ≤ 1) : rho a j x ≤ rho a k x := by
  have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  change 1 + x ^ (a + 1 - (j : ℝ)) * rhoLogFactor a x ≤
    1 + x ^ (a + 1 - (k : ℝ)) * rhoLogFactor a x
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (sub_le_sub_left hjk' _))
    (rhoLogFactor_nonneg a x)) 1

private theorem rpow_mul_rhoLogFactor_le (a : ℝ) {t x : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hx₁ : x ≤ 1) :
    x ^ t * rhoLogFactor a x ≤ 1 + 1 / t := by
  by_cases ha : isNonnegativeInteger a
  · have h := (Real.abs_log_mul_self_rpow_lt x t hx hx₁ ht).le
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le t), mul_comm] at h
    simpa only [rhoLogFactor, ite_eq_left ha] using h.trans (le_add_of_nonneg_left zero_le_one)
  · rw [rhoLogFactor, ite_eq_right ha, mul_one]
    exact (Real.rpow_le_one hx.le hx₁ ht.le).trans (le_add_of_nonneg_right (by positivity))

/-- The product estimate (74), with a constant that works for all derivative orders. -/
theorem rho_mul_le {a : ℝ} (ha : -1 < a) (p q : ℕ) {x : ℝ} (hx : 0 < x)
    (hx₁ : x ≤ 1) : rho a p x * rho a q x ≤ (3 + 1 / (a + 1)) * rho a (p + q) x := by
  let l := rhoLogFactor a x
  let P := x ^ (a + 1 - (p : ℝ)) * l
  let Q := x ^ (a + 1 - (q : ℝ)) * l
  let R := x ^ (a + 1 - ((p + q : ℕ) : ℝ)) * l
  have hR : 0 ≤ R := mul_nonneg (Real.rpow_nonneg hx.le _) (rhoLogFactor_nonneg a x)
  have hP : P ≤ R := by
    have h := rho_mono_index a (Nat.le_add_right p q) hx hx₁
    change 1 + P ≤ 1 + R at h
    linarith
  have hQ : Q ≤ R := by
    have h := rho_mono_index a (Nat.le_add_left q p) hx hx₁
    change 1 + Q ≤ 1 + R at h
    linarith
  have hPQ : P * Q = (x ^ (a + 1) * l) * R := by
    dsimp only [P, Q, R]
    calc
      _ = (x ^ (a + 1 - (p : ℝ)) * x ^ (a + 1 - (q : ℝ))) * l ^ 2 := by ring
      _ = (x ^ (a + 1) * x ^ (a + 1 - ((p + q : ℕ) : ℝ))) * l ^ 2 := by
        simp only [← Real.rpow_add hx]
        congr 2
        push_cast
        ring
      _ = _ := by ring
  have hbound : P * Q ≤ (1 + 1 / (a + 1)) * R := by
    rw [hPQ]
    exact mul_le_mul_of_nonneg_right (rpow_mul_rhoLogFactor_le a (by linarith) hx hx₁) hR
  change (1 + P) * (1 + Q) ≤ (3 + 1 / (a + 1)) * (1 + R)
  linarith only [hP, hQ, hbound, div_nonneg zero_le_one (show 0 ≤ a + 1 by linarith)]

private theorem abs_log_le_rpow_neg_div {x e : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (he : 0 < e) : |Real.log x| ≤ x ^ (-e) / e := by
  have h : -(x ^ (-e) / e) ≤ Real.log x := by
    simpa only [neg_div] using Real.neg_rpow_div_le_log hx.le he
  rw [abs_of_nonpos (Real.log_nonpos hx.le hx₁)]
  simpa only [neg_neg] using neg_le_neg h

/-- An integrable power remains integrable at zero after one logarithmic factor. -/
theorem intervalIntegrable_rpow_mul_abs_log {s δ : ℝ} (hs : -1 < s)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IntervalIntegrable (fun x : ℝ => x ^ s * |Real.log x|) volume 0 δ := by
  let e := (s + 1) / 2
  have he : 0 < e := by dsimp [e]; linarith
  have hs' : -1 < s - e := by dsimp [e]; linarith
  have hI : IntervalIntegrable (fun x : ℝ => x ^ (s - e) / e) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' hs').div_const _
  refine hI.mono_fun' ((measurable_id.pow_const s).mul measurable_abs_log).aestronglyMeasurable ?_
  rw [uIoc_of_le hδ]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  have hpos : 0 ≤ x ^ s := Real.rpow_nonneg hx.1.le _
  have h := abs_log_le_rpow_neg_div hx.1 (hx.2.trans hδ₁) he
  rw [Real.norm_of_nonneg (mul_nonneg hpos (abs_nonneg _))]
  calc
    _ ≤ x ^ s * (x ^ (-e) / e) := mul_le_mul_of_nonneg_left h hpos
    _ = _ := by rw [← mul_div_assoc, ← Real.rpow_add hx.1, sub_eq_add_neg]

private theorem intervalIntegrable_rpow_mul_rhoLogFactor (a : ℝ) {s δ : ℝ}
    (hs : -1 < s) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IntervalIntegrable (fun x : ℝ => x ^ s * rhoLogFactor a x) volume 0 δ := by
  by_cases ha : isNonnegativeInteger a
  · simpa only [rhoLogFactor, ite_eq_left ha] using intervalIntegrable_rpow_mul_abs_log hs hδ hδ₁
  · simpa only [rhoLogFactor, ite_eq_right ha, mul_one] using
      (intervalIntegral.intervalIntegrable_rpow' hs (a := 0) (b := δ))

/-- The real exponent in the modulus of the complex Mellin weight. -/
def mellinMomentExponent (h : ℂ) : ℝ := (momentOrder h : ℝ) - h.re - 1

theorem neg_one_lt_mellinMomentExponent (h : ℂ) : -1 < mellinMomentExponent h := by
  unfold mellinMomentExponent
  linarith [re_lt_momentOrder h]

/-- The small-time Mellin majorant in (187) and (189). -/
def mellinNearWeight (a : ℝ) (h : ℂ) (x : ℝ) : ℝ :=
  x ^ (mellinMomentExponent h) * rho a (momentOrder h) x

theorem intervalIntegrable_mellinNearWeight {a δ : ℝ} {h : ℂ} (hh : h.re < a + 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) : IntervalIntegrable (mellinNearWeight a h) volume 0 δ := by
  have he : -1 < a - h.re := by linarith
  have hI := (intervalIntegral.intervalIntegrable_rpow' (neg_one_lt_mellinMomentExponent h)).add
    (intervalIntegrable_rpow_mul_rhoLogFactor a he hδ hδ₁)
  refine hI.congr ?_
  intro x hx
  rw [uIoc_of_le hδ] at hx
  change x ^ (mellinMomentExponent h) + x ^ (a - h.re) * rhoLogFactor a x =
    x ^ (mellinMomentExponent h) *
      (1 + x ^ (a + 1 - (momentOrder h : ℝ)) * rhoLogFactor a x)
  rw [mul_add, mul_one, ← mul_assoc, ← Real.rpow_add hx.1]
  congr 3
  unfold mellinMomentExponent
  ring

theorem mellinNearWeight_nonneg (a : ℝ) (h : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mellinNearWeight a h x :=
  mul_nonneg (Real.rpow_nonneg hx _) (rho_nonneg a _ hx)

/-- The weight in the large-time majorant (191). -/
def mellinTailWeight (h : ℂ) (x : ℝ) : ℝ := x ^ (mellinMomentExponent h) * Real.exp (-x / 2)

theorem integrableOn_mellinTailWeight (h : ℂ) : IntegrableOn (mellinTailWeight h) (Ioi 0) := by
  have hI := integrableOn_rpow_mul_exp_neg_mul_rpow (neg_one_lt_mellinMomentExponent h)
    (p := 1) zero_lt_one (b := 1 / 2) (by norm_num)
  refine hI.congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only [mellinTailWeight]
  rw [Real.rpow_one]
  congr 2
  ring

theorem norm_mellinIntegrand_le {a C x : ℝ} {h : ℂ} {D : ℝ} (hx : 0 < x)
    (hD : |D| ≤ C * rho a (momentOrder h) x) :
    ‖positiveCpow x ((momentOrder h : ℂ) - h - 1) * (D : ℂ)‖ ≤ C * mellinNearWeight a h x := by
  rw [norm_mul, norm_positiveCpow hx, Complex.norm_real, Real.norm_eq_abs]
  have he : (((momentOrder h : ℂ) - h - 1).re) = mellinMomentExponent h := by
    simp [mellinMomentExponent]
  rw [he]
  calc
    _ ≤ x ^ mellinMomentExponent h * (C * rho a (momentOrder h) x) :=
      mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hx.le _)
    _ = _ := by unfold mellinNearWeight; ring

private theorem rhoLogFactor_mul_le (a : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    rhoLogFactor a (x * y) ≤ rhoLogFactor a x + |Real.log y| := by
  by_cases ha : isNonnegativeInteger a
  · simp only [rhoLogFactor, ite_eq_left ha, Real.log_mul hx.ne' hy.ne']
    exact abs_add_le _ _
  · simp only [rhoLogFactor, ite_eq_right ha]
    exact le_add_of_nonneg_right (abs_nonneg _)

private theorem rpow_le_rho_mul (a : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ (a + 1 - (j : ℝ)) ≤ (1 + Real.exp |a + 1 - (j : ℝ)|) * rho a j x := by
  let s : ℝ := a + 1 - (j : ℝ)
  have hM : 1 ≤ 1 + Real.exp |s| := le_add_of_nonneg_right (Real.exp_nonneg _)
  have hr := rho_one_le a j hx.le
  have hMr : rho a j x ≤ (1 + Real.exp |s|) * rho a j x :=
    le_mul_of_one_le_left (rho_nonneg a j hx.le) hM
  change x ^ s ≤ _
  by_cases ha : isNonnegativeInteger a
  · by_cases hlog : 1 ≤ |Real.log x|
    · calc
        _ ≤ x ^ s * |Real.log x| := le_mul_of_one_le_right (Real.rpow_nonneg hx.le _) hlog
        _ ≤ rho a j x := by
          simp only [rho, ite_eq_left ha, s]
          exact le_add_of_nonneg_left zero_le_one
        _ ≤ _ := hMr
    · have hpow : x ^ s ≤ Real.exp |s| := by
        rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
        calc
          _ ≤ |Real.log x * s| := le_abs_self _
          _ = |Real.log x| * |s| := abs_mul _ _
          _ ≤ 1 * |s| := mul_le_mul_of_nonneg_right (le_of_not_ge hlog) (abs_nonneg _)
          _ = _ := one_mul _
      exact hpow.trans ((le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) hr))
  · have hpow : x ^ s ≤ rho a j x := by
      simp only [rho, ite_eq_right ha, mul_one, s]
      exact le_add_of_nonneg_left zero_le_one
    exact hpow.trans hMr

/-- The averaged bound used in (174). For `j = k+1`, the only singular power
in the integration variable is `y^a`, with a possible logarithmic factor. -/
theorem rho_average_bound {a : ℝ} (ha : -1 < a) {j k : ℕ} (hjk : j ≤ k + 1) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ),
      IntervalIntegrable (fun y : ℝ => y ^ k * rho a j (x * y)) volume 0 1 ∧
        (∫ y in (0 : ℝ)..1, y ^ k * rho a j (x * y)) ≤ C * rho a j x := by
  let s : ℝ := a + 1 - (j : ℝ)
  let e : ℝ := s + (k : ℝ)
  let M : ℝ := 1 + Real.exp |s|
  let W (y : ℝ) := 1 + y ^ e * (1 + |Real.log y|)
  have hM : 1 ≤ M := le_add_of_nonneg_right (Real.exp_nonneg _)
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hjk' : (j : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hjk
  have he : -1 < e := by dsimp [e, s]; linarith
  have hW : IntervalIntegrable W volume 0 1 := by
    simpa only [W, mul_add, mul_one, add_assoc] using
      ((intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1).add
        ((intervalIntegral.intervalIntegrable_rpow' he).add
          (intervalIntegrable_rpow_mul_abs_log he zero_le_one le_rfl)))
  refine ⟨M * |∫ y in (0 : ℝ)..1, W y| + 1, by positivity, fun x hx => ?_⟩
  let A : ℝ := x ^ s
  let B : ℝ := M * rho a j x
  have hA : A ≤ B := rpow_le_rho_mul a j hx
  have hA₀ : 0 ≤ A := Real.rpow_nonneg hx.le _
  have hρ := rho_nonneg a j hx.le
  have hρB : rho a j x ≤ B := le_mul_of_one_le_left hρ hM
  have hB : 1 ≤ B := (rho_one_le a j hx.le).trans hρB
  have hAl : A * rhoLogFactor a x ≤ B := by
    apply le_trans _ hρB
    change A * rhoLogFactor a x ≤ 1 + A * rhoLogFactor a x
    exact le_add_of_nonneg_left zero_le_one
  have hle {y : ℝ} (hy : 0 < y) (hy₁ : y ≤ 1) : y ^ k * rho a j (x * y) ≤ B * W y := by
    have hweighted : y ^ k * (x * y) ^ s = A * y ^ e := by
      rw [Real.mul_rpow hx.le hy.le, ← Real.rpow_natCast y k]
      calc
        _ = x ^ s * (y ^ s * y ^ (k : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hy]
    have hypow : 0 ≤ y ^ e := Real.rpow_nonneg hy.le _
    calc
      y ^ k * rho a j (x * y) = y ^ k + (A * y ^ e) * rhoLogFactor a (x * y) := by
        change y ^ k * (1 + (x * y) ^ s * rhoLogFactor a (x * y)) = _
        rw [mul_add, mul_one, ← mul_assoc, hweighted]
      _ ≤ 1 + (A * y ^ e) * (rhoLogFactor a x + |Real.log y|) :=
        add_le_add (pow_le_one₀ hy.le hy₁)
          (mul_le_mul_of_nonneg_left (rhoLogFactor_mul_le a hx hy) (mul_nonneg hA₀ hypow))
      _ = 1 + y ^ e * (A * rhoLogFactor a x + A * |Real.log y|) := by ring
      _ ≤ B + y ^ e * (B + B * |Real.log y|) :=
        add_le_add hB (mul_le_mul_of_nonneg_left
          (add_le_add hAl (mul_le_mul_of_nonneg_right hA (abs_nonneg _))) hypow)
      _ = B * W y := by dsimp only [W]; ring
  have hBW := hW.const_mul B
  have hF : IntervalIntegrable (fun y : ℝ => y ^ k * rho a j (x * y)) volume 0 1 := by
    refine hBW.mono_fun' (((measurable_id.pow_const k).mul
      ((measurable_rho a j).comp (measurable_id.const_mul x))).aestronglyMeasurable) ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hy.1.le _)
      (rho_nonneg a j (mul_nonneg hx.le hy.1.le)))]
    exact hle hy.1 hy.2
  refine ⟨hF, ?_⟩
  calc
    _ ≤ ∫ y in (0 : ℝ)..1, B * W y :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hF hBW fun _ hy => hle hy.1 hy.2.le
    _ = (M * ∫ y in (0 : ℝ)..1, W y) * rho a j x := by
      rw [intervalIntegral.integral_const_mul]
      dsimp only [B]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hρ
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hMpos.le).trans
        (le_add_of_nonneg_right zero_le_one)

end

end PainleveOrthogonalSymplectic
