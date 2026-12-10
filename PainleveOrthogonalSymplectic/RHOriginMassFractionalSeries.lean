import PainleveOrthogonalSymplectic.RHOriginMassVolterra

/-! The Volterra operator for the negative-shape scalar origin integral.
It raises every ordinary or fractional exponent by one. -/

open MeasureTheory Real Set
open Filter
open scoped Topology

noncomputable section
namespace PainleveOrthogonalSymplectic

def rhOriginMassVolterra (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in 0..x, t^a * (∫ y in 0..t, 2*y^(-a-1)*f y)

private theorem integral_rpow_from_zero {p x : ℝ} (hp : -1 < p) :
    (∫ y in (0:ℝ)..x, y^p) = x^(p+1)/(p+1) := by
  rw [integral_rpow (Or.inl hp),Real.zero_rpow (by linarith : p+1 ≠ 0),sub_zero]

theorem rhOriginMassVolterra_rpow {a p x : ℝ}
    (ha : -1 < a) (ha₀ : a < 0) (hp : 0 ≤ p) (hx : 0 < x) :
    rhOriginMassVolterra a (fun y => y^p) x =
      (2/((p-a)*(p+1))) * x^(p+1) := by
  have hInner (t : ℝ) (ht : 0 < t) :
      (∫ y in 0..t, 2*y^(-a-1)*y^p) = (2/(p-a))*t^(p-a) := by
    calc
      _ = ∫ y in 0..t, 2 * y^(p-a-1) := by
        apply intervalIntegral.integral_congr_ae
        apply ae_of_all
        intro y hy
        have hy' : 0 < y := (uIoc_of_le ht.le ▸ hy).1
        rw [mul_assoc,← Real.rpow_add hy',show -a-1+p = p-a-1 by ring]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,integral_rpow_from_zero (by linarith),
          show p-a-1+1 = p-a by ring]
        ring
  calc
    _ = ∫ t in 0..x, (2/(p-a))*t^p := by
      unfold rhOriginMassVolterra
      apply intervalIntegral.integral_congr_ae
      apply ae_of_all
      intro t ht
      have ht' : 0 < t := (uIoc_of_le hx.le ▸ ht).1
      rw [hInner t ht',mul_left_comm,← Real.rpow_add ht',show a+(p-a) = p by ring]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_rpow_from_zero (by linarith)]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

private theorem innerIntervalIntegrable {a : ℝ} (ha₀ : a < 0) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun y => 2*y^(-a-1)*f y) volume 0 1 :=
  (((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -a-1)).const_mul 2).mul_continuousOn
    (by simpa only [uIcc_of_le zero_le_one] using hf))

private theorem outerIntervalIntegrable {a : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun t => t^a * (∫ y in (0:ℝ)..t, 2*y^(-a-1)*f y)) volume 0 1 := by
  apply (intervalIntegral.intervalIntegrable_rpow' ha).mul_continuousOn
  apply intervalIntegral.continuousOn_primitive_interval
  rw [uIcc_of_le zero_le_one]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (innerIntervalIntegrable ha₀ hf)

/-- A power bound on the full positive interval gains one order under the
actual weighted integral operator. -/
theorem abs_rhOriginMassVolterra_le_of_rpow_bound {a p C x : ℝ} {f : ℝ → ℝ}
    (ha : -1 < a) (ha₀ : a < 0) (hp : 0 ≤ p) (_hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc 0 1)) (hx : x ∈ Ioc (0 : ℝ) 1)
    (hNorm : ∀ y ∈ Ioo (0 : ℝ) 1, |f y| ≤ C*y^p) :
    |rhOriginMassVolterra a f x| ≤ (2*C/((p-a)*(p+1))) * x^(p+1) := by
  have hSub (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right ht.2
  have hInner (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      |∫ y in 0..t, 2*y^(-a-1)*f y| ≤ (2*C/(p-a))*t^(p-a) := by
    have hI := (innerIntervalIntegrable ha₀ hf).mono_set (hSub t ht)
    have hPow := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p-a-1)
      (a := 0) (b := t)).const_mul (2*C)
    have hBound : ∀ y ∈ Ioo 0 t, ‖2*y^(-a-1)*f y‖ ≤ (2*C)*y^(p-a-1) := by
      intro y hy
      have h := hNorm y ⟨hy.1,hy.2.trans_le ht.2⟩
      have hyPos : 0 ≤ 2*y^(-a-1) := mul_nonneg (by norm_num) (Real.rpow_nonneg hy.1.le _)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hyPos]
      calc
        _ ≤ (2*y^(-a-1))*(C*y^p) := mul_le_mul_of_nonneg_left h hyPos
        _ = _ := by
          rw [show p-a-1 = -a-1+p by ring,Real.rpow_add hy.1]
          ring
    have hEst := (intervalIntegral.norm_integral_le_integral_norm ht.1.le).trans
      (intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le hI.norm hPow hBound)
    rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,
      integral_rpow_from_zero (by linarith),show p-a-1+1 = p-a by ring] at hEst
    convert hEst using 1
    ring
  have hI := (outerIntervalIntegrable ha ha₀ hf).mono_set (hSub x hx)
  have hPow := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p)
      (a := 0) (b := x)).const_mul (2*C/(p-a))
  have hBound : ∀ t ∈ Ioo 0 x, ‖t^a*(∫ y in 0..t, 2*y^(-a-1)*f y)‖ ≤ (2*C/(p-a))*t^p := by
    intro t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    calc
      _ ≤ t^a*((2*C/(p-a))*t^(p-a)) := mul_le_mul_of_nonneg_left
        (hInner t ⟨ht.1,ht.2.le.trans hx.2⟩) (Real.rpow_nonneg ht.1.le _)
      _ = _ := by rw [mul_left_comm,← Real.rpow_add ht.1,show a+(p-a) = p by ring]
  have hEst := (intervalIntegral.norm_integral_le_integral_norm hx.1.le).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo hx.1.le hI.norm hPow hBound)
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,integral_rpow_from_zero (by linarith)] at hEst
  unfold rhOriginMassVolterra
  convert hEst using 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem rhOriginMassVolterra_add {a x : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    rhOriginMassVolterra a (fun t => f t + g t) x =
      rhOriginMassVolterra a f x + rhOriginMassVolterra a g x := by
  have hSub (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right ht.2
  unfold rhOriginMassVolterra
  rw [← intervalIntegral.integral_add ((outerIntervalIntegrable ha ha₀ hf).mono_set (hSub x hx))
    ((outerIntervalIntegrable ha ha₀ hg).mono_set (hSub x hx))]
  apply intervalIntegral.integral_congr_ae
  apply ae_of_all
  intro t ht
  have ht' : t ∈ Ioc (0 : ℝ) x := uIoc_of_le hx.1.le ▸ ht
  have hI := hSub t ⟨ht'.1,ht'.2.trans hx.2⟩
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add ((innerIntervalIntegrable ha₀ hf).mono_set hI)
    ((innerIntervalIntegrable ha₀ hg).mono_set hI),mul_add]

private theorem rhOriginMassVolterra_const_mul (a c x : ℝ) (f : ℝ → ℝ) :
    rhOriginMassVolterra a (fun t => c*f t) x = c * rhOriginMassVolterra a f x := by
  unfold rhOriginMassVolterra
  simp_rw [mul_left_comm (2*_) c,intervalIntegral.integral_const_mul,mul_left_comm _ c]
  exact intervalIntegral.integral_const_mul c _

private theorem rhOriginMassVolterra_sum {a x : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc 0 1))
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    rhOriginMassVolterra a (fun t => ∑ i ∈ s, f i t) x =
      ∑ i ∈ s, rhOriginMassVolterra a (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rhOriginMassVolterra]
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [rhOriginMassVolterra_add ha ha₀ hfi (continuousOn_finsetSum _ hfs) hx,ih hfs]

/-- Coefficients of a transverse power family under repeated application
of the actual scalar Volterra operator. -/
def rhOriginMassPowerCoeff (a p v : ℝ) : ℕ → ℝ
  | 0 => v
  | k+1 => rhOriginMassPowerCoeff a p v k * (2/((p+k-a)*(p+k+1)))

def rhOriginMassPowerPolynomial (a p v : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m+1), rhOriginMassPowerCoeff a p v k * x^(p+k)

private theorem continuousOn_rhOriginMassPowerPolynomial (a p v : ℝ) (m : ℕ) (hp : 0 ≤ p) :
    ContinuousOn (rhOriginMassPowerPolynomial a p v m) (Icc 0 1) := by
  unfold rhOriginMassPowerPolynomial
  exact continuousOn_finsetSum _ fun k _ =>
    ((Real.continuous_rpow_const (by positivity : 0 ≤ p+(k:ℝ))).const_mul _).continuousOn

private theorem rhOriginMassPowerPolynomial_succ {a p : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    (hp : 0 ≤ p) (v : ℝ) (m : ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    rhOriginMassPowerPolynomial a p v (m+1) x =
      v*x^p + rhOriginMassVolterra a (rhOriginMassPowerPolynomial a p v m) x := by
  unfold rhOriginMassPowerPolynomial
  rw [Finset.sum_range_succ']
  have hSum := rhOriginMassVolterra_sum ha ha₀ (Finset.range (m+1))
    (fun (k : ℕ) (y : ℝ) => rhOriginMassPowerCoeff a p v k * y^(p+k))
    (fun k _ => ((Real.continuous_rpow_const (by positivity : 0 ≤ p+(k:ℝ))).const_mul _).continuousOn) hx
  rw [hSum]
  simp only [rhOriginMassPowerCoeff, Nat.cast_zero, add_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [rhOriginMassVolterra_const_mul,rhOriginMassVolterra_rpow ha ha₀ (by positivity : 0 ≤ p+(k:ℝ)) hx.1]
  simp only [Nat.cast_succ,← mul_assoc,add_assoc]

/-- The actual scalar mass for negative shape has ordinary and fractional
power coefficients to every order, with a uniform positive-time error. -/
theorem exists_rhOriginMass_negative_fractional_series {a : ℝ} (ha : -1 < a) (ha₀ : a < 0) :
    ∃ v : ℝ, ∀ m : ℕ, ∃ C > 0, ∀ x ∈ Ioc (0 : ℝ) 1,
      |rhOriginMass a x -
        (rhOriginMassPowerPolynomial a 0 (Real.Gamma (a+1)) m x +
          rhOriginMassPowerPolynomial a (a+1) v m x)| ≤ C*x^((m:ℝ)+1) := by
  obtain ⟨c,hc⟩ := exists_rhOriginMass_negative_volterra ha ha₀
  let v := c/(a+1)
  let F := rhOriginMass a
  let A := rhOriginMassPowerPolynomial a 0 (Real.Gamma (a+1))
  let B := rhOriginMassPowerPolynomial a (a+1) v
  let P (m : ℕ) (x : ℝ) := A m x+B m x
  have hF : ContinuousOn F (Icc 0 1) :=
    (continuousOn_rhOriginMass_nonneg ha).mono Icc_subset_Ici_self
  have hA (m : ℕ) : ContinuousOn (A m) (Icc 0 1) :=
    continuousOn_rhOriginMassPowerPolynomial _ _ _ _ le_rfl
  have hB (m : ℕ) : ContinuousOn (B m) (Icc 0 1) :=
    continuousOn_rhOriginMassPowerPolynomial _ _ _ _ (by linarith)
  have hP (m : ℕ) : ContinuousOn (P m) (Icc 0 1) := (hA m).add (hB m)
  have hBase (x : ℝ) : P 0 x = Real.Gamma (a+1) + v*x^(a+1) := by
    simp [P,A,B,rhOriginMassPowerPolynomial,rhOriginMassPowerCoeff]
  have hVol (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      F x = P 0 x + rhOriginMassVolterra a F x := by
    rw [hBase]
    exact hc x hx
  have hRec (m : ℕ) (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      P (m+1) x = P 0 x + rhOriginMassVolterra a (P m) x := by
    rw [hBase,rhOriginMassVolterra_add ha ha₀ (hA m) (hB m) hx]
    change A (m+1) x+B (m+1) x = _
    dsimp only [A,B]
    rw [rhOriginMassPowerPolynomial_succ ha ha₀ le_rfl _ m hx,
      rhOriginMassPowerPolynomial_succ ha ha₀ (by linarith : 0 ≤ a+1) _ m hx,Real.rpow_zero,mul_one]
    ring
  refine ⟨v,?_⟩
  change ∀ m : ℕ, ∃ C > 0, ∀ x ∈ Ioc (0 : ℝ) 1, |F x-P m x| ≤ C*x^((m:ℝ)+1)
  intro m
  induction m with
  | zero =>
    obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
    let C := max D 1
    have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
    have hBound (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : |F y| ≤ C*y^(0:ℝ) := by
      rw [Real.rpow_zero,mul_one,← Real.norm_eq_abs]
      exact (hD y (Ioo_subset_Icc_self hy)).trans (le_max_left _ _)
    refine ⟨2*C/((0-a)*(0+1)),by positivity,fun x hx => ?_⟩
    rw [hVol x hx,add_sub_cancel_left]
    simpa only [Nat.cast_zero] using
      abs_rhOriginMassVolterra_le_of_rpow_bound ha ha₀ le_rfl hC.le hF hx hBound
  | succ m ih =>
    obtain ⟨C,hC,hJet⟩ := ih
    let p : ℝ := (m:ℝ)+1
    have hp : 0 ≤ p := by positivity
    have hPos : 0 < 2*C/((p-a)*(p+1)) :=
      div_pos (by positivity) (mul_pos (sub_pos.mpr (ha₀.trans_le hp)) (by positivity))
    refine ⟨_,hPos,fun x hx => ?_⟩
    have hAdd := rhOriginMassVolterra_add ha ha₀ (hF.sub (hP m)) (hP m) hx
    have he : (fun y => (F y-P m y)+P m y) = F := funext fun y => sub_add_cancel _ _
    change rhOriginMassVolterra a (fun y => F y-P m y+P m y) x = _ at hAdd
    rw [he] at hAdd
    rw [hVol x hx,hRec m x hx,hAdd]
    rw [show P 0 x+(rhOriginMassVolterra a (F-P m) x+
        rhOriginMassVolterra a (P m) x) - (P 0 x+rhOriginMassVolterra a (P m) x) =
        rhOriginMassVolterra a (F-P m) x by ring]
    have hBound (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : |F y-P m y| ≤ C*y^p :=
      hJet y ⟨hy.1,hy.2.le⟩
    simpa only [Nat.cast_succ,p] using
      abs_rhOriginMassVolterra_le_of_rpow_bound ha ha₀ hp hC.le (hF.sub (hP m)) hx hBound

/-- The noninteger Frobenius coefficient equals the Gamma coefficient
of the checked scalar integral asymptotic. -/
theorem rhOriginMass_negative_fractional_series {a : ℝ} (ha : -1 < a) (ha₀ : a < 0) :
    ∀ m : ℕ, ∃ C > 0, ∀ x ∈ Ioc (0 : ℝ) 1,
      |rhOriginMass a x -
        (rhOriginMassPowerPolynomial a 0 (Real.Gamma (a+1)) m x +
          rhOriginMassPowerPolynomial a (a+1) (2^(a+1)*Real.Gamma (-a-1)) m x)| ≤
            C*x^((m:ℝ)+1) := by
  obtain ⟨v,hv⟩ := exists_rhOriginMass_negative_fractional_series ha ha₀
  obtain ⟨C,hC,hV⟩ := hv 0
  let w := (2:ℝ)^(a+1)*Real.Gamma (-a-1)
  let L := 2*(Real.Gamma (a+1)/a)
  let D := (1/(a+1)+1/(-a))*(2:ℝ)^(a+2)
  have hD : 0 ≤ D := mul_nonneg
    (add_nonneg (one_div_nonneg.mpr (by linarith)) (one_div_nonneg.mpr (by linarith)))
    (Real.rpow_nonneg zero_le_two _)
  have hW (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      |rhOriginMass a x-(Real.Gamma (a+1)+w*x^(a+1))| ≤ (D + |L|)*x := by
    have hLead := abs_rhOriginMass_sub_negativeShapeLeading_le ha ha₀ hx.1
    have hLead' : |rhOriginMass a x-(Real.Gamma (a+1)+w*x^(a+1)-L*x)| ≤ D*x^(a+2) := by
      rw [Real.mul_rpow zero_le_two hx.1.le,Real.mul_rpow zero_le_two hx.1.le] at hLead
      have heq : Real.Gamma (a+1) + (2^(a+1)*x^(a+1))*Real.Gamma (-a-1) -
          (2*x)*(Real.Gamma (a+1)/a) = Real.Gamma (a+1) + w*x^(a+1) - L*x := by
        dsimp only [w,L]
        ring
      rw [heq] at hLead
      simpa only [rhOriginMass,D,mul_assoc] using hLead
    have hPow : x^(a+2) ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
    calc
      _ = |(rhOriginMass a x-(Real.Gamma (a+1)+w*x^(a+1)-L*x))-L*x| := by ring_nf
      _ ≤ |rhOriginMass a x-(Real.Gamma (a+1)+w*x^(a+1)-L*x)|+|L*x| := abs_sub _ _
      _ ≤ D*x+|L| * x := by
        rw [abs_mul,abs_of_pos hx.1]
        exact add_le_add_left (hLead'.trans (mul_le_mul_of_nonneg_left hPow hD)) _
      _ = _ := by ring
  have hSmall : ∀ᶠ x in 𝓝[>] (0:ℝ), |v-w| ≤ (D + |L|+C)*x^(-a) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hV' : |rhOriginMass a x-(Real.Gamma (a+1)+v*x^(a+1))| ≤ C*x := by
      simpa [rhOriginMassPowerPolynomial,rhOriginMassPowerCoeff] using hV x ⟨hx.1,hx.2.le⟩
    have h := hW x ⟨hx.1,hx.2.le⟩
    have hDiff : |(v-w)*x^(a+1)| ≤ (D + |L|+C)*x := by
      calc
        _ = |(rhOriginMass a x-(Real.Gamma (a+1)+w*x^(a+1))) -
            (rhOriginMass a x-(Real.Gamma (a+1)+v*x^(a+1)))| := by ring_nf
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
    have hPos := Real.rpow_pos_of_pos hx.1 (a+1)
    rw [abs_mul,abs_of_pos hPos] at hDiff
    have hLe := (le_div_iff₀ hPos).mpr hDiff
    have hRat : x/x^(a+1) = x^(-a) := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx.1,show 1-(a+1) = -a by ring]
    simpa only [mul_div_assoc,hRat] using hLe
  have hLim : Tendsto (fun x : ℝ => (D + |L|+C)*x^(-a)) (𝓝[>] 0) (𝓝 0) := by
    have hT := ((Real.continuous_rpow_const (q := -a) (neg_nonneg.mpr ha₀.le)).const_mul
      (D + |L|+C)).continuousAt (x := 0) |>.tendsto
    simpa only [Real.zero_rpow (neg_ne_zero.mpr ha₀.ne),mul_zero] using
      hT.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have he : v=w := sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hLim hSmall) (abs_nonneg _)))
  simpa only [he,w] using hv

end PainleveOrthogonalSymplectic
