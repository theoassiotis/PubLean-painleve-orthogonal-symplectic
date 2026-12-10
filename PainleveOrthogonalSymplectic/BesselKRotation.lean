module

public import PainleveOrthogonalSymplectic.BesselInfinityNormalization
public import PainleveOrthogonalSymplectic.BesselOrderJoint
import Mathlib.Tactic

/-! Principal half-turn connections for the actual modified Bessel functions. -/

open Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The principal half-turn phase in the order variable. -/
def besselRotationPhase (a : ℂ) : ℂ := Complex.exp ((Real.pi:ℂ)*Complex.I*a)

private theorem log_neg_upper {z : ℂ} (hz : 0 < z.im) :
    Complex.log (-z) = Complex.log z-(Real.pi:ℂ)*Complex.I := by
  rw [Complex.log,Complex.log,norm_neg,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
  push_cast
  ring

private theorem log_neg_lower {z : ℂ} (hz : z.im < 0) :
    Complex.log (-z) = Complex.log z+(Real.pi:ℂ)*Complex.I := by
  rw [Complex.log,Complex.log,norm_neg,Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]
  push_cast
  ring

/-- Reflection of principal `I` from the strict upper half-plane. -/
theorem besselI_neg_upper (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    besselI a (-w) = besselRotationPhase (-a)*besselI a w := by
  have hw0 : w ≠ 0 := fun he => by simp [he] at hw
  have hhalf : 0 < (w/2).im := by simpa using half_pos hw
  have hhalf0 : w/2 ≠ 0 := div_ne_zero hw0 (by norm_num)
  rw [besselI,besselI,neg_div,Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hhalf0),
    Complex.cpow_def_of_ne_zero hhalf0,log_neg_upper hhalf]
  simp only [neg_sq]
  rw [sub_mul,sub_eq_add_neg,Complex.exp_add]
  have he : -(↑Real.pi*Complex.I*a) = (Real.pi:ℂ)*Complex.I*(-a) := by ring
  rw [he]
  dsimp [besselRotationPhase]
  ring

/-- Reflection of principal `I` from the strict lower half-plane. -/
theorem besselI_neg_lower (a : ℂ) {w : ℂ} (hw : w.im < 0) :
    besselI a (-w) = besselRotationPhase a*besselI a w := by
  have hw0 : w ≠ 0 := fun he => by simp [he] at hw
  have hhalf : (w/2).im < 0 := by simpa using div_neg_of_neg_of_pos hw (by norm_num : (0:ℝ)<2)
  have hhalf0 : w/2 ≠ 0 := div_ne_zero hw0 (by norm_num)
  rw [besselI,besselI,neg_div,Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hhalf0),
    Complex.cpow_def_of_ne_zero hhalf0,log_neg_lower hhalf]
  simp only [neg_sq]
  rw [add_mul,Complex.exp_add]
  dsimp [besselRotationPhase]
  ring

private theorem phase_sub_phase_neg (a : ℂ) :
    besselRotationPhase a-besselRotationPhase (-a) = 2*Complex.I*Complex.sin ((Real.pi:ℂ)*a) := by
  have he := Complex.two_sin ((Real.pi:ℂ)*a)
  have hp : (Real.pi:ℂ)*a*Complex.I = (Real.pi:ℂ)*Complex.I*a := by ring
  have hm : -((Real.pi:ℂ)*a)*Complex.I = (Real.pi:ℂ)*Complex.I*(-a) := by ring
  rw [hp,hm] at he
  dsimp [besselRotationPhase]
  calc
    _ = (Complex.exp ((Real.pi:ℂ)*Complex.I*(-a))-Complex.exp ((Real.pi:ℂ)*Complex.I*a))*Complex.I*Complex.I := by
      simp only [mul_assoc,Complex.I_mul_I]
      ring
    _ = (2*Complex.sin ((Real.pi:ℂ)*a))*Complex.I := by rw [← he]
    _ = _ := by ring

/-- The upper half-turn numerator identity is valid even at integer order. -/
theorem besselKOrderNumerator_neg_upper (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    besselKOrderNumerator (-w) a = besselRotationPhase a*besselKOrderNumerator w a+
      2*Complex.I*Complex.sin ((Real.pi:ℂ)*a)*besselI a w := by
  rw [besselKOrderNumerator,besselI_neg_upper (-a) hw,besselI_neg_upper a hw,neg_neg]
  rw [← phase_sub_phase_neg]
  unfold besselKOrderNumerator
  ring

/-- The lower half-turn numerator identity is valid even at integer order. -/
theorem besselKOrderNumerator_neg_lower (a : ℂ) {w : ℂ} (hw : w.im < 0) :
    besselKOrderNumerator (-w) a = besselRotationPhase (-a)*besselKOrderNumerator w a-
      2*Complex.I*Complex.sin ((Real.pi:ℂ)*a)*besselI a w := by
  rw [besselKOrderNumerator,besselI_neg_lower (-a) hw,besselI_neg_lower a hw]
  rw [← phase_sub_phase_neg]
  unfold besselKOrderNumerator
  ring

/-- The exact upper half-turn connection at noninteger complex order. -/
theorem besselKNoninteger_neg_upper (a : ℂ) {w : ℂ} (hw : 0 < w.im)
    (ha : Complex.sin ((Real.pi:ℂ)*a) ≠ 0) :
    besselKNoninteger a (-w) = besselRotationPhase a*besselKNoninteger a w+
      (Real.pi:ℂ)*Complex.I*besselI a w := by
  change (Real.pi:ℂ)/(2*Complex.sin ((Real.pi:ℂ)*a))*besselKOrderNumerator (-w) a = _
  rw [besselKOrderNumerator_neg_upper a hw]
  unfold besselKNoninteger besselKOrderNumerator
  field_simp

/-- The exact lower half-turn connection at noninteger complex order. -/
theorem besselKNoninteger_neg_lower (a : ℂ) {w : ℂ} (hw : w.im < 0)
    (ha : Complex.sin ((Real.pi:ℂ)*a) ≠ 0) :
    besselKNoninteger a (-w) = besselRotationPhase (-a)*besselKNoninteger a w-
      (Real.pi:ℂ)*Complex.I*besselI a w := by
  change (Real.pi:ℂ)/(2*Complex.sin ((Real.pi:ℂ)*a))*besselKOrderNumerator (-w) a = _
  rw [besselKOrderNumerator_neg_lower a hw]
  unfold besselKNoninteger besselKOrderNumerator
  field_simp

private theorem sin_pi_int_rotation (m : ℤ) : Complex.sin ((Real.pi:ℂ)*(m:ℂ)) = 0 := by
  rw [mul_comm]
  exact Complex.sin_int_mul_pi m

private theorem cos_pi_int_rotation_ne_zero (m : ℤ) : Complex.cos ((Real.pi:ℂ)*(m:ℂ)) ≠ 0 := by
  intro he
  have hh := Complex.sin_sq_add_cos_sq ((Real.pi:ℂ)*(m:ℂ))
  rw [sin_pi_int_rotation,he] at hh
  norm_num at hh

private theorem hasDerivAt_rotationPhase (a : ℂ) :
    HasDerivAt besselRotationPhase ((Real.pi:ℂ)*Complex.I*besselRotationPhase a) a := by
  change HasDerivAt (fun c : ℂ => Complex.exp ((Real.pi:ℂ)*Complex.I*c))
    ((Real.pi:ℂ)*Complex.I*Complex.exp ((Real.pi:ℂ)*Complex.I*a)) a
  convert ((hasDerivAt_id a).const_mul ((Real.pi:ℂ)*Complex.I)).cexp using 1 <;> simp only [id_eq] <;> ring

private theorem hasDerivAt_sin_pi_rotation (a : ℂ) :
    HasDerivAt (fun c : ℂ => Complex.sin ((Real.pi:ℂ)*c))
      ((Real.pi:ℂ)*Complex.cos ((Real.pi:ℂ)*a)) a := by
  convert (Complex.hasDerivAt_sin ((Real.pi:ℂ)*a)).comp a
    ((hasDerivAt_id a).const_mul (Real.pi:ℂ)) using 1 <;> first | rfl | ring

/-- The filled integer-order `K` has the same upper connection, without an order-limit premise. -/
theorem besselKInteger_neg_upper (m : ℤ) {w : ℂ} (hw : 0 < w.im) :
    besselKInteger m (-w) = besselRotationPhase (m:ℂ)*besselKInteger m w+
      (Real.pi:ℂ)*Complex.I*besselI (m:ℂ) w := by
  have hw0 : w ≠ 0 := fun he => by simp [he] at hw
  have hN := (analyticAt_besselKOrderNumerator hw0 (m:ℂ)).differentiableAt.hasDerivAt
  have hI := hasDerivAt_besselI_order (m:ℂ) hw0
  have hraw := ((hasDerivAt_rotationPhase (m:ℂ)).mul hN).add
    (((hasDerivAt_sin_pi_rotation (m:ℂ)).mul hI).const_mul (2*Complex.I))
  simp only [besselKOrderNumerator_int m hw0,sin_pi_int_rotation,mul_zero,zero_mul,zero_add,add_zero] at hraw
  have hh := hraw.congr_of_eventuallyEq (show besselKOrderNumerator (-w) =ᶠ[𝓝 (m:ℂ)] _ from by
    filter_upwards [] with a
    rw [besselKOrderNumerator_neg_upper a hw]
    dsimp only [Pi.add_apply,Pi.mul_apply]
    ring)
  have he := hh.deriv
  simp only [besselKInteger_eq_order_deriv]
  rw [he]
  have hcos' : Complex.cos ((m:ℂ)*(Real.pi:ℂ)) ≠ 0 := by
    rw [mul_comm]
    exact cos_pi_int_rotation_ne_zero m
  field_simp [cos_pi_int_rotation_ne_zero m,hcos']

/-- The filled integer-order `K` has the same lower connection, without an order-limit premise. -/
theorem besselKInteger_neg_lower (m : ℤ) {w : ℂ} (hw : w.im < 0) :
    besselKInteger m (-w) = besselRotationPhase (-(m:ℂ))*besselKInteger m w-
      (Real.pi:ℂ)*Complex.I*besselI (m:ℂ) w := by
  have hw0 : w ≠ 0 := fun he => by simp [he] at hw
  have hN := (analyticAt_besselKOrderNumerator hw0 (m:ℂ)).differentiableAt.hasDerivAt
  have hI := hasDerivAt_besselI_order (m:ℂ) hw0
  have hP := (hasDerivAt_rotationPhase (-(m:ℂ))).comp (m:ℂ) (hasDerivAt_neg' (m:ℂ))
  have hraw := (hP.mul hN).sub (((hasDerivAt_sin_pi_rotation (m:ℂ)).mul hI).const_mul (2*Complex.I))
  simp only [besselKOrderNumerator_int m hw0,sin_pi_int_rotation,mul_zero,zero_mul,zero_add,add_zero,Function.comp_apply] at hraw
  have hh := hraw.congr_of_eventuallyEq (show besselKOrderNumerator (-w) =ᶠ[𝓝 (m:ℂ)] _ from by
    filter_upwards [] with a
    rw [besselKOrderNumerator_neg_lower a hw]
    dsimp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply]
    ring)
  have he := hh.deriv
  simp only [besselKInteger_eq_order_deriv]
  rw [he]
  have hcos' : Complex.cos ((m:ℂ)*(Real.pi:ℂ)) ≠ 0 := by
    rw [mul_comm]
    exact cos_pi_int_rotation_ne_zero m
  field_simp [cos_pi_int_rotation_ne_zero m,hcos']

private theorem sine_ne_zero_rotation {a : ℝ} (ha : -1 < a) (hn : ¬ isNonnegativeInteger a) :
    Complex.sin ((Real.pi:ℂ)*(a:ℂ)) ≠ 0 := by
  intro hs
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp hs
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heC : (a:ℂ) = (k:ℂ) := mul_left_cancel₀ hp (hk.trans (mul_comm _ _))
  have he : a = (k:ℝ) := by exact_mod_cast heC
  have hki : (-1:ℤ) < k := by exact_mod_cast (he ▸ ha)
  have hk0 : 0 ≤ k := by omega
  exact hn ⟨k.toNat,he.trans (by exact_mod_cast (Int.toNat_of_nonneg hk0).symm)⟩

@[simp] theorem besselModelK_natCast_rotation (m : ℕ) :
    besselModelK (m:ℝ) = besselKInteger (m:ℤ) := by
  have hm : isNonnegativeInteger (m:ℝ) := ⟨m,rfl⟩
  have hc : Classical.choose hm = m := by exact_mod_cast (Classical.choose_spec hm).symm
  simp only [besselModelK,dite_eq_left hm,hc]

/-- Holomorphy of the actual filled-order `K` on the principal slit plane. -/
theorem analyticAt_besselModelK (a : ℝ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    AnalyticAt ℂ (besselModelK a) w := by
  by_cases hn : isNonnegativeInteger a
  · obtain ⟨m,rfl⟩ := hn
    rw [besselModelK_natCast_rotation]
    exact analyticAt_besselKInteger (m:ℤ) hw
  · simp only [besselModelK,dite_eq_right hn]
    exact analyticAt_besselKNoninteger (a:ℂ) hw

/-- The actual `K` used in (33) has the upper connection for every admissible paper order. -/
theorem besselModelK_neg_upper {a : ℝ} (ha : -1 < a) {w : ℂ} (hw : 0 < w.im) :
    besselModelK a (-w) = Complex.exp ((Real.pi:ℂ)*Complex.I*(a:ℂ))*besselModelK a w+
      (Real.pi:ℂ)*Complex.I*besselI (a:ℂ) w := by
  by_cases hn : isNonnegativeInteger a
  · obtain ⟨m,rfl⟩ := hn
    rw [besselModelK_natCast_rotation]
    simpa only [besselRotationPhase,Int.cast_natCast,Complex.ofReal_natCast] using besselKInteger_neg_upper (m:ℤ) hw
  · simp only [besselModelK,dite_eq_right hn]
    simpa only [besselRotationPhase] using besselKNoninteger_neg_upper (a:ℂ) hw (sine_ne_zero_rotation ha hn)

/-- The actual `K` used in (33) has the lower connection for every admissible paper order. -/
theorem besselModelK_neg_lower {a : ℝ} (ha : -1 < a) {w : ℂ} (hw : w.im < 0) :
    besselModelK a (-w) = Complex.exp (-((Real.pi:ℂ)*Complex.I*(a:ℂ)))*besselModelK a w-
      (Real.pi:ℂ)*Complex.I*besselI (a:ℂ) w := by
  by_cases hn : isNonnegativeInteger a
  · obtain ⟨m,rfl⟩ := hn
    rw [besselModelK_natCast_rotation]
    simpa only [besselRotationPhase,Int.cast_natCast,Complex.ofReal_natCast,mul_neg] using besselKInteger_neg_lower (m:ℤ) hw
  · simp only [besselModelK,dite_eq_right hn]
    simpa only [besselRotationPhase,mul_neg] using besselKNoninteger_neg_lower (a:ℂ) hw (sine_ne_zero_rotation ha hn)

/-- The argument derivative of the upper actual-`K` connection, with its chain-rule sign. -/
theorem besselModelK_deriv_neg_upper {a : ℝ} (ha : -1 < a) {w : ℂ} (hw : 0 < w.im) :
    -deriv (besselModelK a) (-w) =
      Complex.exp ((Real.pi:ℂ)*Complex.I*(a:ℂ))*deriv (besselModelK a) w+
        (Real.pi:ℂ)*Complex.I*deriv (besselI (a:ℂ)) w := by
  have hslit : w ∈ Complex.slitPlane := Or.inr hw.ne'
  have hnslit : -w ∈ Complex.slitPlane := Or.inr (by simpa using hw.ne')
  have hL := (analyticAt_besselModelK a hnslit).differentiableAt.hasDerivAt.comp w (hasDerivAt_neg' w)
  have hR := ((analyticAt_besselModelK a hslit).differentiableAt.hasDerivAt.const_mul
    (Complex.exp ((Real.pi:ℂ)*Complex.I*(a:ℂ)))).add
      ((analyticAt_besselI (a:ℂ) hslit).differentiableAt.hasDerivAt.const_mul ((Real.pi:ℂ)*Complex.I))
  have he : (fun z : ℂ => besselModelK a (-z)) =ᶠ[𝓝 w]
      (fun z => Complex.exp ((Real.pi:ℂ)*Complex.I*(a:ℂ))*besselModelK a z+
        (Real.pi:ℂ)*Complex.I*besselI (a:ℂ) z) := by
    have hU : {z : ℂ | 0 < z.im} ∈ 𝓝 w := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw
    filter_upwards [hU] with z hz
    exact besselModelK_neg_upper ha hz
  have hh := hL.unique (hR.congr_of_eventuallyEq he)
  simpa only [mul_neg_one] using hh

/-- The argument derivative of the lower actual-`K` connection, with its chain-rule sign. -/
theorem besselModelK_deriv_neg_lower {a : ℝ} (ha : -1 < a) {w : ℂ} (hw : w.im < 0) :
    -deriv (besselModelK a) (-w) =
      Complex.exp (-((Real.pi:ℂ)*Complex.I*(a:ℂ)))*deriv (besselModelK a) w-
        (Real.pi:ℂ)*Complex.I*deriv (besselI (a:ℂ)) w := by
  have hslit : w ∈ Complex.slitPlane := Or.inr hw.ne
  have hnslit : -w ∈ Complex.slitPlane := Or.inr (by simpa using hw.ne)
  have hL := (analyticAt_besselModelK a hnslit).differentiableAt.hasDerivAt.comp w (hasDerivAt_neg' w)
  have hR := ((analyticAt_besselModelK a hslit).differentiableAt.hasDerivAt.const_mul
    (Complex.exp (-((Real.pi:ℂ)*Complex.I*(a:ℂ))))).sub
      ((analyticAt_besselI (a:ℂ) hslit).differentiableAt.hasDerivAt.const_mul ((Real.pi:ℂ)*Complex.I))
  have he : (fun z : ℂ => besselModelK a (-z)) =ᶠ[𝓝 w]
      (fun z => Complex.exp (-((Real.pi:ℂ)*Complex.I*(a:ℂ)))*besselModelK a z-
        (Real.pi:ℂ)*Complex.I*besselI (a:ℂ) z) := by
    have hU : {z : ℂ | z.im < 0} ∈ 𝓝 w := (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hw
    filter_upwards [hU] with z hz
    exact besselModelK_neg_lower ha hz
  have hh := hL.unique (hR.congr_of_eventuallyEq he)
  simpa only [mul_neg_one] using hh

end PainleveOrthogonalSymplectic
