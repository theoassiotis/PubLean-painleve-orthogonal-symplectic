module

public import InverseWishart.LaguerreProjection
import InverseWishart.PositiveProduct
import InverseWishart.FiniteKernelTransport
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The inverse first moment of the finite Laguerre projection kernel. -/

open Filter MeasureTheory Set
open scoped BigOperators Polynomial Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open InverseWishart InverseWishart.Draft

private theorem integrableOn_eval_mul_laguerreWeight (q : ℝ[X]) {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun x => q.eval x * laguerreWeight a x) (Ioi 0) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun x => (p + q).eval x * laguerreWeight a x) =
        (fun x => p.eval x * laguerreWeight a x) + (fun x => q.eval x * laguerreWeight a x) by
      funext x
      change (p + q).eval x * laguerreWeight a x = _ + _
      rw [Polynomial.eval_add, add_mul]]
    exact hp.add hq
  | monomial n c =>
    have hpos : 0 < a + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hi : IntegrableOn (fun x : ℝ => c * (Real.exp (-x) * x ^ (a + (n : ℝ) + 1 - 1)))
        (Ioi 0) := (Real.GammaIntegral_convergent hpos).const_mul c
    apply IntegrableOn.congr_fun hi _ measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    dsimp only
    rw [Polynomial.eval_monomial]
    change c * (Real.exp (-x) * x ^ (a + (n : ℝ) + 1 - 1)) = c * x ^ n * (x ^ a * Real.exp (-x))
    simp only [add_sub_cancel_right, Real.rpow_add hx', Real.rpow_natCast]
    ring

private theorem tendsto_eval_mul_laguerreWeight (q : ℝ[X]) (a : ℝ) :
    Tendsto (fun x => q.eval x * laguerreWeight a x) atTop (𝓝 0) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add, add_mul, zero_add] using hp.add hq
  | monomial n c =>
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + (n : ℝ)) 1 zero_lt_one).const_mul c
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Polynomial.eval_monomial]
    change c * (x ^ (a + (n : ℝ)) * Real.exp (-1 * x)) = c * x ^ n * (x ^ a * Real.exp (-x))
    simp only [neg_mul, one_mul, Real.rpow_add hx, Real.rpow_natCast]
    ring

private theorem hasDerivAt_laguerreWeight (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (laguerreWeight a) (a * laguerreWeight (a - 1) x - laguerreWeight a x) x := by
  have hd := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).mul (hasDerivAt_neg x).exp
  convert hd using 1
  · rfl
  · change a * (x ^ (a - 1) * Real.exp (-x)) - x ^ a * Real.exp (-x) = _
    ring

private theorem integral_positiveLebesgue_eq_setIntegral (f : ℝ → ℝ) :
    (∫ x : Positive, f x.val ∂positiveLebesgue) = ∫ x in Ioi (0 : ℝ), f x := by
  rw [← positiveLebesgue_map_coe,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integral_map]

private theorem integral_laguerre_mul_derivative_eq_zero (a : ℝ) (ha : -1 < a) (n : ℕ) :
    (∫ x : Positive, monicLaguerre a n x.val * (monicLaguerrePolynomial a n).derivative.eval x.val *
      laguerreWeight a x.val ∂positiveLebesgue) = 0 := by
  let q := monicLaguerrePolynomial a n
  have hS (j : ℕ) (hj : j ∈ q.derivative.support) : j < n := by
    have hj' : q.coeff (j + 1) ≠ 0 := by
      intro hz
      exact (Polynomial.mem_support_iff.mp hj) (by simp [Polynomial.coeff_derivative, hz])
    have hle := Polynomial.le_natDegree_of_ne_zero hj'
    rw [(monicLaguerrePolynomial_degree a ha n).1] at hle
    omega
  have hSummand (j : ℕ) (hj : j ∈ q.derivative.support) : Integrable (fun x : Positive =>
      q.derivative.coeff j * (monicLaguerre a n x.val * x.val ^ j * laguerreWeight a x.val))
      positiveLebesgue := ((laguerre_monomial_moment a ha (hS j hj).le).1).const_mul _
  have hfun : (fun x : Positive => monicLaguerre a n x.val * q.derivative.eval x.val *
      laguerreWeight a x.val) = (fun x : Positive => ∑ j ∈ q.derivative.support,
        q.derivative.coeff j * (monicLaguerre a n x.val * x.val ^ j * laguerreWeight a x.val)) := by
    funext x
    rw [Polynomial.eval_eq_sum]
    simp only [Polynomial.sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∫ x : Positive, monicLaguerre a n x.val * q.derivative.eval x.val *
    laguerreWeight a x.val ∂positiveLebesgue) = _
  rw [hfun, integral_finsetSum _ hSummand]
  apply Finset.sum_eq_zero
  intro j hj
  rw [integral_const_mul, (laguerre_monomial_moment a ha (hS j hj).le).2,
    ite_eq_right (hS j hj).ne, mul_zero]

private theorem laguerre_shifted_normSq (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : Positive => (monicLaguerre a n x.val) ^ 2 * laguerreWeight (a - 1) x.val)
        positiveLebesgue ∧
    (∫ x : Positive, (monicLaguerre a n x.val) ^ 2 * laguerreWeight (a - 1) x.val
        ∂positiveLebesgue) = laguerreNormSq a n / a := by
  have ha' : -1 < a := by linarith
  let q := monicLaguerrePolynomial a n
  let u (x : ℝ) := q.eval x ^ 2 * laguerreWeight (a - 1) x
  let v (x : ℝ) := q.eval x ^ 2 * laguerreWeight a x
  let w (x : ℝ) := q.eval x * q.derivative.eval x * laguerreWeight a x
  have hu : IntegrableOn u (Ioi 0) := by
    simpa only [u, pow_two, Polynomial.eval_mul] using
      integrableOn_eval_mul_laguerreWeight (q * q) (by linarith : -1 < a - 1)
  have hv : IntegrableOn v (Ioi 0) := by
    simpa only [v, pow_two, Polynomial.eval_mul] using integrableOn_eval_mul_laguerreWeight (q * q) ha'
  have hw : IntegrableOn w (Ioi 0) := by
    simpa only [w, Polynomial.eval_mul] using
      integrableOn_eval_mul_laguerreWeight (q * q.derivative) ha'
  have hi : IntegrableOn (fun x => a * u x - v x + 2 * w x) (Ioi 0) :=
    ((hu.const_mul a).sub hv).add (hw.const_mul 2)
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt v (a * u x - v x + 2 * w x) x := by
    convert ((q.hasDerivAt x).pow 2).mul (hasDerivAt_laguerreWeight a hx) using 1
    change a * u x - v x + 2 * w x = (2 : ℕ) * q.eval x ^ (2 - 1 : ℕ) * q.derivative.eval x *
      laguerreWeight a x + q.eval x ^ 2 * (a * laguerreWeight (a - 1) x - laguerreWeight a x)
    norm_num [u, v, w]
    ring
  have hcont : ContinuousAt v 0 := by
    apply ((q.continuous.continuousAt : ContinuousAt q.eval 0).pow 2).mul
    exact (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).mul (by fun_prop)
  have hinfty : Tendsto v atTop (𝓝 0) := by
    simpa only [v, pow_two, Polynomial.eval_mul] using tendsto_eval_mul_laguerreWeight (q * q) a
  have hzero : v 0 = 0 := by
    simp [v, laguerreWeight, Real.zero_rpow ha.ne']
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
    (fun x hx => hD x hx) hi hinfty
  have hsplit (A B : ℝ → ℝ) (hA : IntegrableOn A (Ioi 0) volume)
      (hB : IntegrableOn B (Ioi 0) volume) :
      (∫ x in Ioi (0 : ℝ), A x + B x) = (∫ x in Ioi (0 : ℝ), A x) + ∫ x in Ioi (0 : ℝ), B x :=
    integral_add hA hB
  have hsub (A B : ℝ → ℝ) (hA : IntegrableOn A (Ioi 0) volume)
      (hB : IntegrableOn B (Ioi 0) volume) :
      (∫ x in Ioi (0 : ℝ), A x - B x) = (∫ x in Ioi (0 : ℝ), A x) - ∫ x in Ioi (0 : ℝ), B x :=
    integral_sub hA hB
  rw [hzero, sub_zero, hsplit (fun x => a * u x - v x) (fun x => 2 * w x)
      ((hu.const_mul a).sub hv) (hw.const_mul 2), hsub (fun x => a * u x) v (hu.const_mul a) hv,
      integral_const_mul, integral_const_mul] at hF
  have hvE : (∫ x in Ioi (0 : ℝ), v x) = laguerreNormSq a n := by
    rw [← integral_positiveLebesgue_eq_setIntegral]
    simpa [v, q, eval_monicLaguerrePolynomial a ha' n, pow_two] using
      (laguerreOrthogonality a ha' n n).2
  have hwE : (∫ x in Ioi (0 : ℝ), w x) = 0 := by
    rw [← integral_positiveLebesgue_eq_setIntegral]
    simpa only [w, q, eval_monicLaguerrePolynomial a ha' n] using
      integral_laguerre_mul_derivative_eq_zero a ha' n
  have huE : (∫ x in Ioi (0 : ℝ), u x) = laguerreNormSq a n / a := by
    apply (eq_div_iff ha.ne').2
    rw [hvE, hwE] at hF
    linarith
  have hmap := (MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))).integrable_map_iff
    (μ := positiveLebesgue) (g := u)
  rw [positiveLebesgue_map_coe] at hmap
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, u, q, eval_monicLaguerrePolynomial a ha' n] using hmap.mp hu
  · rw [← integral_positiveLebesgue_eq_setIntegral u] at huE
    simpa only [u, q, eval_monicLaguerrePolynomial a ha' n] using huE

/-- Integrating the square of each normalized Laguerre wavefunction against
`dx / x` gives the same value `1/a`. -/
theorem laguerreWavefunction_sq_div_integral (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : Positive => laguerreWavefunction a n x ^ 2 / x.val) positiveLebesgue ∧
    (∫ x : Positive, laguerreWavefunction a n x ^ 2 / x.val ∂positiveLebesgue) = 1 / a := by
  have ha' : -1 < a := by linarith
  have hn : 0 < laguerreNormSq a n := laguerreNormSq_pos ha' n
  have hfun : (fun x : Positive => laguerreWavefunction a n x ^ 2 / x.val) =
      (fun x : Positive => (monicLaguerre a n x.val ^ 2 * laguerreWeight (a - 1) x.val) /
        laguerreNormSq a n) := by
    funext x
    have hpow := Real.rpow_add x.property (1 : ℝ) (a - 1)
    rw [show 1 + (a - 1) = a by ring, Real.rpow_one] at hpow
    have hweight : laguerreWeight a x.val = x.val * laguerreWeight (a - 1) x.val := by
      change x.val ^ a * Real.exp (-x.val) = x.val * (x.val ^ (a - 1) * Real.exp (-x.val))
      rw [hpow, mul_assoc]
    rw [laguerreWavefunction, div_pow, mul_pow, Real.sq_sqrt (laguerreWeight_pos a x).le,
      Real.sq_sqrt hn.le, hweight]
    field_simp [x.property.ne', hn.ne']
  rw [hfun]
  obtain ⟨hi, hE⟩ := laguerre_shifted_normSq a ha n
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, hE]
  field_simp [ha.ne', hn.ne']

/-- The finite Laguerre one-point function gives mean inverse sum `N/a`. -/
theorem integral_laguerreKernel_div (a : ℝ) (ha : 0 < a) (N : ℕ) :
    Integrable (fun x : Positive => laguerreKernel a N x x / x.val) positiveLebesgue ∧
    (∫ x : Positive, laguerreKernel a N x x / x.val ∂positiveLebesgue) = (N : ℝ) / a := by
  have ha' : -1 < a := by linarith
  simp_rw [laguerreKernel_eq_projection a ha', Finset.sum_div, ← pow_two]
  have hI (i : Fin N) := laguerreWavefunction_sq_div_integral a ha i.val
  refine ⟨integrable_finsetSum _ fun i _ => (hI i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hI i).1]
  simp_rw [fun i : Fin N => (hI i).2]
  simp [div_eq_mul_inv]

private theorem reciprocalPositive_integral {c : ℝ} (hc : 0 < c) (f : Positive → ℝ) :
    let g := fun y : Positive => (c / y.val ^ 2) * f (reciprocalPositive hc y)
    (Integrable f positiveLebesgue ↔ Integrable g positiveLebesgue) ∧
    (∫ x, f x ∂positiveLebesgue) = ∫ y, g y ∂positiveLebesgue := by
  dsimp only
  let F : ℝ → ℝ := fun x => if hx : 0 < x then f ⟨x, hx⟩ else 0
  let G : ℝ → ℝ := fun y => (c / y ^ 2) * F (c / y)
  have hderiv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun y : ℝ => c / y) (-(c / t ^ 2)) (Ioi 0) t := by
    have ht' : 0 < t := ht
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_inv (𝕜 := ℝ) ht'.ne').const_mul c using 1
    · funext x
      exact div_eq_mul_inv _ _
    · ring
  have hinj : InjOn (fun t : ℝ => c / t) (Ioi 0) := by
    intro y hy z hz heq
    have hy' : 0 < y := hy
    have hz' : 0 < z := hz
    exact (mul_left_cancel₀ hc.ne' ((div_eq_div_iff hy'.ne' hz'.ne').mp heq)).symm
  have hImage : (fun t : ℝ => c / t) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact div_pos hc hy
    · intro hx
      have hx' : 0 < x := hx
      refine ⟨c / x, div_pos hc hx', ?_⟩
      field_simp [hc.ne', hx'.ne']
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj (g := F)
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj F
  simp only [hImage, abs_neg, abs_of_nonneg (div_nonneg hc.le (sq_nonneg _) : 0 ≤ c / _ ^ 2),
    smul_eq_mul, ← integral_positiveLebesgue_eq_setIntegral] at hi he
  have hF : F ∘ (Subtype.val : Positive → ℝ) = f := funext fun x => dite_eq_left x.property
  have hG : G ∘ (Subtype.val : Positive → ℝ) =
      fun x => (c / x.val ^ 2) * f (reciprocalPositive hc x) := by
    funext x
    change (c / x.val ^ 2) * F (c / x.val) = _
    simp only [F, dite_eq_left (div_pos hc x.property)]
    rfl
  have hmap (A : ℝ → ℝ) : IntegrableOn A (Ioi 0) volume ↔
      Integrable (A ∘ (Subtype.val : Positive → ℝ)) positiveLebesgue := by
    rw [← (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integrable_map_iff,
      positiveLebesgue_map_coe]
    rfl
  change IntegrableOn F (Ioi 0) volume ↔ IntegrableOn G (Ioi 0) volume at hi
  have hi' := (hmap F).symm.trans (hi.trans (hmap G))
  change (∫ x, (F ∘ Subtype.val) x ∂positiveLebesgue) =
    ∫ x, (G ∘ Subtype.val) x ∂positiveLebesgue at he
  rw [hF, hG] at hi' he
  exact ⟨hi', he⟩

/-- For every positive rank, the weighted native reciprocal kernel has total
mass `1/a` in the paper's quarter-scale convention. -/
theorem integral_scaledInverseLaguerreKernel_firstMean (a : ℝ) (ha : 0 < a)
    {N : ℕ} (hN : 0 < N) :
    Integrable (fun x : Positive => x.val / 2 * scaledInverseLaguerreKernel a N x x)
        positiveLebesgue ∧
    (∫ x : Positive, x.val / 2 * scaledInverseLaguerreKernel a N x x ∂positiveLebesgue) = 1 / a := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let c := 2 / (N : ℝ)
  have hc : 0 < c := div_pos (by norm_num) hN'
  let f := fun x : Positive => x.val / 2 * scaledInverseLaguerreKernel a N x x
  have hcomp (x : Positive) : c / x.val ^ 2 * f (reciprocalPositive hc x) =
      (laguerreKernel a N x x / x.val) / N := by
    have hinv : reciprocalPositive hc (reciprocalPositive hc x) = x := (reciprocalPositive hc).left_inv x
    dsimp only [f]
    rw [scaledKernel_eq_reciprocal a hN hc rfl, hinv]
    change (c / x.val ^ 2) * (c / x.val / 2 * (c / ((c / x.val) * (c / x.val)) * _)) = _
    dsimp only [c]
    field_simp [hN'.ne', x.property.ne']
  have h := reciprocalPositive_integral hc f
  simp only [hcomp] at h
  have hi := integral_laguerreKernel_div a ha N
  refine ⟨h.1.mpr (hi.1.div_const _), ?_⟩
  rw [show (fun x => x.val / 2 * scaledInverseLaguerreKernel a N x x) = f from rfl,
    h.2, integral_div, hi.2]
  field_simp [hN'.ne', ha.ne']

end SymplecticOrthogonal
