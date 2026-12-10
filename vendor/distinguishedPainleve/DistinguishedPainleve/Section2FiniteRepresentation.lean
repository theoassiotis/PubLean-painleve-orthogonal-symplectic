import DistinguishedPainleve.Section2LaguerreAnalytic
import DistinguishedPainleve.Section2WinnDeterminant
import JointMoments.FiniteCharacteristicHankel

/-! The specialization and probability normalization of Proposition 2.2,
equations (42)–(44) of arXiv:2009.04760v3. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

private theorem cauchyMass_eq_laguerreMass (N : ℕ) (s : ℝ) :
    (N.factorial : ℂ) * (JointMoments.huaPickrellNormalizer N s : ℂ) =
      ((Real.pi : ℂ) ^ N / (2 : ℂ) ^ (((N : ℂ) + 2 * (s : ℂ) - 1) * (N : ℂ)) *
      (∏ j : Fin N, (Complex.Gamma ((s : ℂ) + 1 + (j.val : ℂ)) ^ 2)⁻¹)) *
      (laguerreMassConstant N s : ℂ) := by
  have hG : JointMoments.finiteGammaProduct N s =
      (∏ j : Fin N, Real.Gamma (j.val + 1) * Real.Gamma (2 * s + j.val + 1)) *
      (∏ j : Fin N, (Real.Gamma (s + 1 + j.val) ^ 2)⁻¹) := by
    rw [← Finset.prod_mul_distrib, JointMoments.finiteGammaProduct_eq]
    let f := fun j : ℕ => Real.Gamma (j + 1) * Real.Gamma (2 * s + j + 1) *
      (Real.Gamma (s + 1 + j) ^ 2)⁻¹
    change _ = ∏ j : Fin N, f j.val
    rw [Fin.prod_univ_eq_prod_range f]
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    rw [show 2 * s + ((j : ℝ) + 1) = 2 * s + j + 1 by ring,
      show s + ((j : ℝ) + 1) = s + 1 + j by ring]
    rw [div_eq_mul_inv, mul_comm (Real.Gamma (2 * s + j + 1))]
  have h2 : (2 * Real.pi) ^ N * (2 : ℝ) ^ (-((N : ℝ) ^ 2) - 2 * s * (N : ℝ)) =
      Real.pi ^ N / (2 : ℝ) ^ (((N : ℝ) + 2 * s - 1) * (N : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (2 : ℝ), mul_right_comm,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [show ((N : ℝ) + (-((N : ℝ) ^ 2) - 2 * s * N)) =
      -(((N : ℝ) + 2 * s - 1) * N) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have he : (N.factorial : ℝ) * JointMoments.huaPickrellNormalizer N s =
      (Real.pi ^ N / (2 : ℝ) ^ (((N : ℝ) + 2 * s - 1) * (N : ℝ)) *
        (∏ j : Fin N, (Real.Gamma (s + 1 + j.val) ^ 2)⁻¹)) * laguerreMassConstant N s := by
    rw [JointMoments.huaPickrellNormalizer, h2, hG, laguerreMassConstant]
    ring
  have hc := congrArg Complex.ofReal he
  push_cast [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)] at hc
  simp_rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal]
  push_cast
  exact hc

private theorem cauchyFourierWeight_eq_source (N : ℕ) (s u : ℝ) (x : JointMoments.Row N) :
    (JointMoments.huaPickrellWeight s x : ℂ) *
      Complex.exp (Complex.I * ((u * JointMoments.traceSum x / 2 : ℝ) : ℂ)) =
    (CauchyMoments.eigenvalueVandermonde x : ℂ) ^ 2 *
      ∏ j : Fin N, Complex.exp (Complex.I * (u / 2 : ℝ) * (x j : ℂ)) /
        (1 + (x j : ℂ) ^ 2) ^ ((s : ℂ) + (N : ℂ)) := by
  have hphase : Complex.exp (Complex.I * ((u * JointMoments.traceSum x / 2 : ℝ) : ℂ)) =
      ∏ j : Fin N, Complex.exp (Complex.I * ((u / 2 : ℝ) : ℂ) * (x j : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    unfold JointMoments.traceSum
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hweight (j : Fin N) : (((1 + x j ^ 2) ^ (-(N : ℝ) - s) : ℝ) : ℂ) =
      ((1 + (x j : ℂ) ^ 2) ^ ((s : ℂ) + (N : ℂ)))⁻¹ := by
    rw [Complex.ofReal_cpow (by positivity), ← Complex.cpow_neg]
    push_cast
    congr 1
    ring
  rw [hphase, JointMoments.huaPickrellWeight]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod, hweight,
    div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  ring

/-- The positive-real part of (43), from the labeled Cauchy integral (39). -/
theorem finiteIntegralRepresentation_pos (h22 : Proposition2_2)
    (N : ℕ) (s t : ℝ) (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s) (ht : 0 < t) :
    JointMoments.normalizedTraceCharacteristic N s t = laguerrePhi N s (t : ℂ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let N := n + 1
  let u := t / (N : ℝ)
  let w := u / 2
  have hN' : (N : ℝ) ≠ 0 := by dsimp [N]; positivity
  have hu : 0 < u := div_pos ht (by dsimp [N]; positivity)
  have hw : 0 < w := half_pos hu
  have hsc : -(1 / 2 : ℝ) < (s : ℂ).re := by rwa [Complex.ofReal_re]
  have hsource := h22 N (s : ℂ) w (Nat.succ_pos n) hsc hw
  have he := JointMoments.integral_cauchyFourierWeight_eq_hankel N s u hs
  simp_rw [cauchyFourierWeight_eq_source] at he
  change _ = (N.factorial : ℂ) * JointMoments.finiteCauchyHankel N s u at he
  rw [he] at hsource
  have harg : 2 * (w : ℂ) = (t : ℂ) / (N : ℂ) := by
    dsimp [w, u]
    push_cast
    ring
  have hexp : -(N : ℂ) * (w : ℂ) = -(t : ℂ) / 2 := by
    dsimp [w, u]
    push_cast
    field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast hN']
  rw [harg, hexp] at hsource
  have hfact : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hnorm : (JointMoments.huaPickrellNormalizer N s : ℂ) ≠ 0 := by
    exact_mod_cast (JointMoments.huaPickrellNormalizer_pos N s hs).ne'
  have hmass : (laguerreMassConstant N s : ℂ) ≠ 0 := by
    exact_mod_cast (laguerreMassConstant_pos N hs).ne'
  change JointMoments.normalizedTraceCharacteristic N s t = laguerrePhi N s (t : ℂ)
  rw [JointMoments.normalizedTraceCharacteristic_eq_hankel_ratio s hs n t,
    JointMoments.finiteCauchyHankel_zero N (Nat.succ_pos n) s hs]
  change JointMoments.finiteCauchyHankel N s u / _ = _
  rw [laguerrePhi]
  apply (div_eq_iff hnorm).2
  apply mul_left_cancel₀ hfact
  rw [hsource]
  let K := (Real.pi : ℂ) ^ N / (2 : ℂ) ^ (((N : ℂ) + 2 * (s : ℂ) - 1) * (N : ℂ)) *
    (∏ j : Fin N, (Complex.Gamma ((s : ℂ) + 1 + (j.val : ℂ)) ^ 2)⁻¹)
  let E := Complex.exp (-(t : ℂ) / 2)
  let D := laguerreDeformationIntegral N (s : ℂ) ((t : ℂ) / (N : ℂ))
  let C := (laguerreMassConstant N s : ℂ)
  change K * E * D = (N.factorial : ℂ) * (E / C * D * (JointMoments.huaPickrellNormalizer N s : ℂ))
  have h : (N.factorial : ℂ) * (JointMoments.huaPickrellNormalizer N s : ℂ) = K * C :=
    cauchyMass_eq_laguerreMass N s
  calc
    K * E * D = (K * C) * (E / C * D) := by
      field_simp [show C ≠ 0 from hmass]
    _ = _ := by rw [← h]; ring

/-- Equation (43), including (t=0) by right continuity of both sides. -/
theorem finiteIntegralRepresentation : FiniteIntegralRepresentation := by
  intro N s t hN hs ht
  rcases ht.eq_or_lt with rfl | ht
  · have := JointMoments.huaPickrellFiniteLaw N s hN hs
    have hMeas : Measurable (JointMoments.normalizedTrace (N := N)) := by
      unfold JointMoments.normalizedTrace JointMoments.traceSum
      fun_prop
    have hF : Continuous (JointMoments.normalizedTraceCharacteristic N s) := by
      rw [funext (fun z => JointMoments.normalizedTraceCharacteristic_eq_charFun N s z hMeas)]
      exact MeasureTheory.continuous_charFun.comp (by fun_prop)
    have h₁ : ContinuousWithinAt (JointMoments.normalizedTraceCharacteristic N s)
        (Ioi (0 : ℝ)) 0 := hF.continuousAt.continuousWithinAt
    have h₂ := (continuousWithinAt_laguerrePhi_ofReal_zero N hs).mono
      (Ioi_subset_Ici_self (a := (0 : ℝ)))
    have heq : JointMoments.normalizedTraceCharacteristic N s =ᶠ[𝓝[Ioi (0 : ℝ)] 0]
        fun z : ℝ => laguerrePhi N s (z : ℂ) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with z hz
      exact finiteIntegralRepresentation_pos proposition2_2 N s z hN hs hz
    have : NeBot (𝓝[Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique (h₁.tendsto.congr' heq) h₂.tendsto
  · exact finiteIntegralRepresentation_pos proposition2_2 N s t hN hs ht

/-- The Laguerre mass in (44) follows at zero deformation from the
positive-time transform, the Cauchy Gamma product and right continuity. -/
theorem integral_laguerreRealIntegrand_zero {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) :
    (∫ y in positiveRows N, laguerreRealIntegrand N s 0 y) = laguerreMassConstant N s := by
  have := JointMoments.huaPickrellFiniteLaw N s hN hs
  have he := finiteIntegralRepresentation N s 0 hN hs le_rfl
  rw [JointMoments.normalizedTraceCharacteristic_zero, laguerrePhi_ofReal_eq N s
    (t := 0) le_rfl] at he
  have h := congrArg Complex.re he
  simp only [Complex.one_re, Complex.ofReal_re, neg_zero, zero_div, Real.exp_zero, one_div,
    inv_mul_eq_div] at h
  exact (div_eq_one_iff_eq (laguerreMassConstant_pos N hs).ne').mp h.symm

end

end DistinguishedPainleve
