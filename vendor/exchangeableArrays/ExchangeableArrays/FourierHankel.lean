import ExchangeableArrays.NormalizedFourierIdentities
import JointMoments.FiniteCharacteristicHankel

/-! The unshifted finite Hankel representation in the paper's time convention. -/

open MeasureTheory

namespace ExchangeableArrays

noncomputable section

theorem fourierTraceIntegral_eq_finiteCauchyHankel (N : ℕ) (hN : 0 < N)
    (s t : ℝ) (hs : -(1/2 : ℝ) < s) :
    fourierTraceIntegral N (s : ℂ) t =
      (N.factorial : ℂ) * JointMoments.finiteCauchyHankel N s (-2*t/(N : ℝ)) := by
  rw [← JointMoments.integral_cauchyFourierWeight_eq_hankel N s _ hs]
  unfold fourierTraceIntegral
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hw : cauchyDensityWeight N s x = JointMoments.huaPickrellWeight s x := by
    unfold cauchyDensityWeight JointMoments.huaPickrellWeight
    rw [squaredVandermonde_eq_eigenvalueVandermonde_sq,
      show -((N : ℝ)+s) = -(N : ℝ)-s by ring]
  dsimp only []
  rw [complexCauchyDensityWeight_ofReal, hw,
    mul_comm _ (JointMoments.huaPickrellWeight s x : ℂ)]
  apply congrArg (fun z : ℂ => (JointMoments.huaPickrellWeight s x : ℂ) * Complex.exp z)
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold normalizedRowTrace JointMoments.traceSum
  push_cast
  field_simp

theorem normalizedFourierTrace_eq_finiteCauchyHankel_ratio (N : ℕ) (hN : 0 < N)
    (s t : ℝ) (hs : -(1/2 : ℝ) < s) :
    normalizedFourierTrace N (s : ℂ) t =
      JointMoments.finiteCauchyHankel N s (-2*t/(N : ℝ)) /
        JointMoments.finiteCauchyHankel N s 0 := by
  have hsc : -(1/2 : ℝ) < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  have h0 : fourierTraceIntegral N (s : ℂ) 0 = complexCauchyNormalizer N (s : ℂ) := by
    simpa [fourierTraceIntegral] using integral_complexCauchyDensityWeight N (s : ℂ) hsc
  have hNorm : complexCauchyNormalizer N (s : ℂ) =
      (N.factorial : ℂ) * JointMoments.finiteCauchyHankel N s 0 := by
    rw [← h0, fourierTraceIntegral_eq_finiteCauchyHankel N hN s 0 hs, mul_zero, zero_div]
  have hfac : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  rw [normalizedFourierTrace, fourierTraceIntegral_eq_finiteCauchyHankel N hN s t hs,
    hNorm, mul_div_mul_left _ _ hfac]

end

end ExchangeableArrays
