module

public import ExchangeableArrays.ComplexCauchyNormalizer

/-! Cancellation and restoration of the common normalizer in Lemma 4.1. -/

@[expose] public section

noncomputable section
open Filter Set
open scoped BigOperators Topology

namespace ExchangeableArrays

def normalizedFourierTrace (N : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  fourierTraceIntegral N s t / complexCauchyNormalizer N s

def normalizedShiftedFourier {l : ℕ} (n : Fin l → ℕ) (N : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  shiftedFourierMoment n N s t / complexCauchyNormalizer N s

theorem iteratedDeriv_normalizedFourierTrace (N : ℕ) (s : ℂ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (normalizedFourierTrace N s) t =
      iteratedDeriv m (fourierTraceIntegral N s) t / complexCauchyNormalizer N s := by
  unfold normalizedFourierTrace
  simp only [div_eq_mul_inv, iteratedDeriv_mul_const_field]

/-- The polynomial identity continues on the full complex parameter domain,
with the same nonzero normalization on each side of the identity. -/
theorem normalizedShiftedFourier_eq_derivativePolynomial_of_integer_tail {l : ℕ}
    (n : Fin l → ℕ) (N D : ℕ) (t : ℝ) (P : Fin (D+1) → Polynomial ℂ)
    (hD : D ≤ shiftedWeightedDegree n) (b : ℕ)
    (hb : ((shiftedWeightedDegree n : ℝ) - 1) / 2 < b)
    (hInteger : ∀ k : ℕ, b ≤ k → normalizedShiftedFourier n N (k : ℂ) t =
      ∑ m : Fin (D+1), (P m).eval (k : ℂ) *
        iteratedDeriv m.val (normalizedFourierTrace N (k : ℂ)) t) :
    ∀ s : ℂ, ((shiftedWeightedDegree n : ℝ) - 1) / 2 < s.re →
      normalizedShiftedFourier n N s t = ∑ m : Fin (D+1), (P m).eval s *
        iteratedDeriv m.val (normalizedFourierTrace N s) t := by
  have hCancel (s : ℂ) (hs : ((shiftedWeightedDegree n : ℝ) - 1) / 2 < s.re) :
      (normalizedShiftedFourier n N s t = ∑ m : Fin (D+1), (P m).eval s *
        iteratedDeriv m.val (normalizedFourierTrace N s) t) ↔
      (shiftedFourierMoment n N s t = ∑ m : Fin (D+1), (P m).eval s *
        iteratedDeriv m.val (fourierTraceIntegral N s) t) := by
    have hn : (0 : ℝ) ≤ shiftedWeightedDegree n := by positivity
    have hZ := complexCauchyNormalizer_ne_zero N s (by linarith)
    simp_rw [normalizedShiftedFourier, iteratedDeriv_normalizedFourierTrace,
      ← mul_div_assoc, ← Finset.sum_div]
    exact div_left_inj' hZ
  have hRaw k (hk : b ≤ k) : shiftedFourierMoment n N (k : ℂ) t =
      ∑ m : Fin (D+1), (P m).eval (k : ℂ) *
        iteratedDeriv m.val (fourierTraceIntegral N (k : ℂ)) t := by
    have hK : (b : ℝ) ≤ k := by exact_mod_cast hk
    exact (hCancel (k : ℂ) (by rw [Complex.natCast_re]; exact hb.trans_le hK)).mp (hInteger k hk)
  intro s hs
  exact (hCancel s hs).mpr
    (shiftedFourierMoment_eq_derivativePolynomial_of_integer_tail n N D t P hD b hb hRaw s hs)

/-- A positive-axis formula for the normalised moment, including a singular
quotient, extends to zero by its right-hand limit. -/
theorem normalizedShiftedFourier_right_limit {l : ℕ} (n : Fin l → ℕ) (N : ℕ) (s : ℂ)
    (hs : (shiftedWeightedDegree n : ℝ) < 2 * s.re + 1) (g : ℝ → ℂ)
    (hg : ∀ t : ℝ, 0 < t → g t = normalizedShiftedFourier n N s t) :
    Tendsto g (nhdsWithin 0 (Ioi 0)) (𝓝 (normalizedShiftedFourier n N s 0)) := by
  apply tendsto_from_right_of_eqOn ?_ hg
  exact ((continuous_shiftedFourierMoment n N s hs).div_const _).continuousAt

end ExchangeableArrays
