module

public import ExchangeableArrays.MatrixMinors
public import ExchangeableArrays.MixedMomentLimits

/-! Limits of the elementary corner statistics and characteristic coefficients. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace ExchangeableArrays

/-- Pull Lᵖ convergence on a pushforward measure back to the original space. -/
theorem tendstoLp_comp_map {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    (μ : Measure Ω) (T : Ω → Ψ) (hT : Measurable T) {p : ℝ}
    {f : ℕ → Ψ → ℝ} {g : Ψ → ℝ} (hf : TendstoLp (μ.map T) p f g) :
    TendstoLp μ p (fun N => f N ∘ T) (g ∘ T) := by
  refine ⟨fun N => (hf.1 N).comp_of_map hT.aemeasurable,
    hf.2.1.comp_of_map hT.aemeasurable, ?_⟩
  convert hf.2.2 using 1
  funext N
  exact (eLpNorm_map_measure ((hf.1 N).sub hf.2.1).aestronglyMeasurable hT.aemeasurable).symm

/-- The minor-array argument gives exactly the corner convergence of Proposition 2.11. -/
theorem scaledElementaryOfCorner_convergence {μ : Measure InfiniteHermitian}
    [IsProbabilityMeasure μ] (hμ : IsPermutationInvariant μ)
    (d : ℕ) (hd : 0 < d) (p : ℝ) (hp : 1 ≤ p)
    (hdet : MemLp (fun H => (corner d H).det.re) (ENNReal.ofReal p) μ) :
    (∀ᵐ H ∂μ, Tendsto (fun N => scaledElementaryOfCorner N d H) atTop
      (𝓝 (symmetricLimit μ d H))) ∧
    TendstoLp μ p (fun N => scaledElementaryOfCorner N d) (symmetricLimit μ d) := by
  let ν := μ.map (minorArray d)
  let J : Index d := prefixIndex hd le_rfl
  have hJ : MemLp (fun a : Array d ℝ => a J) (ENNReal.ofReal p) ν := by
    apply (memLp_map_measure_iff (measurable_pi_apply J).aestronglyMeasurable
      (measurable_minorArray d).aemeasurable).mpr
    simpa only [Function.comp_def, minorArray, J, prefixIndex, principalMinor_range] using hdet
  obtain ⟨hae, hLp⟩ := proposition2_7 d ν (isExchangeable_map_minorArray d hμ) J p hp hJ
  have hcard : J.val.card = d := by simp [J, prefixIndex]
  rw [hcard] at hae hLp
  have hAE' := ae_of_ae_map (measurable_minorArray d).aemeasurable hae
  have hLp' := tendstoLp_comp_map μ (minorArray d) (measurable_minorArray d) hLp
  have hf (N : ℕ) : scaledUStatistic d N ∘ minorArray d = scaledElementaryOfCorner N d := by
    funext H
    exact (scaledElementaryOfCorner_eq_scaledUStatistic hd N H).symm
  have hg : condLimit ν J ∘ minorArray d = symmetricLimit μ d := by
    funext H
    simp only [symmetricLimit, dite_eq_left hd, Function.comp_apply, J, ν]
  rw [show (fun N => scaledUStatistic d N ∘ minorArray d) =
    (fun N => scaledElementaryOfCorner N d) from funext hf, hg] at hLp'
  refine ⟨?_, hLp'⟩
  filter_upwards [hAE'] with H hH
  simpa only [← scaledElementaryOfCorner_eq_scaledUStatistic hd,
    ← hg, Function.comp_apply] using hH

/-- Proposition 2.11, including the mixed absolute-moment convergence. -/
theorem proposition2_11 : Proposition2_11 := by
  intro μ _ hμ
  refine ⟨fun d p hd hp hdet => scaledElementaryOfCorner_convergence hμ d hd p hp hdet, ?_⟩
  intro l d r hdr hdet
  by_cases hl : l = 0
  · subst l
    simp only [mixedAbsProduct, Fin.prod_univ_zero]
    exact ⟨fun _ => integrable_const 1, integrable_const 1, tendsto_const_nhds⟩
  have hl' : 0 < l := Nat.pos_of_ne_zero hl
  let q := max 1 (∑ j, r j)
  have hq : 1 ≤ q := le_max_left _ _
  have hRq : (∑ j, r j) ≤ q := le_max_right _ _
  have hr (j : Fin l) : 0 < r j := (hdr j).2
  have hc (j : Fin l) := scaledElementaryOfCorner_convergence hμ (d j) (hdr j).1 q hq (hdet j)
  exact ⟨fun N => integrable_mixedAbsProduct hl' r hr hq hRq _
      (fun j => (hc j).2.1 N),
    integrable_mixedAbsProduct hl' r hr hq hRq _ (fun j => (hc j).2.2.1),
    tendsto_integral_mixedAbsProduct hl' r hr hq hRq _ _ (fun j => (hc j).2)
      (fun j => (hc j).1)⟩


/-- The coefficient limit with the normalization in Theorem 1.7. -/
def coefficientLimit (μ : Measure InfiniteHermitian) (d : ℕ) : InfiniteHermitian → ℝ :=
  fun H => (-1 : ℝ) ^ d / (d.factorial : ℝ) * symmetricLimit μ d H

/-- Factorial normalization identifies coefficients with scaled elementary statistics. -/
theorem coefficient_eq_mul_scaledElementaryOfCorner (N d : ℕ) (H : InfiniteHermitian) :
    coefficient N d H =
      (-1 : ℝ) ^ d / (d.factorial : ℝ) * scaledElementaryOfCorner N d H := by
  rw [coefficient_eq_elementaryOfCorner]
  unfold scaledElementaryOfCorner
  have hfac : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  calc
    _ = ((-1 : ℝ) ^ d * ((d.factorial : ℝ) * (d.factorial : ℝ)⁻¹)) *
        ((N : ℝ) ^ d)⁻¹ * elementaryOfCorner N d H := by
      rw [mul_inv_cancel₀ hfac, mul_one]
      rfl
    _ = _ := by ring

/-- Every coefficient has the a.e. and Lᵖ limit asserted in Theorem 1.7. -/
theorem coefficient_convergence {μ : Measure InfiniteHermitian}
    [IsProbabilityMeasure μ] (hμ : IsPermutationInvariant μ)
    (d : ℕ) (hd : 0 < d) (p : ℝ) (hp : 1 ≤ p)
    (hdet : MemLp (fun H => (corner d H).det.re) (ENNReal.ofReal p) μ) :
    (∀ᵐ H ∂μ, Tendsto (fun N => coefficient N d H) atTop
      (𝓝 (coefficientLimit μ d H))) ∧
    TendstoLp μ p (fun N => coefficient N d) (coefficientLimit μ d) := by
  obtain ⟨hae, hLp⟩ := scaledElementaryOfCorner_convergence hμ d hd p hp hdet
  constructor
  · filter_upwards [hae] with H hH
    simpa only [coefficientLimit, ← coefficient_eq_mul_scaledElementaryOfCorner] using
      (tendsto_const_nhds.mul hH : Tendsto
        (fun N => (-1 : ℝ) ^ d / (d.factorial : ℝ) * scaledElementaryOfCorner N d H)
        atTop (𝓝 ((-1 : ℝ) ^ d / (d.factorial : ℝ) * symmetricLimit μ d H)))
  · have h := tendstoLp_mul_scalar μ hp hLp
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-1 : ℝ) ^ d / (d.factorial : ℝ))
        atTop (𝓝 ((-1 : ℝ) ^ d / (d.factorial : ℝ))))
    have heq : (fun N H => (-1 : ℝ) ^ d / (d.factorial : ℝ) *
        scaledElementaryOfCorner N d H) = (fun N => coefficient N d) := by
      funext N H
      exact (coefficient_eq_mul_scaledElementaryOfCorner N d H).symm
    rw [heq] at h
    exact h


/-- The first two (real-exponent) conclusions of Theorem 1.7, with an explicit
choice of the limiting coefficients for assembly with the integer formula. -/
theorem theorem1_7_real_convergence (μ : Measure InfiniteHermitian)
    [IsProbabilityMeasure μ] (hμ : IsPermutationInvariant μ) (m : ℕ) (p : ℝ)
    (hp : 1 ≤ p)
    (hdet : ∀ d, 0 < d → d ≤ m →
      MemLp (fun H => (corner d H).det.re) (ENNReal.ofReal p) μ) :
    (∀ d, 0 < d → d ≤ m →
      (∀ᵐ H ∂μ, Tendsto (fun N => coefficient N d H) atTop
        (𝓝 (coefficientLimit μ d H))) ∧
      TendstoLp μ p (fun N => coefficient N d) (coefficientLimit μ d)) ∧
    (∀ r : Fin m → ℝ, (∀ j, 0 ≤ r j) → (∑ j, r j) = p →
      (∀ N, Integrable (mixedAbsProduct r (fun j => coefficient N (j.val + 1))) μ) ∧
      Integrable (mixedAbsProduct r (fun j => coefficientLimit μ (j.val + 1))) μ ∧
      Tendsto (fun N => ∫ H, mixedAbsProduct r (fun j => coefficient N (j.val + 1)) H ∂μ)
        atTop (𝓝 (∫ H, mixedAbsProduct r (fun j => coefficientLimit μ (j.val + 1)) H ∂μ))) := by
  refine ⟨fun d hd hdm => coefficient_convergence hμ d hd p hp (hdet d hd hdm), ?_⟩
  intro r hr hsum
  by_cases hm : m = 0
  · subst m
    simp only [mixedAbsProduct, Fin.prod_univ_zero]
    exact ⟨fun _ => integrable_const 1, integrable_const 1, tendsto_const_nhds⟩
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  have hc (j : Fin m) := coefficient_convergence hμ (j.val + 1) (by omega) p hp
    (hdet (j.val + 1) (by omega) (by omega))
  exact ⟨fun N => integrable_mixedAbsProduct_nonneg hm' r hr hp hsum.le _
      (fun j => (hc j).2.1 N),
    integrable_mixedAbsProduct_nonneg hm' r hr hp hsum.le _ (fun j => (hc j).2.2.1),
    tendsto_integral_mixedAbsProduct_nonneg hm' r hr hp hsum.le _ _
      (fun j => (hc j).2) (fun j => (hc j).1)⟩

end ExchangeableArrays
