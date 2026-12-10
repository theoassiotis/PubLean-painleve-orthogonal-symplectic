module

public import ExchangeableArrays.CharacteristicLimits
public import ExchangeableArrays.HaarDerivativeIdentities
public import ExchangeableArrays.MatrixLimits

/-! The finite characteristic derivative expansion commutes with the
exchangeable-array (L^p) limit. -/

@[expose] public section

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ExchangeableArrays

noncomputable section

/-- Pass a finite linear combination, with convergent scalar coefficients,
through the common (L^p) limit. -/
theorem tendstoLp_finset_weightedSum {Ω E 𝕜 ι : Type*} [MeasurableSpace Ω]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (μ : Measure Ω) {p : ℝ} (hp : 1 ≤ p) (S : Finset ι)
    {F : ι → ℕ → Ω → E} {G : ι → Ω → E} {a : ι → ℕ → 𝕜} {b : ι → 𝕜}
    (hF : ∀ i, TendstoLp μ p (F i) (G i))
    (ha : ∀ i ∈ S, Tendsto (a i) atTop (𝓝 (b i))) :
    TendstoLp μ p (fun N x => ∑ i ∈ S, a i N • F i N x)
      (fun x => ∑ i ∈ S, b i • G i x) := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q, ← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let : Fact (1 ≤ q) := ⟨hq⟩
  let f (N : ℕ) : Ω → E := fun x => ∑ i ∈ S, a i N • F i N x
  let g : Ω → E := fun x => ∑ i ∈ S, b i • G i x
  have hf (N : ℕ) : MemLp (f N) q μ :=
    memLp_finsetSum S (fun i _ => ((hF i).1 N).const_smul (a i N))
  have hg : MemLp g q μ :=
    memLp_finsetSum S (fun i _ => (hF i).2.1.const_smul (b i))
  refine ⟨hf, hg, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mp ?_⟩
  have ef (N : ℕ) :
      (hf N).toLp (f N) = ∑ i ∈ S, a i N • ((hF i).1 N).toLp (F i N) := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp (hf N)).trans ?_
    filter_upwards [(Lp.coeFn_finsetSum S _).trans <| eventuallyEq_sum fun i _ =>
      (Lp.coeFn_smul (a i N) (((hF i).1 N).toLp (F i N))).trans <|
        (MemLp.coeFn_toLp ((hF i).1 N)).mono (fun _ hx => congrArg (a i N • ·) hx)] with x hx
    simpa only [f, Finset.sum_apply] using hx.symm
  have eg :
      hg.toLp g = ∑ i ∈ S, b i • (hF i).2.1.toLp (G i) := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp hg).trans ?_
    filter_upwards [(Lp.coeFn_finsetSum S _).trans <| eventuallyEq_sum fun i _ =>
      (Lp.coeFn_smul (b i) ((hF i).2.1.toLp (G i))).trans <|
        (MemLp.coeFn_toLp (hF i).2.1).mono (fun _ hx => congrArg (b i • ·) hx)] with x hx
    simpa only [g, Finset.sum_apply] using hx.symm
  simp only [ef, eg]
  apply tendsto_finsetSum
  intro i hi
  exact (ha i hi).smul ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (hF i).1 _ (hF i).2.1).mpr (hF i).2.2)


/-- The finite real derivative statistic after using the matrix coefficient
formula for every normalized elementary polynomial. -/
def normalizedXiOfMatrix (N n : ℕ) (H : InfiniteHermitian) : ℝ :=
  ∑ l ∈ range (n+1), scaledCharacteristicCoefficient N n l * (l.factorial : ℝ) *
    coefficient N l H

theorem tendstoLp_normalizedXiOfMatrix {μ : Measure InfiniteHermitian} {p : ℝ}
    (hp : 1 ≤ p) (n : ℕ)
    (hc : ∀ d, TendstoLp μ p (fun N => coefficient N d) (coefficientLimit μ d)) :
    TendstoLp μ p (fun N => normalizedXiOfMatrix N n)
      (fun H => (n.factorial : ℝ) * coefficientLimit μ n H) := by
  let a (l N : ℕ) := scaledCharacteristicCoefficient N n l * (l.factorial : ℝ)
  let b (l : ℕ) : ℝ := if l = n then (l.factorial : ℝ) else 0
  have ha (l : ℕ) (hl : l ∈ range (n+1)) : Tendsto (a l) atTop (𝓝 (b l)) := by
    obtain h | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hl))
    · simpa [a, b, h.ne] using
        (tendsto_scaledCharacteristicCoefficient_of_lt h).mul_const (l.factorial : ℝ)
    · simpa [a, b] using
        (tendsto_scaledCharacteristicCoefficient_top l).mul_const (l.factorial : ℝ)
  have hsum (H : InfiniteHermitian) :
      (∑ l ∈ range (n+1), b l • coefficientLimit μ l H) =
        (n.factorial : ℝ) * coefficientLimit μ n H := by
    simp only [b, smul_eq_mul, ite_mul, zero_mul]
    simp
  have h := tendstoLp_finset_weightedSum μ hp (range (n+1)) hc ha
  rw [show (fun H => ∑ l ∈ range (n+1), b l • coefficientLimit μ l H) =
    (fun H => (n.factorial : ℝ) * coefficientLimit μ n H) from funext hsum] at h
  exact h


/-- The isometric real inclusion preserves the common (L^p) limit. -/
theorem tendstoLp_complex_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {F : ℕ → Ω → ℝ} {G : Ω → ℝ} (h : TendstoLp μ p F G) :
    TendstoLp μ p (fun N x => (F N x : ℂ)) (fun x => (G x : ℂ)) := by
  have he {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
      eLpNorm (fun x => (f x : ℂ)) (ENNReal.ofReal p) μ = eLpNorm f (ENNReal.ofReal p) μ :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
      (ae_of_all _ fun x => Complex.norm_real (f x))
  have hm {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
      MemLp (fun x => (f x : ℂ)) (ENNReal.ofReal p) μ :=
    (he hf.aestronglyMeasurable).trans_lt hf
  refine ⟨fun N => hm (h.1 N), hm h.2.1, h.2.2.congr ?_⟩
  intro N
  rw [show ((fun x => (F N x : ℂ)) - (fun x => (G x : ℂ))) =
      (fun x => ((F N - G) x : ℂ)) from funext (fun _ => by simp)]
  exact (he ((h.1 N).aestronglyMeasurable.sub h.2.1.aestronglyMeasurable)).symm

/-- The complex derivative normalization is the finite convolution of the
normalized real terms, with the same phase as Proposition 3.1. -/
def normalizedTwistedXiOfMatrix (N n : ℕ) (H : InfiniteHermitian) : ℂ :=
  ∑ j ∈ range (n+1), (-Complex.I)^j * (n.choose j : ℂ) * (normalizedXiOfMatrix N (n-j) H : ℂ)

theorem tendstoLp_normalizedTwistedXiOfMatrix {μ : Measure InfiniteHermitian} {p : ℝ}
    (hp : 1 ≤ p) (n : ℕ)
    (hc : ∀ d, TendstoLp μ p (fun N => coefficient N d) (coefficientLimit μ d)) :
    TendstoLp μ p (fun N => normalizedTwistedXiOfMatrix N n)
      (fun H => ∑ j ∈ range (n+1), (-Complex.I)^j * (n.choose j : ℂ) *
        ((n-j).factorial * coefficientLimit μ (n-j) H : ℂ)) := by
  change TendstoLp μ p (fun N H => normalizedTwistedXiOfMatrix N n H) _
  have h (j : ℕ) := tendstoLp_complex_ofReal (tendstoLp_normalizedXiOfMatrix hp (n-j) hc)
  simpa only [normalizedTwistedXiOfMatrix, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
    using (tendstoLp_finset_weightedSum μ hp (range (n+1)) h
      (fun j _ => (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-Complex.I)^j * (n.choose j : ℂ))
        atTop (𝓝 ((-Complex.I)^j * (n.choose j : ℂ))))))

theorem twistedCharacteristicXi_div_eq_sum_normalized_real {N : ℕ} (hN : 0 < N)
    (n : ℕ) (x : Fin N → ℝ) :
    twistedCharacteristicXi N n x / (N : ℂ)^n =
      ∑ j ∈ range (n+1), (-Complex.I)^j * (n.choose j : ℂ) *
        ((characteristicXi N (n-j) x / (N : ℝ)^(n-j) : ℝ) : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [twistedCharacteristicXi, Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  push_cast
  rw [show (N : ℂ)^n = (N : ℂ)^j * (N : ℂ)^(n-j) by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]]
  field_simp


/-- Pointwise limits of all the matrix coefficients give the paper's real
derivative limit on the same matrix. -/
theorem tendsto_normalizedXiOfMatrix {μ : Measure InfiniteHermitian}
    (H : InfiniteHermitian) (n : ℕ)
    (hc : ∀ d, Tendsto (fun N => coefficient N d H) atTop (𝓝 (coefficientLimit μ d H))) :
    Tendsto (fun N => normalizedXiOfMatrix N n H) atTop
      (𝓝 ((n.factorial : ℝ) * coefficientLimit μ n H)) := by
  have ht (l : ℕ) (hl : l ∈ range (n+1)) :
      Tendsto (fun N => scaledCharacteristicCoefficient N n l * (l.factorial : ℝ) *
        coefficient N l H) atTop
        (𝓝 (if l = n then (l.factorial : ℝ) * coefficientLimit μ l H else 0)) := by
    obtain h | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hl))
    · simpa [h.ne] using
        ((tendsto_scaledCharacteristicCoefficient_of_lt h).mul_const (l.factorial : ℝ)).mul (hc l)
    · simpa using
        ((tendsto_scaledCharacteristicCoefficient_top l).mul_const (l.factorial : ℝ)).mul (hc l)
  simpa [normalizedXiOfMatrix] using tendsto_finsetSum (range (n+1)) ht

theorem tendsto_normalizedTwistedXiOfMatrix {μ : Measure InfiniteHermitian}
    (H : InfiniteHermitian) (n : ℕ)
    (hc : ∀ d, Tendsto (fun N => coefficient N d H) atTop (𝓝 (coefficientLimit μ d H))) :
    Tendsto (fun N => normalizedTwistedXiOfMatrix N n H) atTop
      (𝓝 (∑ j ∈ range (n+1), (-Complex.I)^j * (n.choose j : ℂ) *
        ((n-j).factorial * coefficientLimit μ (n-j) H : ℂ))) := by
  unfold normalizedTwistedXiOfMatrix
  apply tendsto_finsetSum
  intro j _
  have ht := (Complex.continuous_ofReal.tendsto _).comp (tendsto_normalizedXiOfMatrix H (n-j) hc)
  simpa only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_natCast] using
    ht.const_mul ((-Complex.I)^j * (n.choose j : ℂ))


theorem tendstoLp_norm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ} {F : ℕ → Ω → E} {G : Ω → E} (h : TendstoLp μ p F G) :
    TendstoLp μ p (fun N x => ‖F N x‖) (fun x => ‖G x‖) := by
  refine ⟨fun N => (h.1 N).norm, h.2.1.norm, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2
    (fun _ => bot_le) fun N => ?_
  apply eLpNorm_mono_ae ((h.1 N).aestronglyMeasurable.norm.sub h.2.1.aestronglyMeasurable.norm)
  exact ae_of_all _ (fun x => abs_norm_sub_norm_le (F N x) (G x))

/-- Uniform integrability gives convergence of products of real powers of
norms, including zero exponents. -/
theorem tendsto_integral_mixedNormProduct {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ] {k : ℕ} (hk : 0 < k)
    (r : Fin k → ℝ) (hr : ∀ j, 0 ≤ r j) {p : ℝ} (hp : 1 ≤ p) (hR : (∑ j, r j) ≤ p)
    (F : Fin k → ℕ → Ω → E) (G : Fin k → Ω → E)
    (hLp : ∀ j, TendstoLp μ p (F j) (G j))
    (hAe : ∀ j, ∀ᵐ x ∂μ, Tendsto (fun N => F j N x) atTop (𝓝 (G j x))) :
    (∀ N, Integrable (fun x => ∏ j, ‖F j N x‖ ^ r j) μ) ∧
    Integrable (fun x => ∏ j, ‖G j x‖ ^ r j) μ ∧
    Tendsto (fun N => ∫ x, ∏ j, ‖F j N x‖ ^ r j ∂μ) atTop
      (𝓝 (∫ x, ∏ j, ‖G j x‖ ^ r j ∂μ)) := by
  have hN j := tendstoLp_norm (hLp j)
  have hae (j : Fin k) := (hAe j).mono (fun _ hx => hx.norm)
  have eF (N : ℕ) : mixedAbsProduct r (fun j x => ‖F j N x‖) =
      (fun x => ∏ j, ‖F j N x‖ ^ r j) := by ext x; simp [mixedAbsProduct]
  have eG : mixedAbsProduct r (fun j x => ‖G j x‖) =
      (fun x => ∏ j, ‖G j x‖ ^ r j) := by ext x; simp [mixedAbsProduct]
  refine ⟨fun N => ?_, ?_, ?_⟩
  · rw [← eF]
    exact integrable_mixedAbsProduct_nonneg hk r hr hp hR _ (fun j => (hN j).1 N)
  · rw [← eG]
    exact integrable_mixedAbsProduct_nonneg hk r hr hp hR _ (fun j => (hN j).2.1)
  · simpa only [mixedAbsProduct, abs_norm] using
      tendsto_integral_mixedAbsProduct_nonneg hk r hr hp hR _ _ hN hae

end

end ExchangeableArrays
