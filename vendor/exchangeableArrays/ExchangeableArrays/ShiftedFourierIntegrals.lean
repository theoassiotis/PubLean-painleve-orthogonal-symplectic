module

public import ExchangeableArrays.ComplexCauchyWeight
public import ExchangeableArrays.FourierEndpoint

/-! Concrete shifted-power Fourier moments for Section 4.1, on the exact
weighted-degree half-plane. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace ExchangeableArrays

/-- The Fourier phase uses the rank-normalized real trace, including rank zero. -/
def normalizedRowTrace {N : ℕ} (x : Fin N → ℝ) : ℝ := (∑ i, x i) / (N : ℝ)

/-- The per-coordinate degree of the shifted-power product. -/
def shiftedWeightedDegree {l : ℕ} (n : Fin l → ℕ) : ℕ :=
  ∑ j, (j.val + 2) * n j

def shiftedTotalMultiplicity {l : ℕ} (n : Fin l → ℕ) : ℕ := ∑ j, n j

/-- The unoscillated shifted-power observable in (15). -/
def shiftedPowerProduct {l N : ℕ} (n : Fin l → ℕ) (x : Fin N → ℝ) : ℂ :=
  ∏ j, (∑ i : Fin N, ((x i : ℂ) - Complex.I) ^ (j.val + 2)) ^ n j

def shiftedFourierObservable {l N : ℕ} (n : Fin l → ℕ) (t : ℝ) (x : Fin N → ℝ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ) * (normalizedRowTrace x : ℂ)) * shiftedPowerProduct n x

/-- The unnormalized Fourier moment; the normalization can be applied after integration. -/
def shiftedFourierMoment {l : ℕ} (n : Fin l → ℕ) (N : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  ∫ x : Fin N → ℝ, shiftedFourierObservable n t x * complexCauchyDensityWeight N s x

/-- The precise quadratic bracket norm of a shifted real coordinate. -/
theorem norm_ofReal_sub_I (x : ℝ) : ‖(x : ℂ) - Complex.I‖ = (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
    Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub, neg_mul_neg,
    one_mul]
  rw [Real.sqrt_eq_rpow]
  congr 1
  ring

private theorem one_le_norm_ofReal_sub_I (x : ℝ) : 1 ≤ ‖(x : ℂ) - Complex.I‖ := by
  rw [norm_ofReal_sub_I]
  exact Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by norm_num)

/-- A single shifted coordinate norm is bounded by the product of all brackets. -/
private theorem norm_ofReal_sub_I_le_prod {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    ‖(x i : ℂ) - Complex.I‖ ≤ ∏ j, ‖(x j : ℂ) - Complex.I‖ := by
  simpa only [Finset.prod_singleton] using
    (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
      (fun j _ => norm_nonneg ((x j : ℂ) - Complex.I))
      (fun j _ _ => one_le_norm_ofReal_sub_I (x j)))

private theorem norm_shiftedPowerSum_le {N : ℕ} (x : Fin N → ℝ) (k : ℕ) :
    ‖∑ i, ((x i : ℂ) - Complex.I) ^ k‖ ≤
      (N : ℝ) * (∏ i, ‖(x i : ℂ) - Complex.I‖) ^ k := by
  calc
    _ ≤ ∑ i, ‖((x i : ℂ) - Complex.I) ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin N, (∏ i, ‖(x i : ℂ) - Complex.I‖) ^ k := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_ofReal_sub_I_le_prod x i) k
    _ = _ := by simp

/-- The concrete shifted-power product obeys the weighted-degree bracket budget. -/
theorem norm_shiftedPowerProduct_le {l N : ℕ} (n : Fin l → ℕ) (x : Fin N → ℝ) :
    ‖shiftedPowerProduct n x‖ ≤
      (N : ℝ) ^ shiftedTotalMultiplicity n *
        ∏ i, (1 + x i ^ 2) ^ ((shiftedWeightedDegree n : ℝ) / 2) := by
  let B : ℝ := ∏ i, ‖(x i : ℂ) - Complex.I‖
  unfold shiftedPowerProduct
  rw [norm_prod]
  calc
    _ ≤ ∏ j : Fin l, ((N : ℝ) * B ^ (j.val + 2)) ^ n j := by
      apply Finset.prod_le_prod₀
      · intro j _
        exact norm_nonneg _
      · intro j _
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_shiftedPowerSum_le x _) _
    _ = (N : ℝ) ^ shiftedTotalMultiplicity n * B ^ shiftedWeightedDegree n := by
      simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        shiftedTotalMultiplicity, shiftedWeightedDegree]
    _ = _ := by
      congr 1
      dsimp [B]
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [norm_ofReal_sub_I, ← Real.rpow_natCast _ (shiftedWeightedDegree n),
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + x i ^ 2)]
      congr 1
      ring

@[fun_prop]
theorem measurable_shiftedPowerProduct {l N : ℕ} (n : Fin l → ℕ) :
    Measurable (shiftedPowerProduct (N := N) n) := by
  unfold shiftedPowerProduct
  fun_prop

@[fun_prop]
theorem measurable_normalizedRowTrace (N : ℕ) : Measurable (normalizedRowTrace (N := N)) := by
  unfold normalizedRowTrace
  fun_prop

@[fun_prop]
theorem measurable_shiftedFourierObservable {l N : ℕ} (n : Fin l → ℕ) (t : ℝ) :
    Measurable (shiftedFourierObservable (N := N) n t) := by
  unfold shiftedFourierObservable
  fun_prop

theorem norm_shiftedFourierObservable_le {l N : ℕ} (n : Fin l → ℕ) (t : ℝ)
    (x : Fin N → ℝ) :
    ‖shiftedFourierObservable n t x‖ ≤
      (N : ℝ) ^ shiftedTotalMultiplicity n *
        ∏ i, (1 + x i ^ 2) ^ ((shiftedWeightedDegree n : ℝ) / 2) := by
  rw [shiftedFourierObservable, norm_mul, norm_fourierPhase, one_mul]
  exact norm_shiftedPowerProduct_le n x

@[fun_prop]
theorem measurable_complexCauchyDensityWeight (N : ℕ) (s : ℂ) :
    Measurable (complexCauchyDensityWeight N s) := by
  change Measurable (fun x => complexCauchyDensityWeight N s x)
  simp_rw [complexCauchyDensityWeight_eq_exp]
  unfold squaredVandermonde cauchyLogSum
  simp only [Matrix.det_vandermonde]
  fun_prop

private theorem integrable_mul_complexCauchyDensityWeight_of_bound (N : ℕ) {p : ℝ}
    (s : ℂ) (hp : p < 2 * s.re + 1) (f : (Fin N → ℝ) → ℂ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ x, ‖f x‖ ≤ C * ∏ i, (1 + x i ^ 2) ^ (p / 2)) :
    Integrable (fun x => f x * complexCauchyDensityWeight N s x) := by
  apply ((integrable_bracket_cauchyDensityWeight N hp).const_mul C).mono'
  · exact (hf.mul (measurable_complexCauchyDensityWeight N s)).aestronglyMeasurable
  · exact ae_of_all _ (fun x => by
      rw [norm_mul, norm_complexCauchyDensityWeight]
      have h := mul_le_mul_of_nonneg_right (hbound x) (cauchyDensityWeight_nonneg N s.re x)
      simpa only [mul_assoc] using h)

/-- The literal complex shifted Fourier integrand is integrable throughout the
strict weighted-degree domain, including `t=0`. -/
theorem integrable_shiftedFourierMoment {l : ℕ} (n : Fin l → ℕ) (N : ℕ) (s : ℂ)
    (hs : (shiftedWeightedDegree n : ℝ) < 2 * s.re + 1) (t : ℝ) :
    Integrable (fun x : Fin N → ℝ =>
      shiftedFourierObservable n t x * complexCauchyDensityWeight N s x) :=
  integrable_mul_complexCauchyDensityWeight_of_bound N s hs _
    (measurable_shiftedFourierObservable n t) _ (norm_shiftedFourierObservable_le n t)

/-- Holomorphy of each concrete Fourier moment in its full strict half-plane. -/
theorem differentiableOn_shiftedFourierMoment {l : ℕ} (n : Fin l → ℕ) (N : ℕ) (t : ℝ) :
    DifferentiableOn ℂ (fun s => shiftedFourierMoment n N s t)
      {s | ((shiftedWeightedDegree n : ℝ) - 1) / 2 < s.re} :=
  differentiableOn_integral_complexCauchyDensityWeight N (shiftedWeightedDegree n : ℝ)
    (shiftedFourierObservable n t) (measurable_shiftedFourierObservable n t) _
    (norm_shiftedFourierObservable_le n t)

/-- Continuity in real Fourier time, including the endpoint zero. -/
theorem continuous_shiftedFourierMoment {l : ℕ} (n : Fin l → ℕ) (N : ℕ) (s : ℂ)
    (hs : (shiftedWeightedDegree n : ℝ) < 2 * s.re + 1) :
    Continuous (shiftedFourierMoment n N s) := by
  have hi := integrable_mul_complexCauchyDensityWeight_of_bound N s hs (shiftedPowerProduct n)
    (measurable_shiftedPowerProduct n) _ (norm_shiftedPowerProduct_le n)
  have hc := continuous_integral_fourier_mul (measurable_normalizedRowTrace N) hi
  convert hc using 1
  funext t
  apply integral_congr_ae
  exact ae_of_all _ (fun x => mul_assoc _ _ _)

/-- A positive-time quotient equal to the moment has its removable right limit. -/
theorem shiftedFourierMoment_right_limit {l : ℕ} (n : Fin l → ℕ) (N : ℕ) (s : ℂ)
    (hs : (shiftedWeightedDegree n : ℝ) < 2 * s.re + 1) (g : ℝ → ℂ)
    (hg : ∀ t : ℝ, 0 < t → g t = shiftedFourierMoment n N s t) :
    Tendsto g (nhdsWithin 0 (Ioi 0)) (𝓝 (shiftedFourierMoment n N s 0)) :=
  tendsto_from_right_of_eqOn (continuous_shiftedFourierMoment n N s hs).continuousAt hg

end ExchangeableArrays
