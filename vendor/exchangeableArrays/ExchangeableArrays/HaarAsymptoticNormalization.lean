import ExchangeableArrays.HaarMixedMoments
import JointMoments.BarnesAsymptotic

/-! The rank powers and Barnes constant in the passage from (30) to
Theorem 1.4. -/

open CauchyMoments Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace ExchangeableArrays

noncomputable section

theorem mixedRankPower_factor {ι : Type*} [Fintype ι] (n : ι → ℕ) (h : ι → ℝ)
    {a : ℝ} (ha : 0 < a) (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) :
    (∏ j, x j ^ (2*h j)) =
      a ^ (2 * ∑ j, h j * (n j : ℝ)) * ∏ j, (x j / a^(n j)) ^ (2*h j) := by
  have hW : 2 * ∑ j, h j * (n j : ℝ) = ∑ j, (n j : ℝ) * (2*h j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hW, Real.rpow_sum_of_pos ha, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [Real.rpow_natCast_mul ha.le, Real.div_rpow (hx j) (pow_nonneg ha.le _),
    mul_div_cancel₀]
  exact (Real.rpow_pos_of_pos (pow_pos ha _) _).ne'

/-- After separating the rank powers in the mixed product, the pinned
Barnes limit supplies the exact factor for either derivative observable. -/
theorem tendsto_normalized_haar_of_row_mixed_limit {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (h : ι → ℝ) (hs : 0 < ∑ j, h j)
    (X : (N : ℕ) → ι → (Fin N → ℝ) → ℝ) (hX : ∀ N j x, 0 ≤ X N j x)
    (M : ℕ → ℝ) (L : ℝ) :
    let s := ∑ j, h j
    let w := 2 * ∑ j, h j * (n j : ℝ)
    let hp : (-1 / 2 : ℝ) < s := by linarith
    (∀ N, 0 < N → M N = (2 : ℝ)^(-w) * JointMoments.finiteGammaProduct N s *
      ∫ x, ∏ j, X N j x ^ (2*h j) ∂generalizedCauchyEigenvalueMeasure s N hp) →
    Tendsto (fun N : ℕ => ∫ x, ∏ j, (X N j x / (N : ℝ)^(n j)) ^ (2*h j)
      ∂generalizedCauchyEigenvalueMeasure s N hp) atTop (𝓝 L) →
    Tendsto (fun N : ℕ => M N / (N : ℝ) ^ (s^2+w)) atTop
      (𝓝 ((2 : ℝ)^(-w) * JointMoments.barnesConstant s * L)) := by
  intro s w hp hM hL
  have hB := JointMoments.tendsto_finiteGammaProduct_normalized (s := s) (by linarith)
  have ht := (hB.const_mul ((2 : ℝ)^(-w))).mul hL
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN0 : 0 < N := hN
  have ha : (0 : ℝ) < N := by exact_mod_cast hN0
  have he (x : Fin N → ℝ) : (∏ j, X N j x ^ (2*h j)) =
      (N : ℝ)^w * ∏ j, (X N j x / (N : ℝ)^(n j)) ^ (2*h j) :=
    mixedRankPower_factor n h ha _ (fun j => hX N j x)
  rw [hM N hN0, Real.rpow_add ha]
  simp_rw [he, integral_const_mul]
  field_simp [(Real.rpow_pos_of_pos ha w).ne']

/-- The real-characteristic Haar asymptotic follows from its normalized Cauchy row
mixed-moment limit; Proposition 3.1 supplies the finite-rank identity. -/
theorem tendsto_normalized_haar_real_mixed_derivative_moment
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (h : ι → ℝ)
    (hh : ∀ j, 0 ≤ h j) (hs : 0 < ∑ j, h j) (L : ℝ) :
    let s := ∑ j, h j
    let w := 2 * ∑ j, h j * (n j : ℝ)
    let hp : (-1 / 2 : ℝ) < s := by linarith
    Tendsto (fun N : ℕ => ∫ x, ∏ j,
      (|characteristicXi N (n j) x| / (N : ℝ)^(n j)) ^ (2*h j)
      ∂generalizedCauchyEigenvalueMeasure s N hp) atTop (𝓝 L) →
    Tendsto (fun N : ℕ =>
      (∫ U, ∏ j, |iteratedDeriv (n j) (JointMoments.unitaryModifiedCharacteristic U) 0| ^
        (2*h j) ∂JointMoments.unitaryHaar N) / (N : ℝ)^(s^2+w)) atTop
      (𝓝 ((2 : ℝ)^(-w) * JointMoments.barnesConstant s * L)) := by
  intro s w hp hL
  exact tendsto_normalized_haar_of_row_mixed_limit n h hs
    (fun N j x => |characteristicXi N (n j) x|) (fun _ _ _ => abs_nonneg _)
    (fun N => ∫ U, ∏ j,
      |iteratedDeriv (n j) (JointMoments.unitaryModifiedCharacteristic U) 0| ^ (2*h j)
      ∂JointMoments.unitaryHaar N) L
    (fun _ hN => (haar_real_mixed_derivative_moment hN n h hh hs).2) hL

/-- The complex-characteristic Haar asymptotic, with the same Barnes constant and
rank powers, follows from the corresponding normalized twisted Cauchy row limit. -/
theorem tendsto_normalized_haar_complex_mixed_derivative_moment
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (h : ι → ℝ)
    (hh : ∀ j, 0 ≤ h j) (hs : 0 < ∑ j, h j) (L : ℝ) :
    let s := ∑ j, h j
    let w := 2 * ∑ j, h j * (n j : ℝ)
    let hp : (-1 / 2 : ℝ) < s := by linarith
    Tendsto (fun N : ℕ => ∫ x, ∏ j,
      (‖twistedCharacteristicXi N (n j) x‖ / (N : ℝ)^(n j)) ^ (2*h j)
      ∂generalizedCauchyEigenvalueMeasure s N hp) atTop (𝓝 L) →
    Tendsto (fun N : ℕ =>
      (∫ U, ∏ j, ‖iteratedDeriv (n j) (unitaryCharacteristic U) 0‖ ^
        (2*h j) ∂JointMoments.unitaryHaar N) / (N : ℝ)^(s^2+w)) atTop
      (𝓝 ((2 : ℝ)^(-w) * JointMoments.barnesConstant s * L)) := by
  intro s w hp hL
  exact tendsto_normalized_haar_of_row_mixed_limit n h hs
    (fun N j x => ‖twistedCharacteristicXi N (n j) x‖) (fun _ _ _ => norm_nonneg _)
    (fun N => ∫ U, ∏ j, ‖iteratedDeriv (n j) (unitaryCharacteristic U) 0‖ ^ (2*h j)
      ∂JointMoments.unitaryHaar N) L
    (fun _ hN => (haar_complex_mixed_derivative_moment hN n h hh hs).2) hL

end

end ExchangeableArrays
