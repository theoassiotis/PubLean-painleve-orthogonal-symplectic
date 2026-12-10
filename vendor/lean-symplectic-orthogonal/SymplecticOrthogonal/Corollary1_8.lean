module

public import SymplecticOrthogonal.Applications
public import SymplecticOrthogonal.HaarAngularMoments

/-! Finite Haar ratio transfer and the low-order Bessel evaluations in Corollary 1.8. -/

open Filter MeasureTheory InverseWishart
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The five elementary moments that determine the squared second and fourth derivatives. -/
structure BesselElementaryMomentsForCorollary1_8 (a : ℝ) (ν : ProbabilityMeasure Omega) : Prop where
  e1 : Integrable (besselElementary 1) ν.toMeasure ∧
    (∫ ω, besselElementary 1 ω ∂ν.toMeasure) = 1 / a
  e2 : Integrable (besselElementary 2) ν.toMeasure ∧
    (∫ ω, besselElementary 2 ω ∂ν.toMeasure) = 1 / (2 * a * (a + 1))
  e11 : Integrable (fun ω => besselElementary 1 ω ^ 2) ν.toMeasure ∧
    (∫ ω, besselElementary 1 ω ^ 2 ∂ν.toMeasure) = 1 / (a ^ 2 - 1)
  e12 : Integrable (fun ω => besselElementary 1 ω * besselElementary 2 ω) ν.toMeasure ∧
    (∫ ω, besselElementary 1 ω * besselElementary 2 ω ∂ν.toMeasure) =
      1 / (2 * (a - 1) * a * (a + 2))
  e22 : Integrable (fun ω => besselElementary 2 ω ^ 2) ν.toMeasure ∧
    (∫ ω, besselElementary 2 ω ^ 2 ∂ν.toMeasure) = 1 / (4 * a ^ 2 * (a - 1) * (a + 3))

/-- The precise square-moment hard-edge limit at shape greater than one. -/
def JacobiEvenDerivativeSquareLimits : Prop :=
  ∀ (a b : ℝ) (ν : ProbabilityMeasure Omega) (k : ℕ), 1 < a → -1 < b →
    IsBesselLaw a ν → (k = 2 ∨ k = 4) →
    Tendsto (fun N : ℕ => ∫ x, scaledJacobiAngularDerivative k x ^ 2 ∂jacobiLaw N a b) atTop
      (𝓝 (∫ ω, derivativeLimit k ω ^ 2 ∂ν.toMeasure))

private def singleDerivativeTwo (k : ℕ) (i : Fin k) : ℝ :=
  if i.val + 1 = k then 2 else 0

private def lastIndex {k : ℕ} (hk : 0 < k) : Fin k :=
  ⟨k - 1, by omega⟩

private theorem index_eq_last {k : ℕ} (hk : 0 < k) (i : Fin k) :
    i.val + 1 = k ↔ i = lastIndex hk := by
  rw [Fin.ext_iff]
  change i.val + 1 = k ↔ i.val = k - 1
  omega

private theorem sum_singleDerivativeTwo {k : ℕ} (hk : 0 < k) :
    ∑ i : Fin k, singleDerivativeTwo k i = 2 := by
  simp [singleDerivativeTwo, index_eq_last hk, Finset.sum_ite_eq']

private theorem momentWeight_singleDerivativeTwo {k : ℕ} (hk : 0 < k) :
    momentWeight (singleDerivativeTwo k) = ((2 * k : ℕ) : ℝ) := by
  have hlast : (lastIndex hk).val + 1 = k := (index_eq_last hk _).2 rfl
  have hlastR : ((lastIndex hk).val : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hlast
  simp only [momentWeight, singleDerivativeTwo, index_eq_last hk, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hlastR, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem powerMoment_singleDerivativeTwo {k : ℕ} (hk : 0 < k) (F : ℕ → ℝ) :
    powerMoment (singleDerivativeTwo k) (fun i => F (i.val + 1)) = F k ^ 2 := by
  have hk' : (lastIndex hk).val + 1 = k := (index_eq_last hk _).2 rfl
  unfold powerMoment
  rw [Finset.prod_eq_single (lastIndex hk)]
  · simp only [singleDerivativeTwo, hk', ite_true]
    exact Real.rpow_natCast (F k) 2
  · intro i _ hi
    simp [singleDerivativeTwo, index_eq_last hk i, hi]
  · simp

private theorem integral_torusAngularJointIntegrand_pure (N : ℕ) (s : ℝ) (w : ℝ → ℝ) :
    (∫ φ, torusAngularJointIntegrand s (fun i : Fin 0 => i.elim0) φ ∂eigenangleLaw N w) =
      ∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ) ∂eigenangleLaw N w := by
  apply integral_congr_ae
  filter_upwards [ae_eigenangleLaw_mem N w] with φ hφ
  simpa [jacobiAngularDerivativeMoment] using
    torusAngularJointIntegrand_eq_jacobi s (fun i : Fin 0 => i.elim0) hφ

private theorem integral_derivative_div_rankPower {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (a b : ℝ) :
    (∫ x, jacobiAngularDerivativeMoment (singleDerivativeTwo k) x ∂jacobiLaw N a b) /
      (N : ℝ) ^ (2 * k) =
    ∫ x, scaledJacobiAngularDerivative k x ^ 2 ∂jacobiLaw N a b := by
  have hpoint (x : Fin N → ℝ) :
      powerMoment (singleDerivativeTwo k) (fun i => scaledJacobiAngularDerivative (i.val + 1) x) =
        scaledJacobiAngularDerivative k x ^ 2 :=
    powerMoment_singleDerivativeTwo hk fun j => scaledJacobiAngularDerivative j x
  simpa only [momentWeight_singleDerivativeTwo hk, Real.rpow_natCast, hpoint] using
    integral_jacobiAngularDerivativeMoment_div_rankPower hN a b (singleDerivativeTwo k)

theorem uspRatio_eq_integral_jacobi_square (hTests : USpCharacteristicProductTests)
    {N k : ℕ} (hN : 0 < N) (hk : 0 < k) {s : ℝ} (hs : 1 / 2 < s) :
    uspRatio N k s =
      ∫ x, scaledJacobiAngularDerivative k x ^ 2 ∂jacobiLaw N (s + 1 / 2) (1 / 2) := by
  have hshape : -1 < s - 2 + (∑ i, singleDerivativeTwo k i) + 1 / 2 := by
    rw [sum_singleDerivativeTwo hk]
    linarith
  have hshift : s - 2 + (∑ i, singleDerivativeTwo k i) = s := by
    rw [sum_singleDerivativeTwo hk, sub_add_cancel]
  have hnum := integral_usp_torusAngularJointIntegrand (N := N) (s - 2)
    (singleDerivativeTwo k) hshape
  dsimp only at hnum
  rw [hshift] at hnum
  have hpure : 0 < uspTorusPureMoment N s := by
    rw [uspTorusPureMoment, integral_usp_torusCharacteristicPower_eq_gammaProduct N hN
      (show 0 ≤ s by linarith)]
    refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Finset.prod_pos fun j _ => ?_)
    exact div_pos (pureGammaRatio_pos (by positivity) (by linarith))
      (pureGammaRatio_pos (by positivity) (by linarith))
  change uspJointMoment N (s - 2) (singleDerivativeTwo k) /
    ((N : ℝ) ^ (2 * k) * uspJointMoment N s (fun i : Fin 0 => i.elim0)) = _
  simp only [uspJointMoment_eq_torus_of_characteristicProducts hTests, hnum,
    integral_torusAngularJointIntegrand_pure]
  change uspTorusPureMoment N s *
      (∫ x, jacobiAngularDerivativeMoment (singleDerivativeTwo k) x ∂jacobiLaw N (s + 1 / 2) (1 / 2)) /
      ((N : ℝ) ^ (2 * k) * uspTorusPureMoment N s) = _
  rw [mul_comm (uspTorusPureMoment N s), mul_div_mul_right _ _ hpure.ne']
  exact integral_derivative_div_rankPower hN hk _ _

theorem soRatio_eq_integral_jacobi_square (hTests : SOCharacteristicProductTests)
    {N k : ℕ} (hN : 0 < N) (hk : 0 < k) {s : ℝ} (hs : 3 / 2 < s) :
    soRatio N k s =
      ∫ x, scaledJacobiAngularDerivative k x ^ 2 ∂jacobiLaw N (s - 1 / 2) (-1 / 2) := by
  have hshape : -1 < s - 2 + (∑ i, singleDerivativeTwo k i) - 1 / 2 := by
    rw [sum_singleDerivativeTwo hk]
    linarith
  have hshift : s - 2 + (∑ i, singleDerivativeTwo k i) = s := by
    rw [sum_singleDerivativeTwo hk, sub_add_cancel]
  have hnum := integral_so_torusAngularJointIntegrand (N := N) (s - 2)
    (singleDerivativeTwo k) hshape
  dsimp only at hnum
  rw [hshift] at hnum
  have hpure := soTorusPureMoment_pos hN (show 0 ≤ s by linarith)
  change soJointMoment N (s - 2) (singleDerivativeTwo k) /
    ((N : ℝ) ^ (2 * k) * soJointMoment N s (fun i : Fin 0 => i.elim0)) = _
  simp only [soJointMoment_eq_torus_of_characteristicProducts hTests, hnum,
    integral_torusAngularJointIntegrand_pure]
  change soTorusPureMoment N s *
      (∫ x, jacobiAngularDerivativeMoment (singleDerivativeTwo k) x ∂jacobiLaw N (s - 1 / 2) (-1 / 2)) /
      ((N : ℝ) ^ (2 * k) * soTorusPureMoment N s) = _
  rw [mul_comm (soTorusPureMoment N s), mul_div_mul_right _ _ hpure.ne']
  exact integral_derivative_div_rankPower hN hk _ _


theorem tendsto_jacobiDerivativeSquare (a b : ℝ)
    {ν : ProbabilityMeasure Omega} {k : ℕ} (ha : 1 < a) (hb : -1 < b)
    (hν : IsBesselLaw a ν) (hk : 0 < k) :
    Tendsto (fun N : ℕ => ∫ x, scaledJacobiAngularDerivative k x ^ 2 ∂jacobiLaw N a b) atTop
      (𝓝 (∫ ω, derivativeLimit k ω ^ 2 ∂ν.toMeasure)) := by
  have hnonneg (j : Fin k) : 0 ≤ singleDerivativeTwo k j := by
    unfold singleDerivativeTwo
    split <;> norm_num
  have hp : ∃ p : ℝ, 1 ≤ p ∧ (∑ i, singleDerivativeTwo k i) < p ∧ p < a + 1 := by
    rw [sum_singleDerivativeTwo hk]
    exact ⟨(a + 3) / 2, by linarith, by linarith, by linarith⟩
  have hpoint (N : ℕ) (x : Fin N → ℝ) :
      powerMoment (singleDerivativeTwo k)
          (fun i => scaledJacobiAngularDerivative (i.val + 1) x) =
        scaledJacobiAngularDerivative k x ^ 2 :=
    powerMoment_singleDerivativeTwo hk fun j => scaledJacobiAngularDerivative j x
  have hlim (ω : Omega) :
      derivativeLimitMoment (singleDerivativeTwo k) ω = derivativeLimit k ω ^ 2 :=
    powerMoment_singleDerivativeTwo hk fun j => derivativeLimit j ω
  simpa only [hpoint, hlim] using
    (tendsto_jacobiAngularMoment_of_real_order a b (by linarith) hb hν _ hnonneg hp).2

theorem jacobiEvenDerivativeSquareLimits : JacobiEvenDerivativeSquareLimits := by
  intro a b ν k ha hb hν hk
  exact tendsto_jacobiDerivativeSquare a b ha hb hν (by rcases hk with rfl | rfl <;> decide)

private theorem derivativeLimit_two (ω : Omega) :
    derivativeLimit 2 ω = 1 + besselElementary 1 ω / 2 := by
  unfold derivativeLimit
  norm_num [Finset.sum_range_succ, besselElementary_zero]
  ring

private theorem derivativeLimit_four (ω : Omega) :
    derivativeLimit 4 ω = 1 + 3 * besselElementary 1 ω + (3 / 2) * besselElementary 2 ω := by
  unfold derivativeLimit
  norm_num [Finset.sum_range_succ, besselElementary_zero]

/-- The squared second-order Bessel derivative constant at arbitrary shape. -/
def besselDerivativeSquareTwo (a : ℝ) : ℝ :=
  1 + 1 / a + (1 / (a ^ 2 - 1)) / 4

/-- The squared fourth-order Bessel derivative constant at arbitrary shape. -/
def besselDerivativeSquareFour (a : ℝ) : ℝ :=
  1 + 6 * (1 / a) + 3 * (1 / (2 * a * (a + 1))) + 9 * (1 / (a ^ 2 - 1)) +
    9 * (1 / (2 * (a - 1) * a * (a + 2))) +
      (9 / 4) * (1 / (4 * a ^ 2 * (a - 1) * (a + 3)))

theorem integral_derivativeLimit_two_sq {a : ℝ} {ν : ProbabilityMeasure Omega}
    (h : BesselElementaryMomentsForCorollary1_8 a ν) :
    (∫ ω, derivativeLimit 2 ω ^ 2 ∂ν.toMeasure) = besselDerivativeSquareTwo a := by
  have hpoint (ω : Omega) :
      derivativeLimit 2 ω ^ 2 =
        1 + besselElementary 1 ω + (1 / 4 : ℝ) * besselElementary 1 ω ^ 2 := by
    rw [derivativeLimit_two]
    ring
  simp_rw [hpoint]
  have hconst : Integrable (fun _ : Omega => (1 : ℝ)) ν.toMeasure := integrable_const _
  have h01 : Integrable (fun ω => 1 + besselElementary 1 ω) ν.toMeasure :=
    hconst.add h.e1.1
  rw [integral_add h01 (h.e11.1.const_mul (1 / 4)),
    integral_add hconst h.e1.1, integral_const, integral_const_mul, h.e1.2, h.e11.2]
  simp [besselDerivativeSquareTwo, div_eq_mul_inv, mul_comm]

theorem integral_derivativeLimit_four_sq {a : ℝ} {ν : ProbabilityMeasure Omega}
    (h : BesselElementaryMomentsForCorollary1_8 a ν) :
    (∫ ω, derivativeLimit 4 ω ^ 2 ∂ν.toMeasure) = besselDerivativeSquareFour a := by
  have hpoint (ω : Omega) :
      derivativeLimit 4 ω ^ 2 = 1 + 6 * besselElementary 1 ω + 3 * besselElementary 2 ω +
        9 * besselElementary 1 ω ^ 2 + 9 * (besselElementary 1 ω * besselElementary 2 ω) +
          (9 / 4) * besselElementary 2 ω ^ 2 := by
    rw [derivativeLimit_four]
    ring
  simp_rw [hpoint]
  have hconst : Integrable (fun _ : Omega => (1 : ℝ)) ν.toMeasure := integrable_const _
  have h₁ := h.e1.1.const_mul 6
  have h₂ := h.e2.1.const_mul 3
  have h₁₁ := h.e11.1.const_mul 9
  have h₁₂ := h.e12.1.const_mul 9
  have h₂₂ := h.e22.1.const_mul (9 / 4)
  have h01 : Integrable (fun ω => 1 + 6 * besselElementary 1 ω) ν.toMeasure :=
    hconst.add h₁
  have h012 : Integrable (fun ω => 1 + 6 * besselElementary 1 ω + 3 * besselElementary 2 ω)
      ν.toMeasure := h01.add h₂
  have h01211 : Integrable (fun ω => 1 + 6 * besselElementary 1 ω +
      3 * besselElementary 2 ω + 9 * besselElementary 1 ω ^ 2) ν.toMeasure :=
    h012.add h₁₁
  have h0121112 : Integrable (fun ω => 1 + 6 * besselElementary 1 ω +
      3 * besselElementary 2 ω + 9 * besselElementary 1 ω ^ 2 +
        9 * (besselElementary 1 ω * besselElementary 2 ω)) ν.toMeasure :=
    h01211.add h₁₂
  rw [integral_add h0121112 h₂₂, integral_add h01211 h₁₂,
    integral_add h012 h₁₁, integral_add h01 h₂, integral_add hconst h₁, integral_const]
  simp only [integral_const_mul, h.e1.2, h.e2.2, h.e11.2, h.e12.2, h.e22.2,
    probReal_univ, one_smul, besselDerivativeSquareFour]


private theorem besselDerivativeSquareTwo_usp (s : ℝ) (hs : 1 / 2 < s) :
    besselDerivativeSquareTwo (s + 1 / 2) =
      4 * (2 * s ^ 3 + 5 * s ^ 2 + 2 * s - 2) /
        ((2 * s + 1) * (2 * s - 1) * (2 * s + 3)) := by
  unfold besselDerivativeSquareTwo
  rw [show (s + 1 / 2) ^ 2 - 1 = (s - 1 / 2) * (s + 3 / 2) by ring]
  field_simp (disch := first | positivity | linarith)
  ring

private theorem besselDerivativeSquareFour_usp (s : ℝ) (hs : 1 / 2 < s) :
    besselDerivativeSquareFour (s + 1 / 2) =
      16 * (4 * s ^ 6 + 56 * s ^ 5 + 307 * s ^ 4 + 806 * s ^ 3 +
        967 * s ^ 2 + 380 * s + 36) /
        ((2 * s + 1) ^ 2 * (2 * s + 7) * (2 * s + 5) * (2 * s + 3) * (2 * s - 1)) := by
  unfold besselDerivativeSquareFour
  rw [show (s + 1 / 2) ^ 2 - 1 = (s - 1 / 2) * (s + 3 / 2) by ring]
  field_simp (disch := first | positivity | linarith)
  ring

private theorem besselDerivativeSquareTwo_so (s : ℝ) (hs : 3 / 2 < s) :
    besselDerivativeSquareTwo (s - 1 / 2) =
      4 * (2 * s ^ 3 - s ^ 2 - 2 * s - 1) /
        ((2 * s - 1) * (2 * s - 3) * (2 * s + 1)) := by
  unfold besselDerivativeSquareTwo
  rw [show (s - 1 / 2) ^ 2 - 1 = (s - 3 / 2) * (s + 1 / 2) by ring]
  field_simp (disch := first | positivity | linarith)
  ring

private theorem besselDerivativeSquareFour_so (s : ℝ) (hs : 3 / 2 < s) :
    besselDerivativeSquareFour (s - 1 / 2) =
      16 * (4 * s ^ 6 + 32 * s ^ 5 + 87 * s ^ 4 + 58 * s ^ 3 -
        109 * s ^ 2 - 108 * s + 72) /
        ((2 * s - 1) ^ 2 * (2 * s + 5) * (2 * s + 3) * (2 * s + 1) * (2 * s - 3)) := by
  unfold besselDerivativeSquareFour
  rw [show (s - 1 / 2) ^ 2 - 1 = (s - 3 / 2) * (s + 1 / 2) by ring]
  field_simp (disch := first | positivity | linarith)
  ring

/-- Corollary 1.8 from the Haar product tests and its five low-order elementary moments. -/
theorem corollary1_8_of_inputs
    (hU : USpCharacteristicProductTests) (hO : SOCharacteristicProductTests)
    (hExists : BesselLawExists)
    (hMom : ∀ (a : ℝ) (ν : ProbabilityMeasure Omega), 1 < a → IsBesselLaw a ν →
      BesselElementaryMomentsForCorollary1_8 a ν) :
    Corollary1_8 := by
  constructor
  · intro s hs
    have ha : 1 < s + 1 / 2 := by linarith
    obtain ⟨ν, hν⟩ := hExists (s + 1 / 2) (by linarith)
    have h := hMom (s + 1 / 2) ν ha hν
    have hRatio (k : ℕ) (hk : 0 < k) (hk' : k = 2 ∨ k = 4) :=
      (jacobiEvenDerivativeSquareLimits (s + 1 / 2) (1 / 2) ν k ha (by norm_num) hν hk').congr'
        (by
          filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
          exact (uspRatio_eq_integral_jacobi_square hU hN hk hs).symm)
    exact ⟨by simpa only [integral_derivativeLimit_two_sq h, besselDerivativeSquareTwo_usp s hs]
      using hRatio 2 (by norm_num) (Or.inl rfl),
      by simpa only [integral_derivativeLimit_four_sq h, besselDerivativeSquareFour_usp s hs]
        using hRatio 4 (by norm_num) (Or.inr rfl)⟩
  · intro s hs
    have ha : 1 < s - 1 / 2 := by linarith
    obtain ⟨ν, hν⟩ := hExists (s - 1 / 2) (by linarith)
    have h := hMom (s - 1 / 2) ν ha hν
    have hRatio (k : ℕ) (hk : 0 < k) (hk' : k = 2 ∨ k = 4) :=
      (jacobiEvenDerivativeSquareLimits (s - 1 / 2) (-1 / 2) ν k ha (by norm_num) hν hk').congr'
        (by
          filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
          exact (soRatio_eq_integral_jacobi_square hO hN hk hs).symm)
    exact ⟨by simpa only [integral_derivativeLimit_two_sq h, besselDerivativeSquareTwo_so s hs]
      using hRatio 2 (by norm_num) (Or.inl rfl),
      by simpa only [integral_derivativeLimit_four_sq h, besselDerivativeSquareFour_so s hs]
        using hRatio 4 (by norm_num) (Or.inr rfl)⟩

end SymplecticOrthogonal
