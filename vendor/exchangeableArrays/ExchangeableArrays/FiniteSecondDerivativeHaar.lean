import ExchangeableArrays.HaarMixedMoments
import ExchangeableArrays.CharacteristicCoefficientBounds
import ExchangeableArrays.ApplicationConventions

/-! The finite second derivative in Proposition 1.10. The product with the
zeroth derivative has a Cayley expression even for s between 1/2 and 1. -/

open CauchyMoments Finset MeasureTheory
open scoped BigOperators

namespace ExchangeableArrays

noncomputable section

private theorem characteristicXi_zero (N : ℕ) (x : Fin N → ℝ) : characteristicXi N 0 x = 1 := by
  classical
  simp [characteristicXi, characteristicCoefficient, derivativeAssignmentsWithOddSites,
    oddDerivativeSites, derivativeOrder]

private theorem oddDerivativeSites_two_eq_empty {N : ℕ} (a : Fin 2 → Fin N) :
    oddDerivativeSites a = ∅ ↔ a 0 = a 1 := by
  classical
  have hd (i : Fin N) : derivativeOrder a i =
      (if a 0 = i then 1 else 0) + (if a 1 = i then 1 else 0) := by
    rw [derivativeOrder, Finset.card_filter, Fin.sum_univ_two]
  constructor
  · intro h
    by_contra hn
    have hmem : a 0 ∈ oddDerivativeSites a := by
      simp [oddDerivativeSites, hd, Ne.symm hn]
    simp [h] at hmem
  · intro h
    ext i
    by_cases hi : a 0 = i <;> simp [oddDerivativeSites, hd, ← h, hi]

private theorem characteristicCoefficient_two_zero (N : ℕ) :
    characteristicCoefficient N 2 0 = -(N : ℝ) := by
  classical
  have hCard : (derivativeAssignmentsWithOddSites 2 (∅ : Finset (Fin N))).card = N := by
    calc
      _ = (univ : Finset (Fin N)).card := by
        refine card_bij (fun a _ => a 0) (fun _ _ => mem_univ _) ?_ ?_
        · intro a ha b hb hab
          have ha' : a 0 = a 1 := (oddDerivativeSites_two_eq_empty a).mp (mem_filter.mp ha).2
          have hb' : b 0 = b 1 := (oddDerivativeSites_two_eq_empty b).mp (mem_filter.mp hb).2
          funext i
          fin_cases i
          · exact hab
          · exact ha'.symm.trans (hab.trans hb')
        · intro i _
          exact ⟨fun _ => i, mem_filter.mpr ⟨mem_univ _, (oddDerivativeSites_two_eq_empty _).mpr rfl⟩, rfl⟩
      _ = N := Finset.card_fin N

  rw [characteristicCoefficient_eq_of_card N 2 0 (S := ∅) (by simp), hCard]
  norm_num

/-- The second derivative involves exactly the two-label elementary term and
the terms obtained by differentiating one label twice. -/
theorem characteristicXi_two (N : ℕ) (x : Fin N → ℝ) :
    characteristicXi N 2 x = 2 * rowElementary x 2 - (N : ℝ) := by
  unfold characteristicXi
  change ∑ l ∈ range 3, characteristicCoefficient N 2 l * rowElementary x l = _
  have h1 : characteristicCoefficient N 2 1 = 0 :=
    characteristicCoefficient_eq_zero_of_parity N 2 1 (by decide)
  simp only [sum_range_succ, sum_range_zero, zero_add, characteristicCoefficient_two_zero,
    h1, zero_mul, add_zero, rowElementary_zero, mul_one]
  by_cases hN : 2 ≤ N
  · rw [characteristicCoefficient_top N 2 hN]
    norm_num
    ring
  · rw [rowElementary_eq_zero_of_dimension_lt x (lt_of_not_ge hN)]
    ring

/-- The observable in Proposition 1.10, with its real exponent at order zero. -/
def finiteSecondDerivativeMomentIntegrand {N : ℕ} (s : ℝ)
    (U : JointMoments.UnitaryMatrix N) : ℝ :=
  |iteratedDeriv 2 (Proposal.z U) 0| ^ (2 : ℕ) * |Proposal.z U 0| ^ (2 * (s-1))

private theorem integrable_characteristicXi_two_sq (N : ℕ) (s : ℝ) (hs : 1/2 < s) :
    Integrable (fun x => (characteristicXi N 2 x)^2)
      (generalizedCauchyEigenvalueMeasure s N (by linarith)) := by
  let hf : Measurable (fun x : Fin N → ℝ => |characteristicXi N 2 x|) := by
    unfold characteristicXi
    fun_prop
  have h := integrable_prod_rpow_of_bracket_bound N s (by linarith : (-1 : ℝ)/2 < s)
    (fun _ : Fin 1 => (2 : ℝ)) (fun _ => by norm_num) (by simp; linarith)
    (fun _ x => |characteristicXi N 2 x|) (fun _ => hf) (fun _ _ => abs_nonneg _)
    (fun _ => abs_characteristicXi_le_bracket N 2)
  simpa only [Fin.prod_univ_one, Real.rpow_two, sq_abs] using h

/-- Haar transport in the full printed domain of Proposition 1.10.
The zeroth-order factor is positive on the Cayley chart, which permits the
addition of its real exponent to the square of the second derivative. -/
theorem finiteSecondDerivativeMoment_transport {N : ℕ} (hN : 0 < N) (s : ℝ)
    (hs : 1/2 < s) :
    Integrable (finiteSecondDerivativeMomentIntegrand (N := N) s) (JointMoments.unitaryHaar N) ∧
    (∫ U, finiteSecondDerivativeMomentIntegrand s U ∂JointMoments.unitaryHaar N) =
      JointMoments.finiteGammaProduct N s / 16 *
        ∫ x, (2 * rowElementary x 2 - (N : ℝ))^2
          ∂generalizedCauchyEigenvalueMeasure s N (by linarith) := by
  let g := finiteSecondDerivativeMomentIntegrand (N := N) s
  let f (x : Fin N → ℝ) := (characteristicXi N 2 x)^2 / 16
  have hg : Measurable g := by
    unfold g finiteSecondDerivativeMomentIntegrand
    apply Measurable.mul
    · exact (continuous_abs_iteratedDeriv_unitaryModifiedCharacteristic_zero N 2).measurable.pow_const 2
    · have h := (continuous_abs_iteratedDeriv_unitaryModifiedCharacteristic_zero N 0).measurable
      exact (by simpa only [iteratedDeriv_zero] using h.pow_const (2*(s-1)))
  have hgn (U : JointMoments.UnitaryMatrix N) : 0 ≤ g U := by
    unfold g finiteSecondDerivativeMomentIntegrand
    positivity
  have hgc (V U : JointMoments.UnitaryMatrix N) : g (V*U*star V) = g U := by
    unfold g finiteSecondDerivativeMomentIntegrand
    rw [abs_iteratedDeriv_unitaryModifiedCharacteristic_conjugate V U 2]
    have h0 := abs_iteratedDeriv_unitaryModifiedCharacteristic_conjugate V U 0
    simpa only [iteratedDeriv_zero] using congrArg
      (fun x : ℝ => |iteratedDeriv 2 (Proposal.z U) 0|^2 * x^(2*(s-1))) h0
  have hfn (x : Fin N → ℝ) : 0 ≤ f x := by unfold f; positivity
  have hfI : Integrable f (generalizedCauchyEigenvalueMeasure s N (by linarith)) :=
    (integrable_characteristicXi_two_sq N s hs).div_const 16
  have hdiag (x : Fin N → ℝ) :
      g (JointMoments.negativeTranslate (hermitianCayley (hermitianDiagonal x))) =
        ‖Matrix.det (1+(hermitianCayley (hermitianDiagonal x) : Matrix (Fin N) (Fin N) ℂ))‖ ^
          (2*s) * f (-x) := by
    let U := JointMoments.negativeTranslate (hermitianCayley (hermitianDiagonal x))
    let D := ‖Matrix.det (1+(hermitianCayley (hermitianDiagonal x) : Matrix (Fin N) (Fin N) ℂ))‖
    have hD : 0 < D := by
      apply norm_pos_iff.mpr
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_hermitianCayley _)).ne_zero
    have h0 : |Proposal.z U 0| = D := by
      have h := (real_complex_derivative_diagonal_cayley x 0).1
      simpa only [iteratedDeriv_zero, pow_zero, one_mul, characteristicXi_zero, abs_one, mul_one] using h
    have h2 : |iteratedDeriv 2 (Proposal.z U) 0| =
        (2 : ℝ)⁻¹ ^ 2 * D * |characteristicXi N 2 (-x)| :=
      (real_complex_derivative_diagonal_cayley x 2).1
    change (|iteratedDeriv 2 (Proposal.z U) 0| ^ 2) * |Proposal.z U 0| ^ (2*(s-1)) =
      D^(2*s) * ((characteristicXi N 2 (-x))^2 / 16)
    rw [h0, h2, mul_pow, mul_pow, sq_abs, ← Real.rpow_two D]
    have he : D^(2:ℝ)*D^(2*(s-1)) = D^(2*s) := by
      rw [← Real.rpow_add hD]
      congr 1
      ring
    calc
      _ = (D^(2:ℝ)*D^(2*(s-1))) * ((characteristicXi N 2 (-x))^2 / 16) := by ring
      _ = _ := by rw [he]
  obtain ⟨hi, he⟩ := integral_haar_eq_generalizedCauchy_of_diagonal hN
    (by linarith : -(1/2 : ℝ) < s) (by linarith : (-1 : ℝ)/2 < s)
    g f hg hgn hgc hfn hfI hdiag
  refine ⟨hi, ?_⟩
  rw [he]
  unfold f
  simp_rw [characteristicXi_two, integral_div]
  ring

/-- The zeroth Haar moment in the notation of Proposition 1.10. -/
theorem haarZMoment_zero_eq_finiteGammaProduct (N : ℕ) (s : ℝ) (hs : 0 < s) :
    Proposal.haarZMoment N (fun _ : Fin 1 => 0) (fun _ => s) =
      JointMoments.finiteGammaProduct N s := by
  cases N with
  | zero =>
    simp [Proposal.haarZMoment, Proposal.z, JointMoments.unitaryModifiedCharacteristic,
      JointMoments.modifiedCharacteristic, JointMoments.finiteGammaProduct, printedCircularNormalizer]
  | succ N =>
    have h := (haar_real_mixed_derivative_moment (Nat.succ_pos N)
      (fun _ : Fin 1 => 0) (fun _ => s)
      (fun _ => hs.le) (by simpa using hs)).2
    simpa [Proposal.haarZMoment, characteristicXi_zero] using h

/-- The printed rational factor multiplying the zeroth Haar moment divided by
sixteen in Proposition 1.10. -/
def finiteSecondDerivativeFactor (N : ℕ) (s : ℝ) : ℝ :=
  let n : ℝ := N
  n^4/((2*s+3)*(2*s-1)) + 4*s*n^3/((2*s+3)*(2*s-1)) +
    4*(2*s^3+s^2-1)*n^2/((2*s+3)*(2*s-1)*(2*s+1)) -
    8*s*n/((2*s+3)*(2*s-1)*(2*s+1))

/-- The elementary moments of order two reduce to the printed polynomial
after the real characteristic derivative expansion. -/
theorem finiteSecondDerivativeFactor_eq_elementary (N : ℕ) (s : ℝ) (hs : 1/2 < s) :
    let n : ℝ := N
    let c := -n*(n-1)/(2*(2*s+1))
    let h := n*(n-1)*(n+2*s)*(n+2*s+1)/((2*s-1)*(2*s+1)^2*(2*s+3))
    finiteSecondDerivativeFactor N s = 4*(c^2+h) - 4*n*c + n^2 := by
  dsimp only [finiteSecondDerivativeFactor]
  field_simp [show 2*s+3 ≠ 0 by linarith, show 2*s-1 ≠ 0 by linarith,
    show 2*s+1 ≠ 0 by linarith]
  ring

/-- The second derivative Haar moment in terms of the first two expectations
of the elementary polynomial of order two. -/
theorem haarZMoment_two_zero_eq_elementary_moments {N : ℕ} (hN : 0 < N)
    (s : ℝ) (hs : 1/2 < s) :
    let μ := generalizedCauchyEigenvalueMeasure s N (by linarith)
    Proposal.haarZMoment N ![2, 0] ![1, s-1] =
      JointMoments.finiteGammaProduct N s / 16 *
        (4 * (∫ x, rowElementary x 2 ^ 2 ∂μ) -
          4*(N : ℝ) * (∫ x, rowElementary x 2 ∂μ) + (N : ℝ)^2) := by
  let μ := generalizedCauchyEigenvalueMeasure s N (by linarith)
  have hG : Proposal.haarZMoment N ![2, 0] ![1, s-1] =
      ∫ U, finiteSecondDerivativeMomentIntegrand s U ∂JointMoments.unitaryHaar N := by
    simp [Proposal.haarZMoment, finiteSecondDerivativeMomentIntegrand,
      Fin.prod_univ_two]
  change _ = JointMoments.finiteGammaProduct N s / 16 *
    (4 * (∫ x, rowElementary x 2 ^ 2 ∂μ) -
      4*(N : ℝ) * (∫ x, rowElementary x 2 ∂μ) + (N : ℝ)^2)
  rw [hG, (finiteSecondDerivativeMoment_transport hN s hs).2]
  have hInt (r : ℕ) (hr : r ≤ 2) : Integrable (fun x => rowElementary x 2 ^ r) μ := by
    have hW : (r : ℝ) < 2*s+1 := by
      have hR : (r : ℝ) ≤ 2 := by exact_mod_cast hr
      linarith
    have hi := integrable_elementaryProduct_generalizedCauchyEigenvalueMeasure s N (by linarith)
      (fun _ : Fin 1 => 2) (fun _ => r) (by simpa using hW)
    simpa only [Fin.prod_univ_one] using hi
  have h₁ : Integrable (fun x => rowElementary x 2) μ := by
    simpa only [pow_one] using hInt 1 (by decide)
  have h₂ := hInt 2 le_rfl
  congr 1
  calc
    _ = ∫ x, 4 * rowElementary x 2 ^ 2 - 4*(N : ℝ)*rowElementary x 2 + (N : ℝ)^2 ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    _ = _ := by
      have h₂' : Integrable (fun x => 4 * rowElementary x 2 ^ 2) μ :=
        h₂.const_mul 4
      have h₁' : Integrable (fun x => 4*(N : ℝ)*rowElementary x 2) μ :=
        h₁.const_mul _
      have hSub : Integrable (fun x => 4 * rowElementary x 2 ^ 2 -
          4*(N : ℝ)*rowElementary x 2) μ := h₂'.sub h₁'
      rw [integral_add hSub (integrable_const _), integral_sub h₂' h₁',
        integral_const_mul, integral_const_mul]
      simp [μ]

/-- Proposition 1.10 in size zero, where the characteristic is constant. -/
theorem haarZMoment_two_zero_rank_zero (s : ℝ) :
    Proposal.haarZMoment 0 ![2, 0] ![1, s-1] = 0 := by
  have hz (U : JointMoments.UnitaryMatrix 0) : Proposal.z U = fun _ : ℝ => 1 := by
    funext t
    simp [Proposal.z, JointMoments.unitaryModifiedCharacteristic, JointMoments.modifiedCharacteristic]
  simp [Proposal.haarZMoment, hz, Fin.prod_univ_two, iteratedDeriv_const]

end
end ExchangeableArrays
