import JointMoments.ExteriorL2Operator
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic.NoncommRing

/-! The kernel representative of Bufetov's cut projection in (37).
The feature vectors are obtained by restricting the inverse exterior
compression of the original reproducing rows. -/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Ring

namespace JointMoments
noncomputable section

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The exterior compression on the original range, extended by the identity
on its orthogonal complement before taking the inverse. -/
def cutCompressionFactor (P Q : H →L[ℝ] H) : H →L[ℝ] H :=
  1 - P * (1 - Q) * P

theorem cutCompressionFactor_isUnit (P Q : H →L[ℝ] H) (hP : IsStarProjection P)
    (hn : ‖(1 - Q) * P‖ < 1) : IsUnit (cutCompressionFactor P Q) := by
  apply isUnit_one_sub_of_norm_lt_one
  rw [mul_assoc]
  exact (norm_mul_le _ _).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le P hP)).trans_lt hn)

theorem cutCompressionFactor_star (P Q : H →L[ℝ] H)
    (hP : star P = P) (hQ : star Q = Q) :
    star (cutCompressionFactor P Q) = cutCompressionFactor P Q := by
  simp only [cutCompressionFactor, star_sub, star_one, star_mul, hP, hQ, mul_assoc]

omit [CompleteSpace H] in
private theorem cutCompressionFactor_mul_P (P Q : H →L[ℝ] H) (hP : P * P = P) :
    cutCompressionFactor P Q * P = P * Q * P := by
  calc
    _ = P - P * (1 - Q) * (P * P) := by unfold cutCompressionFactor; noncomm_ring
    _ = P - P * (1 - Q) * P := by rw [hP]
    _ = _ := by
      calc
        _ = P - P * P + P * Q * P := by noncomm_ring
        _ = _ := by rw [hP, sub_self, zero_add]

omit [CompleteSpace H] in
private theorem P_mul_cutCompressionFactor (P Q : H →L[ℝ] H) (hP : P * P = P) :
    P * cutCompressionFactor P Q = cutCompressionFactor P Q * P := by
  calc
    _ = P - (P * P) * (1 - Q) * P := by unfold cutCompressionFactor; noncomm_ring
    _ = P - P * (1 - Q) * P := by rw [hP]
    _ = _ := by
      unfold cutCompressionFactor
      rw [sub_mul, one_mul, mul_assoc (P * (1 - Q)), hP]

omit [CompleteSpace H] in
theorem cutCompressionInverse_mul_P (P Q : H →L[ℝ] H) (hP : P * P = P)
    (hD : IsUnit (cutCompressionFactor P Q)) :
    (cutCompressionFactor P Q)⁻¹ʳ * P = P * (cutCompressionFactor P Q)⁻¹ʳ := by
  let D := cutCompressionFactor P Q
  apply (Ring.eq_mul_inverse_iff_mul_eq _ _ D hD).mpr
  rw [mul_assoc, P_mul_cutCompressionFactor P Q hP, Ring.inverse_mul_cancel_left _ _ hD]

omit [CompleteSpace H] in
/-- The inverse from (37), when paired with original reproducing rows,
can be computed with the self-adjoint exterior compression. -/
theorem cutProjection_eq_compression (P Q : H →L[ℝ] H) (hP : P * P = P)
    (hA : IsUnit (cutFactor P Q)) (hD : IsUnit (cutCompressionFactor P Q)) :
    cutProjection P Q = Q * ((cutCompressionFactor P Q)⁻¹ʳ * P) * Q := by
  let D := cutCompressionFactor P Q
  let A := cutFactor P Q
  have hPA : P * A = D * P := by
    rw [cutCompressionFactor_mul_P P Q hP]
    calc
      _ = P - P * P + P * Q * P := by unfold A cutFactor; noncomm_ring
      _ = _ := by rw [hP, sub_self, zero_add]
  have h := (Ring.eq_mul_inverse_iff_mul_eq _ _ A hA).mpr
    (show (D⁻¹ʳ * P) * A = P by
      rw [mul_assoc, hPA, Ring.inverse_mul_cancel_left _ _ hD])
  change Q * P * A⁻¹ʳ * Q = Q * (D⁻¹ʳ * P) * Q
  rw [mul_assoc Q, h]

end Operators

section Kernels

variable {α : Type*} [MeasurableSpace α] {m : Measure α}

local notation "L²" => Lp ℝ 2 m

/-- Original reproducing rows after the cut and its inverse compression. -/
def cutRows (A : Set α) (hA : MeasurableSet A) (P : L² →L[ℝ] L²) (r : α → L²) : α → L² :=
  A.indicator fun x => indicatorOnL2 A hA
    ((cutCompressionFactor P (indicatorOnL2 A hA))⁻¹ʳ (r x))

/-- The literal pointwise Gram kernel of the cut rows. In particular the
value on the diagonal is their squared norm. -/
def cutGramKernel (A : Set α) (hA : MeasurableSet A) (P : L² →L[ℝ] L²) (r : α → L²)
    (z : α × α) : ℝ :=
  ⟪cutRows A hA P r z.1, cutRows A hA P r z.2⟫_ℝ

theorem cutGramKernel_measurable (A : Set α) (hA : MeasurableSet A) (P : L² →L[ℝ] L²)
    (r : α → L²) (hr : StronglyMeasurable r) : Measurable (cutGramKernel A hA P r) := by
  have ht : StronglyMeasurable (cutRows A hA P r) := by
    unfold cutRows
    exact ((indicatorOnL2 A hA).continuous.comp_stronglyMeasurable
      ((cutCompressionFactor P (indicatorOnL2 A hA))⁻¹ʳ.continuous.comp_stronglyMeasurable hr)).indicator hA
  exact (continuous_inner.comp_stronglyMeasurable
    ((ht.comp_measurable measurable_fst).prodMk (ht.comp_measurable measurable_snd))).measurable

theorem cutGramKernel_swap (A : Set α) (hA : MeasurableSet A) (P : L² →L[ℝ] L²)
    (r : α → L²) (z : α × α) :
    cutGramKernel A hA P r z.swap = cutGramKernel A hA P r z :=
  real_inner_comm _ _

theorem cutGramKernel_eq_zero (A : Set α) (hA : MeasurableSet A) (P : L² →L[ℝ] L²)
    (r : α → L²) (z : α × α) (hz : ¬ (z.1 ∈ A ∧ z.2 ∈ A)) :
    cutGramKernel A hA P r z = 0 := by
  rcases not_and_or.mp hz with h | h
  · simp [cutGramKernel, cutRows, indicator_of_notMem h]
  · simp [cutGramKernel, cutRows, indicator_of_notMem h]

/-- On the inside, the Gram kernel is the original row pairing with one
insertion of the inverse compression. This is the kernel in the finite
determinant factorization. -/
theorem cutGramKernel_eq_inner_compression (A : Set α) (hA : MeasurableSet A)
    (P : L² →L[ℝ] L²) (hP : IsStarProjection P) (r : α → L²)
    (hr : ∀ x, P (r x) = r x) (hn : ‖(1 - indicatorOnL2 A hA) * P‖ < 1)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) :
    cutGramKernel A hA P r (x, y) =
      ⟪r x, ((cutCompressionFactor P (indicatorOnL2 A hA))⁻¹ʳ) (r y)⟫_ℝ := by
  let Q : L² →L[ℝ] L² := indicatorOnL2 A hA
  let D := cutCompressionFactor P Q
  let B := D⁻¹ʳ
  have hD : IsUnit D := cutCompressionFactor_isUnit P Q hP hn
  have hQ : Q.adjoint = Q := indicatorOnL2_star A hA
  have hPs : P.adjoint = P := hP.isSelfAdjoint.star_eq
  have hp (z : α) : P (B (r z)) = B (r z) := by
    have he := congrArg (fun T : L² →L[ℝ] L² => T (r z))
      (cutCompressionInverse_mul_P P Q hP.isIdempotentElem hD)
    change B (P (r z)) = P (B (r z)) at he
    rw [hr z] at he
    exact he.symm
  have hq (f : L²) : Q (Q f) = Q f :=
    congrArg (fun T : L² →L[ℝ] L² => T f) (indicatorOnL2_mul_self A hA)
  have hDx : D (B (r x)) = r x :=
    congrArg (fun T : L² →L[ℝ] L² => T (r x)) (Ring.mul_inverse_cancel D hD)
  have hDx' : D (B (r x)) = P (Q (B (r x))) := by
    have he := congrArg (fun T : L² →L[ℝ] L² => T (B (r x)))
      (cutCompressionFactor_mul_P P Q hP.isIdempotentElem)
    change D (P (B (r x))) = P (Q (P (B (r x)))) at he
    simpa only [hp x] using he
  unfold cutGramKernel cutRows
  simp only [indicator_of_mem hx, indicator_of_mem hy]
  change ⟪Q (B (r x)), Q (B (r y))⟫_ℝ = ⟪r x, B (r y)⟫_ℝ
  calc
    _ = ⟪Q (Q (B (r x))), B (r y)⟫_ℝ := by
      simpa only [hQ] using Q.adjoint_inner_right (Q (B (r x))) (B (r y))
    _ = ⟪Q (B (r x)), B (r y)⟫_ℝ := by rw [hq]
    _ = ⟪P (Q (B (r x))), B (r y)⟫_ℝ := by
      simpa only [hPs, hp y] using
        (P.adjoint_inner_right (Q (B (r x))) (B (r y)))
    _ = _ := by rw [← hDx', hDx]

/-- The cut projection acts by pairing against the restricted rows. -/
theorem cutProjection_ae_pair (A : Set α) (hA : MeasurableSet A) (P : L² →L[ℝ] L²)
    (hP : IsStarProjection P) (r : α → L²)
    (hact : ∀ f : L², P f =ᵐ[m] fun x => ⟪r x, f⟫_ℝ)
    (hn : ‖(1 - indicatorOnL2 A hA) * P‖ < 1) (f : L²) :
    cutProjection P (indicatorOnL2 A hA) f =ᵐ[m] fun x => ⟪cutRows A hA P r x, f⟫_ℝ := by
  let Q : L² →L[ℝ] L² := indicatorOnL2 A hA
  let B := (cutCompressionFactor P Q)⁻¹ʳ
  have hQ : star Q = Q := indicatorOnL2_star A hA
  have hD := cutCompressionFactor_isUnit P Q hP hn
  have hB : star B = B := by
    change star (cutCompressionFactor P Q)⁻¹ʳ = _
    rw [← Ring.inverse_star, cutCompressionFactor_star P Q hP.isSelfAdjoint.star_eq hQ]
  have hT : cutProjection P Q = Q * P * B * Q := by
    rw [cutProjection_eq_compression P Q hP.isIdempotentElem (isUnit_cutFactor P Q hn) hD,
      cutCompressionInverse_mul_P P Q hP.isIdempotentElem hD, ← mul_assoc]
  rw [show indicatorOnL2 (m := m) A hA = Q from rfl, hT]
  change Q (P (B (Q f))) =ᵐ[m] _
  filter_upwards [indicatorOnL2_apply_ae A hA (P (B (Q f))), hact (B (Q f))] with x hx hp
  change Q (P (B (Q f))) x = _ at hx
  rw [hx]
  by_cases h : x ∈ A
  · rw [indicator_of_mem h, hp, cutRows, indicator_of_mem h]
    have hQ' : Q.adjoint = Q := hQ
    have hB' : (B : L² →L[ℝ] L²).adjoint = B := hB
    rw [← B.adjoint_inner_left, hB', ← Q.adjoint_inner_left, hQ']
  · rw [indicator_of_notMem h, cutRows, indicator_of_notMem h, inner_zero_left]

/-- The restricted rows belong to the range of the actual cut projection. -/
theorem cutProjection_fixes_cutRows (A : Set α) (hA : MeasurableSet A) (P : L² →L[ℝ] L²)
    (hP : IsStarProjection P) (r : α → L²) (hr : ∀ x, P (r x) = r x)
    (hn : ‖(1 - indicatorOnL2 A hA) * P‖ < 1) (x : α) :
    cutProjection P (indicatorOnL2 A hA) (cutRows A hA P r x) = cutRows A hA P r x := by
  let Q : L² →L[ℝ] L² := indicatorOnL2 A hA
  let B := (cutCompressionFactor P Q)⁻¹ʳ
  have hD := cutCompressionFactor_isUnit P Q hP hn
  unfold cutRows
  by_cases h : x ∈ A
  · rw [indicator_of_mem h]
    change cutProjection P Q (Q (B (r x))) = Q (B (r x))
    have hcomm : B (P (r x)) = P (B (r x)) :=
      congrArg (fun T : L² →L[ℝ] L² => T (r x))
        (cutCompressionInverse_mul_P P Q hP.isIdempotentElem hD)
    rw [hr x] at hcomm
    rw [hcomm]
    exact congrArg (fun T : L² →L[ℝ] L² => T (B (r x)))
      (cutProjection_mul_cut P Q hP.isIdempotentElem
        (indicatorOnL2_mul_self A hA) (isUnit_cutFactor P Q hn))
  · rw [indicator_of_notMem h, map_zero]

/-- Each cut row represents the literal Gram kernel section in Lebesgue
`L²`. This gives the squared-row identity in the conditional variance proof. -/
theorem cutGramKernel_row_ae (A : Set α) (hA : MeasurableSet A) (P : L² →L[ℝ] L²)
    (hP : IsStarProjection P) (r : α → L²) (hr : ∀ x, P (r x) = r x)
    (hact : ∀ f : L², P f =ᵐ[m] fun x => ⟪r x, f⟫_ℝ)
    (hn : ‖(1 - indicatorOnL2 A hA) * P‖ < 1) (x : α) :
    cutRows A hA P r x =ᵐ[m] fun y => cutGramKernel A hA P r (x, y) := by
  have hp := cutProjection_ae_pair A hA P hP r hact hn (cutRows A hA P r x)
  rw [cutProjection_fixes_cutRows A hA P hP r hr hn] at hp
  exact hp.mono fun y hy => hy.trans (real_inner_comm _ _)

theorem cutGramKernel_integral_sq (A : Set α) (hA : MeasurableSet A) (P : L² →L[ℝ] L²)
    (hP : IsStarProjection P) (r : α → L²) (hr : ∀ x, P (r x) = r x)
    (hact : ∀ f : L², P f =ᵐ[m] fun x => ⟪r x, f⟫_ℝ)
    (hn : ‖(1 - indicatorOnL2 A hA) * P‖ < 1) (x : α) :
    Integrable (fun y => cutGramKernel A hA P r (x, y) ^ 2) m ∧
      (∫ y, cutGramKernel A hA P r (x, y) ^ 2 ∂m) = cutGramKernel A hA P r (x, x) := by
  let t := cutRows A hA P r x
  have ht := cutGramKernel_row_ae A hA P hP r hr hact hn x
  have hs := ht.mono fun y hy => congrArg (· ^ 2) hy
  constructor
  · exact ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable t)).mp (Lp.memLp t)).congr hs
  · rw [← integral_congr_ae hs]
    change (∫ y, t y ^ 2 ∂m) = ⟪t, t⟫_ℝ
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, pow_two]

theorem cutProjection_ae_integral (A : Set α) (hA : MeasurableSet A) (P : L² →L[ℝ] L²)
    (hP : IsStarProjection P) (r : α → L²) (hr : ∀ x, P (r x) = r x)
    (hact : ∀ f : L², P f =ᵐ[m] fun x => ⟪r x, f⟫_ℝ)
    (hn : ‖(1 - indicatorOnL2 A hA) * P‖ < 1) (f : L²) :
    cutProjection P (indicatorOnL2 A hA) f =ᵐ[m]
      fun x => ∫ y, cutGramKernel A hA P r (x, y) * f y ∂m := by
  filter_upwards [cutProjection_ae_pair A hA P hP r hact hn f] with x hx
  rw [hx, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutGramKernel_row_ae A hA P hP r hr hact hn x] with y hy
  rw [RCLike.inner_apply, RCLike.conj_to_real, hy, mul_comm]

end Kernels

end
end JointMoments
