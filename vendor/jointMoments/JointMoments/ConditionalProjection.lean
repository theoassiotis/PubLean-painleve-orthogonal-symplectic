module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Tactic.NoncommRing

/-! The operator formula in Bufetov, Proposition 2.5, for restriction to a
measurable set. In Lemma 2.14, `Q` is multiplication by the inside indicator.
This module proves the operator claim. Identifying the conditioned point law
with its projection requires the separate multiplicative-functional result. -/

namespace JointMoments

open scoped Ring

@[expose] public noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Bufetov's operator `1 + (g - 1) P` when `g` is an indicator. -/
def cutFactor (P Q : E →L[ℝ] E) : E →L[ℝ] E := 1 - (1 - Q) * P

/-- The projection formula in Proposition 2.5, for an indicator `Q`. -/
def cutProjection (P Q : E →L[ℝ] E) : E →L[ℝ] E :=
  Q * P * (cutFactor P Q)⁻¹ʳ * Q

theorem isUnit_cutFactor (P Q : E →L[ℝ] E) (h : ‖(1 - Q) * P‖ < 1) :
    IsUnit (cutFactor P Q) :=
  isUnit_one_sub_of_norm_lt_one h

private theorem cutFactor_mul_projection (P Q : E →L[ℝ] E) (hP : P * P = P) :
    cutFactor P Q * P = Q * P := by
  calc
    cutFactor P Q * P = P - (1 - Q) * (P * P) := by unfold cutFactor; noncomm_ring
    _ = Q * P := by rw [hP]; noncomm_ring

private theorem projection_mul_cutFactor (P Q : E →L[ℝ] E) (hP : P * P = P) :
    P * cutFactor P Q = P * Q * P := by
  calc
    P * cutFactor P Q = P - P * P + P * Q * P := by unfold cutFactor; noncomm_ring
    _ = P * Q * P := by rw [hP, sub_self, zero_add]

/-- The proposed projection is the identity on the image of the cut of the
original projection. This is Bufetov's calculation on elements of `√g L`. -/
theorem cutProjection_mul_cut (P Q : E →L[ℝ] E) (hP : P * P = P) (hQ : Q * Q = Q)
    (h : IsUnit (cutFactor P Q)) : cutProjection P Q * (Q * P) = Q * P := by
  calc
    cutProjection P Q * (Q * P) =
        Q * P * (cutFactor P Q)⁻¹ʳ * ((Q * Q) * P) := by unfold cutProjection; noncomm_ring
    _ = Q * P * ((cutFactor P Q)⁻¹ʳ * (cutFactor P Q * P)) := by
      rw [hQ, ← cutFactor_mul_projection P Q hP]; noncomm_ring
    _ = Q * P := by rw [Ring.inverse_mul_cancel_left _ _ h, mul_assoc, hP]

private theorem cut_adj_mul_cutProjection (P Q : E →L[ℝ] E) (hP : P * P = P)
    (hQ : Q * Q = Q) (h : IsUnit (cutFactor P Q)) :
    (P * Q) * cutProjection P Q = P * Q := by
  calc
    (P * Q) * cutProjection P Q = P * (Q * Q) * P * (cutFactor P Q)⁻¹ʳ * Q := by
      unfold cutProjection; noncomm_ring
    _ = P * (cutFactor P Q * (cutFactor P Q)⁻¹ʳ) * Q := by
      rw [hQ, ← projection_mul_cutFactor P Q hP]; noncomm_ring
    _ = P * Q := by rw [Ring.mul_inverse_cancel _ h, mul_one]

/-- Bufetov's restriction operator is self-adjoint and idempotent. Its range
equals the image of the original range under the inside projection. -/
theorem cutProjection_spec (P Q : E →L[ℝ] E) (hP : P * P = P) (hQ : Q * Q = Q)
    (hPstar : star P = P) (hQstar : star Q = Q) (h : IsUnit (cutFactor P Q)) :
    star (cutProjection P Q) = cutProjection P Q ∧
    cutProjection P Q * cutProjection P Q = cutProjection P Q ∧
    Set.range (cutProjection P Q) = Set.range (Q * P : E →L[ℝ] E) := by
  let T := cutProjection P Q
  let U := (cutFactor P Q)⁻¹ʳ * Q
  have hT : T = Q * P * U := by unfold T U cutProjection; rw [mul_assoc]
  have hfix : T * (Q * P) = Q * P := cutProjection_mul_cut P Q hP hQ h
  have horth : (P * Q) * T = P * Q := cut_adj_mul_cutProjection P Q hP hQ h
  have hstarfix : star T * (Q * P) = Q * P := by
    simpa only [star_mul, hQstar, hPstar] using congrArg star horth
  have hGram : star T * T = T := by
    calc
      star T * T = star T * ((Q * P) * U) := congrArg (star T * ·) hT
      _ = (star T * (Q * P)) * U := (mul_assoc _ _ _).symm
      _ = T := by rw [hstarfix, ← hT]
  have hsa : star T = T := by
    have hsGram : star T * T = star T := by
      simpa only [star_mul, star_star] using congrArg star hGram
    exact hsGram.symm.trans hGram
  refine ⟨hsa, ?_, ?_⟩
  · exact (congrArg (· * T) hsa).symm.trans hGram
  · apply Set.Subset.antisymm
    · rintro z ⟨x, rfl⟩
      exact ⟨U x, congrArg (fun B : E →L[ℝ] E => B x) hT.symm⟩
    · rintro z ⟨x, rfl⟩
      refine ⟨(Q * P) x, ?_⟩
      exact congrArg (fun B : E →L[ℝ] E => B x) hfix

/-- A norm-small exterior compression cannot annihilate the whole original
range. In particular the cut projection in Lemma 2.14 is nonzero. -/
theorem cutProjection_ne_zero (P Q : E →L[ℝ] E) (hP : P * P = P) (hQ : Q * Q = Q)
    (hn : ‖(1 - Q) * P‖ < 1) (hPne : P ≠ 0) : cutProjection P Q ≠ 0 := by
  intro hz
  have hA := isUnit_cutFactor P Q hn
  have hQP : Q * P = 0 := by
    rw [← cutProjection_mul_cut P Q hP hQ hA, hz, zero_mul]
  have hp := cutFactor_mul_projection P Q hP
  rw [hQP] at hp
  apply hPne
  have he := congrArg (fun B : E →L[ℝ] E => (cutFactor P Q)⁻¹ʳ * B) hp
  rwa [Ring.inverse_mul_cancel_left _ _ hA, mul_zero] at he

/-- Factor the full marked operator by the exterior-void operator, as in
the determinant-ratio proof of Bufetov's Proposition 2.7. -/
theorem markedOperator_factor_cut (P Q G : E →L[ℝ] E) (hA : IsUnit (cutFactor P Q)) :
    1 + (G - (1 - Q)) * P = (1 + G * P * (cutFactor P Q)⁻¹ʳ) * cutFactor P Q := by
  rw [add_mul, one_mul, Ring.inverse_mul_cancel_right _ _ hA]
  unfold cutFactor
  noncomm_ring

/-- After restricting the marked operator to the interior, its remaining
factor is the mark times the cut projection. -/
theorem markedOperator_cutProjection (P Q G : E →L[ℝ] E) (hG : G * Q = G) :
    G * P * (cutFactor P Q)⁻¹ʳ * Q = G * cutProjection P Q := by
  unfold cutProjection
  calc
    _ = (G * Q) * P * (cutFactor P Q)⁻¹ʳ * Q := by rw [hG]
    _ = _ := by noncomm_ring

end
end JointMoments
