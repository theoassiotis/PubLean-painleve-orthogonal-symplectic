import BaileyKeating.TensorPowerCore
import BaileyKeating.StandardCharacter

/-!
# Actual compact symplectic tensor powers

The degree-d tensor power is represented in its ordinary coordinate basis,
indexed by `Fin d → SpIndex N`. This family is not asserted irreducible.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix MeasureTheory

abbrev SpTensorVector (N d : ℕ) := (Fin d → SpIndex N) → ℂ

def tensorSpAction (N d : ℕ) : Representation ℂ (Sp N) (SpTensorVector N d) where
  toFun g := Matrix.toLin' (TensorPower.matrix d (spMatrix g))
  map_one' := by
    change Matrix.toLin' (TensorPower.matrix d 1) = 1
    rw [TensorPower.matrix_one, Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    change Matrix.toLin' (TensorPower.matrix d (spMatrix g * spMatrix h)) = _
    rw [TensorPower.matrix_mul, Matrix.toLin'_mul]
    rfl

def tensorSpRepresentation (N d : ℕ) :
    CompactRepresentation (Sp N) (SpTensorVector N d) where
  toRepresentation := tensorSpAction N d
  continuous := by
    apply continuous_clm_apply.mpr
    intro v
    have hc := (TensorPower.continuous_matrix (ι := SpIndex N) d).comp (continuous_spMatrix N)
    apply continuous_pi
    intro x
    change Continuous (fun g : Sp N => ∑ y, TensorPower.matrix d (spMatrix g) x y * v y)
    apply continuous_finset_sum
    intro y _
    exact ((continuous_apply y).comp ((continuous_apply x).comp hc)).mul continuous_const

theorem tensorSp_character (N d : ℕ) (g : Sp N) :
    (tensorSpRepresentation N d).character g = (spMatrix g).trace ^ d := by
  change LinearMap.trace ℂ (SpTensorVector N d)
    (Matrix.toLin' (TensorPower.matrix d (spMatrix g))) = _
  rw [Matrix.trace_toLin'_eq, TensorPower.trace_matrix]

theorem tensorSp_character_torus (m d : ℕ) (z : Fin (m + 1) → Circle) :
    (tensorSpRepresentation (m + 1) d).character (spTorus z) =
      (TypeC.gtSymplecticSchur (TypeC.firstFundamentalSignature m)
        (fun i => Circle.toUnits (z i))) ^ d := by
  rw [tensorSp_character, ← standardSp_character_eq_trace,
    standardSp_character_eq_firstFundamental]

theorem tensorSpAction_negOne (N d : ℕ) :
    tensorSpAction N d (spNegOne N) = (-1 : ℂ) ^ d • LinearMap.id := by
  change Matrix.toLin' (TensorPower.matrix d (-1 : SpMatrix N)) = _
  rw [TensorPower.matrix_neg, TensorPower.matrix_one, map_smul, Matrix.toLin'_one]

theorem tensorSp_odd_invariants_eq_bot (N d : ℕ) (hd : Odd d) :
    (tensorSpAction N d).invariants = ⊥ := by
  apply le_antisymm
  · intro v hv
    have hn := hv (spNegOne N)
    rw [tensorSpAction_negOne, hd.neg_one_pow] at hn
    simp only [LinearMap.smul_apply, LinearMap.id_apply, neg_one_smul] at hn
    have hz : v + v = 0 := (congrArg (fun w => w + v) hn.symm).trans (neg_add_cancel v)
    have hs : (2 : ℂ) • v = 0 := by simpa only [two_smul] using hz
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  · exact bot_le

/-- Every odd defining trace moment vanishes, in all ranks. -/
theorem integral_sp_trace_odd (N d : ℕ) (hd : Odd d) :
    (∫ g : Sp N, (spMatrix g).trace ^ d ∂spHaar N) = 0 := by
  simp_rw [← tensorSp_character N d]
  exact (tensorSpRepresentation N d).integral_character_eq_zero_of_invariants_eq_bot
    (spHaar N) (tensorSp_odd_invariants_eq_bot N d hd)

end BaileyKeating.Analytic
