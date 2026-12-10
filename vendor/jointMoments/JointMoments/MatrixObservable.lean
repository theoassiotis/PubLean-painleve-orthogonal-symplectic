module

public import JointMoments.Finite
public import CauchyMoments.HermitianClassObservables

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Positivity

/-! Measurable class functions for the Cayley transport in Proposition 2.5. -/

open MeasureTheory

namespace JointMoments

@[expose] public noncomputable section

def unitaryTraceResolvent {N : ℕ} (U : UnitaryMatrix N) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • ((1 + (U : Matrix (Fin N) (Fin N) ℂ)) *
    (1 - (U : Matrix (Fin N) (Fin N) ℂ))⁻¹)

def matrixJointObservable {N : ℕ} (s h : ℝ) (U : UnitaryMatrix N) : ℝ :=
  ‖Matrix.det (1 - (U : Matrix (Fin N) (Fin N) ℂ))‖ ^ (2 * s) *
    (2 : ℝ) ^ (-2 * h) * |(unitaryTraceResolvent U).trace.re| ^ (2 * h)

theorem matrixJointObservable_nonneg {N : ℕ} (s h : ℝ) (U : UnitaryMatrix N) :
    0 ≤ matrixJointObservable s h U := by
  unfold matrixJointObservable
  positivity

private theorem measurable_unitaryTraceResolvent (N : ℕ) :
    Measurable (unitaryTraceResolvent (N := N)) := by
  have hp : Continuous (fun U : UnitaryMatrix N => 1 + (U : Matrix (Fin N) (Fin N) ℂ)) :=
    continuous_const.add continuous_subtype_val
  have hm : Continuous (fun U : UnitaryMatrix N => 1 - (U : Matrix (Fin N) (Fin N) ℂ)) :=
    continuous_const.sub continuous_subtype_val
  have hinv : Measurable (fun U : UnitaryMatrix N =>
      (1 - (U : Matrix (Fin N) (Fin N) ℂ))⁻¹) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact hm.matrix_det.measurable.inv.smul hm.matrix_adjugate.measurable
  unfold unitaryTraceResolvent
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun k _ =>
    (hp.measurable.eval_matrix (i := i) (j := k)).mul (hinv.eval_matrix (i := k) (j := j)))

theorem measurable_matrixJointObservable (N : ℕ) (s h : ℝ) :
    Measurable (matrixJointObservable (N := N) s h) := by
  unfold matrixJointObservable
  have hm : Continuous (fun U : UnitaryMatrix N => 1 - (U : Matrix (Fin N) (Fin N) ℂ)) :=
    continuous_const.sub continuous_subtype_val
  have ht : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hr (t : ℝ) : Measurable (fun x : ℝ => x ^ t) := by fun_prop
  exact (((hr (2 * s)).comp hm.matrix_det.norm.measurable).mul
    (measurable_const (a := (2 : ℝ) ^ (-2 * h)))).mul
    ((hr (2 * h)).comp (continuous_abs.measurable.comp
      (ht.measurable.comp (measurable_unitaryTraceResolvent N))))

/-- The matrix form of the trace observable is a conjugacy class function. -/
theorem matrixJointObservable_conjugate {N : ℕ} (s h : ℝ) (V U : UnitaryMatrix N) :
    matrixJointObservable s h (V * U * star V) = matrixJointObservable s h U := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) V
  have hUV : ((V * U * star V : UnitaryMatrix N) : Matrix (Fin N) (Fin N) ℂ) =
      φ (U : Matrix (Fin N) (Fin N) ℂ) := rfl
  have hinv (A : Matrix (Fin N) (Fin N) ℂ) : φ A⁻¹ = (φ A)⁻¹ := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact map_ringInverse φ A
  have hdet : Matrix.det (1 - ((V * U * star V : UnitaryMatrix N) : Matrix (Fin N) (Fin N) ℂ)) =
      Matrix.det (1 - (U : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [hUV, show 1 - φ (U : Matrix (Fin N) (Fin N) ℂ) =
      φ (1 - (U : Matrix (Fin N) (Fin N) ℂ)) by rw [map_sub, map_one]]
    exact CauchyMoments.det_unitary_conjugation V _
  have hres : unitaryTraceResolvent (V * U * star V) = φ (unitaryTraceResolvent U) := by
    unfold unitaryTraceResolvent
    rw [hUV, map_smul, map_mul, hinv, map_add, map_sub, map_one]
  have htrace : (unitaryTraceResolvent (V * U * star V)).trace =
      (unitaryTraceResolvent U).trace := by
    rw [hres]
    change Matrix.trace (Unitary.conjStarAlgAut ℂ _ V (unitaryTraceResolvent U)) = _
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  unfold matrixJointObservable
  rw [hdet, htrace]

end

end JointMoments
