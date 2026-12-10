module

public import ExchangeableArrays.HaarDerivativeIdentities
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Tactic.Ring

/-! The derivative moduli depend continuously on the unitary matrix. -/

public section

noncomputable section
open Finset
open scoped BigOperators

namespace ExchangeableArrays

private theorem continuous_iteratedDeriv_right_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {n : ℕ} (hf : ContDiff ℝ n f) :
    Continuous (fun a : E => iteratedDeriv n (fun t : ℝ => f (a, t)) 0) := by
  let g : ℝ →L[ℝ] E × ℝ := ContinuousLinearMap.inr ℝ E ℝ
  have hDeriv (a : E) : iteratedDeriv n (fun t : ℝ => f (a, t)) 0 =
      iteratedFDeriv ℝ n f (a, 0) (fun _ => (0, 1)) := by
    let shift (p : E × ℝ) := f ((a, 0) + p)
    have hs : ContDiff ℝ n shift := hf.comp (by fun_prop)
    have hfun : (fun t : ℝ => f (a, t)) = shift ∘ g := by
      funext t
      simp [shift, g]
    rw [hfun, iteratedDeriv_eq_iteratedFDeriv, g.iteratedFDeriv_comp_right hs 0 le_rfl]
    change (iteratedFDeriv ℝ n shift (g 0)) (fun _ => g 1) = _
    rw [map_zero]
    dsimp only [shift]
    rw [iteratedFDeriv_comp_add_left]
    simp [g]
  simp_rw [hDeriv]
  exact (continuous_eval_const (fun _ : Fin n => ((0 : E), (1 : ℝ)))).comp
    (hf.continuous_iteratedFDeriv'.comp (continuous_id.prodMk continuous_const))

private def phaseAdjustedMatrixCharacteristic {N : ℕ} (a : ℂ)
    (p : (Fin N → Fin N → ℂ) × ℝ) : ℂ :=
  Complex.exp (a * (p.2 : ℂ)) *
    Matrix.det (Matrix.of (fun i j => (1 : Matrix (Fin N) (Fin N) ℂ) i j -
      Complex.exp (-Complex.I * (p.2 : ℂ)) * p.1 i j))

private theorem contDiff_phaseAdjustedMatrixCharacteristic {N : ℕ} (a : ℂ) (n : ℕ) :
    ContDiff ℝ n (phaseAdjustedMatrixCharacteristic (N := N) a) := by
  have hcast : ContDiff ℝ n (fun p : (Fin N → Fin N → ℂ) × ℝ => (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  unfold phaseAdjustedMatrixCharacteristic
  simp only [Matrix.det_apply, Matrix.of_apply]
  fun_prop

private theorem phaseAdjustedMatrixCharacteristic_apply {N : ℕ} (a : ℂ)
    (U : JointMoments.UnitaryMatrix N) (t : ℝ) :
    phaseAdjustedMatrixCharacteristic a ((fun i j => U.val i j), t) =
      Complex.exp (a * (t : ℂ)) * unitaryCharacteristic U t := by
  unfold phaseAdjustedMatrixCharacteristic unitaryCharacteristic
  congr 2

/-- The time-dependent phase stripped of its t-independent unitary factor. -/
theorem continuous_iteratedDeriv_phaseAdjusted_zero (N n : ℕ) (a : ℂ) :
    Continuous (fun U : JointMoments.UnitaryMatrix N =>
      iteratedDeriv n (fun t : ℝ => Complex.exp (a * (t : ℂ)) * unitaryCharacteristic U t) 0) :=
  by
  have hU : Continuous (fun U : JointMoments.UnitaryMatrix N => fun i j => U.val i j) :=
    continuous_subtype_val
  have hc := (continuous_iteratedDeriv_right_zero
    (contDiff_phaseAdjustedMatrixCharacteristic (N := N) a n)).comp hU
  simpa only [Function.comp_def, phaseAdjustedMatrixCharacteristic_apply] using hc

theorem continuous_norm_iteratedDeriv_unitaryCharacteristic_zero (N n : ℕ) :
    Continuous (fun U : JointMoments.UnitaryMatrix N =>
      ‖iteratedDeriv n (unitaryCharacteristic U) 0‖) := by
  simpa using (continuous_iteratedDeriv_phaseAdjusted_zero N n 0).norm

theorem abs_iteratedDeriv_unitaryModifiedCharacteristic_eq_phaseAdjusted {N : ℕ}
    (U : JointMoments.UnitaryMatrix N) (n : ℕ) :
    |iteratedDeriv n (JointMoments.unitaryModifiedCharacteristic U) 0| =
      ‖iteratedDeriv n (fun t : ℝ =>
        Complex.exp ((Complex.I * (N : ℂ) / 2) * (t : ℂ)) * unitaryCharacteristic U t) 0‖ := by
  let f (t : ℝ) := Complex.exp ((Complex.I * (N : ℂ) / 2) * (t : ℂ)) * unitaryCharacteristic U t
  have hF : ContDiff ℝ n f := by
    have h := (contDiff_phaseAdjustedMatrixCharacteristic (N := N) (Complex.I * (N : ℂ) / 2) n).comp
      (contDiff_const.prodMk (f := fun _ : ℝ => fun i j => U.val i j) contDiff_id)
    simpa only [Function.comp_def, phaseAdjustedMatrixCharacteristic_apply, id_eq] using h
  have hEqual : (fun t : ℝ => (JointMoments.unitaryModifiedCharacteristic U t : ℂ)) =
      fun t => Complex.exp (-unitaryPhaseOffset U) * f t := by
    funext t
    dsimp only [f]
    rw [unitaryCharacteristic_eq_phase, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add]
    have h : -unitaryPhaseOffset U + Complex.I * (N : ℂ) / 2 * (t : ℂ) +
        (-Complex.I * (N : ℂ) / 2 * (t : ℂ) + unitaryPhaseOffset U) = 0 := by ring
    rw [h, Complex.exp_zero, one_mul]
  have hp : ‖Complex.exp (-unitaryPhaseOffset U)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [unitaryPhaseOffset, Complex.mul_re]
  have hDeriv := congrArg (fun g : ℝ → ℂ => iteratedDeriv n g 0) hEqual
  have hCast := iteratedDeriv_real_to_complex (t := (0 : ℝ))
    (contDiff_unitaryModifiedCharacteristic U n).contDiffAt
  change iteratedDeriv n (fun t : ℝ => (JointMoments.unitaryModifiedCharacteristic U t : ℂ)) 0 =
    iteratedDeriv n (fun t : ℝ => Complex.exp (-unitaryPhaseOffset U) * f t) 0 at hDeriv
  rw [hCast, iteratedDeriv_const_mul _ hF.contDiffAt] at hDeriv
  have hn := congrArg norm hDeriv
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, hp, f] using hn

theorem continuous_abs_iteratedDeriv_unitaryModifiedCharacteristic_zero (N n : ℕ) :
    Continuous (fun U : JointMoments.UnitaryMatrix N =>
      |iteratedDeriv n (JointMoments.unitaryModifiedCharacteristic U) 0|) := by
  simp_rw [abs_iteratedDeriv_unitaryModifiedCharacteristic_eq_phaseAdjusted]
  exact (continuous_iteratedDeriv_phaseAdjusted_zero N n (Complex.I * (N : ℂ) / 2)).norm

theorem unitaryCharacteristic_conjugate {N : ℕ} (V U : JointMoments.UnitaryMatrix N) :
    unitaryCharacteristic (V * U * star V) = unitaryCharacteristic U := by
  funext t
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) V
  have hU : ((V * U * star V : JointMoments.UnitaryMatrix N) : Matrix (Fin N) (Fin N) ℂ) =
      φ (U : Matrix (Fin N) (Fin N) ℂ) := by
    rw [show φ = Unitary.conjStarAlgAut ℂ _ V from rfl, Unitary.conjStarAlgAut_apply]
    rfl
  unfold unitaryCharacteristic
  rw [hU, show 1 - Complex.exp (-Complex.I * (t : ℂ)) • φ (U : Matrix (Fin N) (Fin N) ℂ) =
      φ (1 - Complex.exp (-Complex.I * (t : ℂ)) • (U : Matrix (Fin N) (Fin N) ℂ)) by
    rw [map_sub, map_one, map_smul]]
  exact CauchyMoments.det_unitary_conjugation _ _

theorem abs_iteratedDeriv_unitaryModifiedCharacteristic_conjugate {N : ℕ}
    (V U : JointMoments.UnitaryMatrix N) (n : ℕ) :
    |iteratedDeriv n (JointMoments.unitaryModifiedCharacteristic (V * U * star V)) 0| =
      |iteratedDeriv n (JointMoments.unitaryModifiedCharacteristic U) 0| := by
  simp only [abs_iteratedDeriv_unitaryModifiedCharacteristic_eq_phaseAdjusted,
    unitaryCharacteristic_conjugate]

end ExchangeableArrays
