module

public import PainleveOrthogonalSymplectic.RHModelEntryJets
import Mathlib.Tactic

/-! Real symmetry of the actual model Riemann–Hilbert solution. -/

open Filter Set MeasureTheory Complex ComplexConjugate
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- Conjugation by `σ₃` after entrywise complex conjugation. -/
def rhRealConjugate (M : RHMatrix) : RHMatrix :=
  !![conj (M 0 0), -conj (M 0 1); -conj (M 1 0), conj (M 1 1)]

theorem rhRealConjugate_eq_sigma3 (M : RHMatrix) :
    rhRealConjugate M = rhSigma3 * M.map (starRingEnd ℂ) * rhSigma3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhRealConjugate, rhSigma3, rhDiagonal, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Matrix.map_apply, Fin.sum_univ_two]

@[simp] theorem rhRealConjugate_zero : rhRealConjugate 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhRealConjugate]

@[simp] theorem rhRealConjugate_one : rhRealConjugate 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhRealConjugate]

@[simp] theorem rhRealConjugate_involutive (M : RHMatrix) :
    rhRealConjugate (rhRealConjugate M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhRealConjugate]

theorem rhRealConjugate_add (M N : RHMatrix) :
    rhRealConjugate (M + N) = rhRealConjugate M + rhRealConjugate N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhRealConjugate] <;> ring

theorem rhRealConjugate_sub (M N : RHMatrix) :
    rhRealConjugate (M - N) = rhRealConjugate M - rhRealConjugate N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhRealConjugate, map_sub] <;> ring

theorem rhRealConjugate_mul (M N : RHMatrix) :
    rhRealConjugate (M * N) = rhRealConjugate M * rhRealConjugate N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhRealConjugate, Matrix.mul_apply, Fin.sum_univ_two, map_mul, map_add] <;> ring

theorem rhRealConjugate_smul (c : ℂ) (M : RHMatrix) :
    rhRealConjugate (c • M) = conj c • rhRealConjugate M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhRealConjugate, map_mul, mul_neg]

theorem det_rhRealConjugate (M : RHMatrix) : (rhRealConjugate M).det = conj M.det := by
  simp [rhRealConjugate, Matrix.det_fin_two, map_sub, map_mul]

theorem norm_rhRealConjugate (M : RHMatrix) : ‖rhRealConjugate M‖ = ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1
  apply Finset.sup_congr rfl
  intro i hi
  fin_cases i <;> simp [rhRealConjugate, Fin.sum_univ_two]

private def rhSignedTransposeCLM : RHMatrix →L[ℂ] RHMatrix :=
  (rhEntryCLM 0 0).smulRight (Matrix.single 0 0 1) -
    (rhEntryCLM 1 0).smulRight (Matrix.single 0 1 1) -
    (rhEntryCLM 0 1).smulRight (Matrix.single 1 0 1) +
    (rhEntryCLM 1 1).smulRight (Matrix.single 1 1 1)

private theorem rhSignedTransposeCLM_conjTranspose (M : RHMatrix) :
    rhSignedTransposeCLM M.conjTranspose = rhRealConjugate M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhSignedTransposeCLM, rhRealConjugate, rhEntryCLM]

theorem continuous_rhRealConjugate : Continuous rhRealConjugate := by
  have h := rhSignedTransposeCLM.continuous.comp continuous_rhConjTranspose
  simpa only [Function.comp_def, rhSignedTransposeCLM_conjTranspose, starRingEnd_apply] using h

theorem analyticAt_rhRealReflection {A : ℂ → RHMatrix} {z : ℂ}
    (hA : AnalyticAt ℂ A (conj z)) :
    AnalyticAt ℂ (fun w => rhRealConjugate (A (conj w))) z := by
  have h := (rhSignedTransposeCLM.analyticAt _).comp (analyticAt_rhReflection hA)
  simpa only [Function.comp_def, rhSignedTransposeCLM_conjTranspose, starRingEnd_apply] using h

/-- Reflection exchanges the two non-real rays and fixes the negative real ray. -/
def rhRealRayFlip (j : Fin 3) : Fin 3 := j.rev

@[simp] theorem rhRealRayFlip_involutive (j : Fin 3) : rhRealRayFlip (rhRealRayFlip j) = j :=
  Fin.rev_rev j

theorem conj_rhPhase (a : ℝ) : conj (rhPhase a) = rhPhase (-a) := by
  rw [rhPhase, rhPhase, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem conj_rhRayDir (j : Fin 3) : conj (rhRayDir j) = rhRayDir (rhRealRayFlip j) := by
  fin_cases j
  · simp only [rhRayDir, rhRayAngle, rhRealRayFlip, Fin.rev, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  · norm_num [rhRayDir, rhRayAngle, rhRealRayFlip, Fin.rev, Complex.exp_pi_mul_I]
  · simp only [rhRayDir, rhRayAngle, rhRealRayFlip, Fin.rev, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring

theorem mem_rhRay_conj (j : Fin 3) (z : ℂ) :
    conj z ∈ rhRay (rhRealRayFlip j) ↔ z ∈ rhRay j := by
  constructor
  · rintro ⟨r, hr, he⟩
    refine ⟨r, hr, ?_⟩
    simpa only [map_mul, Complex.conj_ofReal, conj_rhRayDir, rhRealRayFlip_involutive,
      Complex.conj_conj] using congrArg (starRingEnd ℂ) he
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, by rw [map_mul, Complex.conj_ofReal, conj_rhRayDir]⟩

theorem mem_rhDomain_conj (z : ℂ) : conj z ∈ rhDomain ↔ z ∈ rhDomain := by
  have haux : ∀ z : ℂ, z ∈ rhDomain → conj z ∈ rhDomain := by
    intro z hz
    refine ⟨?_, ?_⟩
    · intro he
      apply hz.1
      simpa only [Complex.conj_conj, map_zero] using congrArg (starRingEnd ℂ) he
    intro j hj
    have he := (mem_rhRay_conj (rhRealRayFlip j) z).mp (by simpa only [rhRealRayFlip_involutive] using hj)
    exact hz.2 (rhRealRayFlip j) he
  exact ⟨fun h => by simpa only [Complex.conj_conj] using haux (conj z) h, haux z⟩

theorem mem_rhSide_conj (j : Fin 3) (ξ z : ℂ) (plus : Bool) :
    conj z ∈ rhSide (rhRealRayFlip j) (conj ξ) (!plus) ↔ z ∈ rhSide j ξ plus := by
  have hc : star (rhRayDir (rhRealRayFlip j)) * (conj z - conj ξ) =
      conj (star (rhRayDir j) * (z - ξ)) := by
    rw [← conj_rhRayDir j]
    simp only [map_mul, map_sub, starRingEnd_apply, star_star]
  simp only [rhSide, mem_inter_iff, mem_ofPred_eq, mem_rhDomain_conj, hc, Complex.conj_im]
  cases plus <;> simp

theorem rhTrace_realReflection {Ψ : ℂ → RHMatrix} {j : Fin 3} {ξ : ℂ} {plus : Bool}
    {V : RHMatrix} (h : rhTrace Ψ (rhRealRayFlip j) (conj ξ) (!plus) V) :
    rhTrace (fun z => rhRealConjugate (Ψ (conj z))) j ξ plus (rhRealConjugate V) := by
  have hc : Tendsto (fun z : ℂ => conj z) (𝓝[rhSide j ξ plus] ξ)
      (𝓝[rhSide (rhRealRayFlip j) (conj ξ) (!plus)] (conj ξ)) :=
    Complex.conjCLE.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun z hz => (mem_rhSide_conj j ξ z plus).mpr hz)
  exact continuous_rhRealConjugate.continuousAt.tendsto.comp (h.comp hc)

@[simp] theorem rhRealConjugate_diagonal (c d : ℂ) :
    rhRealConjugate (rhDiagonal c d) = rhDiagonal (conj c) (conj d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhRealConjugate, rhDiagonal]

@[simp] theorem rhRealConjugate_upper (c : ℂ) :
    rhRealConjugate (rhUpper c) = rhUpper (-conj c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhRealConjugate, rhUpper]

@[simp] theorem rhRealConjugate_lower (c : ℂ) :
    rhRealConjugate (rhLower c) = rhLower (-conj c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhRealConjugate, rhLower]

theorem rhRealConjugate_jump_mul (a : ℝ) (j : Fin 3) :
    rhRealConjugate (rhJump a (rhRealRayFlip j)) * rhJump a j = 1 := by
  fin_cases j <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rhJump, rhRealRayFlip, Fin.rev, rhRealConjugate, rhLower, conj_rhPhase,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem conj_rhOriginCauchy (a x : ℝ) (z : ℂ) :
    conj (rhOriginCauchy a x (conj z)) = -rhOriginCauchy a x z := by
  have hi : conj (∫ u : ℝ in Iio 0,
      ((Real.rpow (-u) a * Real.exp (u + 2 * x / u) : ℝ) : ℂ) / ((u : ℂ) - conj z)) =
      ∫ u : ℝ in Iio 0,
        ((Real.rpow (-u) a * Real.exp (u + 2 * x / u) : ℝ) : ℂ) / ((u : ℂ) - z) := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by simp only [map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_conj]
  unfold rhOriginCauchy
  rw [map_mul, hi, map_div₀, ← Complex.exp_conj]
  simp only [map_neg, Complex.conj_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private theorem conj_cpow_real_reflected {z : ℂ} (hz : z ∈ Complex.slitPlane) (r : ℝ) :
    conj ((conj z) ^ (r : ℂ)) = z ^ (r : ℂ) := by
  simpa only [Complex.conj_ofReal] using
    (Complex.cpow_conj z (r : ℂ) (Complex.slitPlane_arg_ne_pi hz)).symm

theorem rhRealConjugate_sectorFactor {z : ℂ} (hz : z ∈ Complex.slitPlane) (a : ℝ) :
    rhRealConjugate (rhSectorFactor a (conj z)) = rhSectorFactor a z := by
  have harg : (conj z).arg = -z.arg := by
    rw [Complex.arg_conj, ite_eq_right (Complex.slitPlane_arg_ne_pi hz)]
  unfold rhSectorFactor
  rw [harg]
  by_cases hu : 2 * Real.pi / 3 < z.arg
  · have hnu : ¬ 2 * Real.pi / 3 < -z.arg := by linarith [Real.pi_pos]
    have hl : -z.arg < -2 * Real.pi / 3 := by linarith
    simp only [ite_eq_right hnu, ite_eq_left hl, ite_eq_left hu, rhRealConjugate_lower,
      conj_rhPhase, neg_neg]
  · by_cases hl : z.arg < -2 * Real.pi / 3
    · have hu' : 2 * Real.pi / 3 < -z.arg := by linarith
      simp only [ite_eq_left hu', ite_eq_right hu, ite_eq_left hl, rhRealConjugate_lower,
        map_neg, conj_rhPhase, neg_neg]
    · have hnu : ¬ 2 * Real.pi / 3 < -z.arg := by linarith
      have hnl : ¬ -z.arg < -2 * Real.pi / 3 := by linarith
      simp only [ite_eq_right hnu, ite_eq_right hnl, ite_eq_right hu, ite_eq_right hl, rhRealConjugate_one]

theorem rhRealConjugate_originFactor {z : ℂ} (hz : z ∈ Complex.slitPlane) (a x : ℝ) :
    rhRealConjugate (rhOriginFactor a x (conj z)) = rhOriginFactor a x z := by
  have ha2 : (a : ℂ) / 2 = ((a / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hma2 : -(a : ℂ) / 2 = ((-a / 2 : ℝ) : ℂ) := by push_cast; rfl
  unfold rhOriginFactor
  simp only [rhRealConjugate_mul, rhRealConjugate_upper, rhRealConjugate_diagonal,
    rhRealConjugate_sectorFactor hz, conj_rhOriginCauchy, neg_neg, ha2, hma2,
    ← Complex.exp_conj, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_conj,
    conj_cpow_real_reflected hz]

theorem rhRealConjugate_infinityNormalizer {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    rhRealConjugate (rhInfinityNormalizer (conj z)) = rhInfinityNormalizer z := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hquarter : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  have hmquarter : (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) := by norm_num
  have hB : rhRealConjugate ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![1, -Complex.I; -Complex.I, 1]) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![1, -Complex.I; -Complex.I, 1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhRealConjugate]
  unfold rhInfinityNormalizer
  rw [rhRealConjugate_mul, rhRealConjugate_mul, hB]
  simp only [rhRealConjugate_diagonal, hhalf, hquarter, hmquarter,
    ← Complex.exp_conj, map_neg, conj_cpow_real_reflected hz]

/-- Reflection of a model matrix-valued function across the real axis. -/
def rhRealReflection (Ψ : ℂ → RHMatrix) (z : ℂ) : RHMatrix := rhRealConjugate (Ψ (conj z))

/-- Signed complex reflection preserves every field of the actual model RHP. -/
theorem ModelRH.real_reflection {a x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (h : ModelRH a x Ψ C) : ModelRH a x (rhRealReflection Ψ) (rhRealConjugate C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact analyticAt_rhRealReflection (h.analytic (conj z) ((mem_rhDomain_conj z).mpr hz))
  · intro z hz
    have hzc : conj z ∉ rhDomain := fun he => hz ((mem_rhDomain_conj z).mp he)
    rw [rhRealReflection, h.extension _ hzc, rhRealConjugate_zero]
  · intro j ξ hξ
    obtain ⟨m, p, hm, hp, hjump⟩ := h.jumps (rhRealRayFlip j) (conj ξ) ((mem_rhRay_conj j ξ).mpr hξ)
    refine ⟨rhRealConjugate p, rhRealConjugate m,
      rhTrace_realReflection (plus := false) hp, rhTrace_realReflection (plus := true) hm, ?_⟩
    rw [hjump, rhRealConjugate_mul, Matrix.mul_assoc, rhRealConjugate_jump_mul, Matrix.mul_one]
  · obtain ⟨R, B, hR, hB, hBound⟩ := h.infinity
    refine ⟨R, B, hR, hB, fun z hz hzR => ?_⟩
    have heq : rhRealReflection Ψ z * rhInfinityNormalizer z - 1 - z⁻¹ • rhRealConjugate C =
        rhRealConjugate (Ψ (conj z) * rhInfinityNormalizer (conj z) - 1 - (conj z)⁻¹ • C) := by
      rw [rhRealConjugate_sub, rhRealConjugate_sub, rhRealConjugate_mul, rhRealConjugate_one,
        rhRealConjugate_smul, rhRealConjugate_infinityNormalizer (slit_of_mem_rhDomain hz)]
      simp only [map_inv₀, Complex.conj_conj, rhRealReflection]
    rw [heq, norm_rhRealConjugate]
    simpa only [Complex.norm_conj] using hBound (conj z) ((mem_rhDomain_conj z).mpr hz)
      (by simpa only [Complex.norm_conj] using hzR)
  · obtain ⟨δ, A, hδ, hA, hdet, hfactor⟩ := h.origin
    refine ⟨δ, rhRealReflection A, hδ, ?_, ?_, ?_⟩
    · intro z hz
      apply analyticAt_rhRealReflection
      apply hA
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hz
    · intro z hz
      rw [rhRealReflection, det_rhRealConjugate, hdet]
      · simp
      · simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hz
    · intro z hz
      rw [rhRealReflection, hfactor (conj z) ⟨(mem_rhDomain_conj z).mpr hz.1,
        by simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hz.2⟩,
        rhRealConjugate_mul, rhRealConjugate_originFactor (slit_of_mem_rhDomain hz.1)]
      rfl

/-- The actual model function equals its real reflection. -/
theorem ModelRH.real_symmetry {a x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (h : ModelRH a x Ψ C) : rhRealReflection Ψ = Ψ :=
  h.real_reflection.function_unique h

/-- The first coefficient is fixed by signed entrywise conjugation. -/
theorem ModelRH.coefficient_real_symmetry {a x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (h : ModelRH a x Ψ C) : rhRealConjugate C = C :=
  h.real_reflection.coefficient_unique h

/-- The upper off-diagonal coefficient is purely imaginary for any actual model. -/
theorem ModelRH.coefficient_upper_re_zero {a x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (h : ModelRH a x Ψ C) : (C 0 1).re = 0 := by
  have he := congrArg (fun M : RHMatrix => (M 0 1).re) h.coefficient_real_symmetry
  simp only [rhRealConjugate, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.neg_re, Complex.conj_re] at he
  linarith

theorem ModelRH.rhModelV_im_zero {a x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (h : ModelRH a x Ψ C) : (rhModelV C).im = 0 := by
  simp only [rhModelV, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, h.coefficient_upper_re_zero]

/-- The real value of the exact coefficient formula (10). -/
def rhModelSigmaValue (a x : ℝ) (C : RHMatrix) : ℝ :=
  -(rhModelV C).re / 2 + (1 - 4 * a ^ 2) / 16 - x

/-- Equation (10) holds as a complex equality, including its zero imaginary part. -/
theorem ModelRH.sigmaValue_eq {a x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (h : ModelRH a x Ψ C) :
    (rhModelSigmaValue a x C : ℂ) =
      -(Complex.I / 2) * C 0 1 + (1 - 4 * (a : ℂ) ^ 2) / 16 - x := by
  have hv : ((rhModelV C).re : ℂ) = rhModelV C := by
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im, h.rhModelV_im_zero]
  unfold rhModelSigmaValue
  push_cast
  rw [hv, rhModelV]
  ring

/-- Any family of actual model coefficients supplies the real coefficient formula required
by `IsModelSigma`. Global existence is supplied separately. -/
theorem isModelSigma_of_modelCoefficients {a : ℝ} {C : ℝ → RHMatrix}
    (hC : ∀ x > (0 : ℝ), ∃ Ψ : ℂ → RHMatrix, ModelRH a x Ψ (C x)) :
    IsModelSigma a (fun x => rhModelSigmaValue a x (C x)) := by
  intro x hx
  obtain ⟨Ψ, hΨ⟩ := hC x hx
  exact ⟨Ψ, C x, hΨ, hΨ.sigmaValue_eq⟩

end PainleveOrthogonalSymplectic
