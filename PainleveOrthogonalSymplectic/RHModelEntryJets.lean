module

public import PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient
public import PainleveOrthogonalSymplectic.RHModelAtInfinityZero
public import PainleveOrthogonalSymplectic.RHLaxAlgebra
import Mathlib.Tactic

/-! Actual scalar entries of the first model coefficient and their positive-time jets.
No division by a Painlevé derivative is needed for the upper bounds. The time-Lax
residue remains an explicit premise in the division-free algebraic identity. -/

open Filter Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The diagonal scalar in the first coefficient matrix (90). -/
def rhModelQ (C : RHMatrix) : ℂ := C 0 0

/-- The lower off-diagonal scalar in the first coefficient matrix (90). -/
def rhModelT (C : RHMatrix) : ℂ := -Complex.I * C 1 0

def rhModelQCLM : RHMatrix →L[ℂ] ℂ := rhEntryCLM 0 0
def rhModelVCLM : RHMatrix →L[ℂ] ℂ := Complex.I • rhEntryCLM 0 1
def rhModelTCLM : RHMatrix →L[ℂ] ℂ := (-Complex.I) • rhEntryCLM 1 0

@[simp] theorem rhModelQCLM_apply (C : RHMatrix) : rhModelQCLM C = rhModelQ C := rfl
@[simp] theorem rhModelVCLM_apply (C : RHMatrix) : rhModelVCLM C = rhModelV C := rfl
@[simp] theorem rhModelTCLM_apply (C : RHMatrix) : rhModelTCLM C = rhModelT C := rfl

private theorem model_positiveNat_tendsto :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) atTop
      (cocompact ℂ ⊓ 𝓟 rhDomain) := by
  apply Filter.tendsto_inf.mpr
  constructor
  · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  · apply Filter.tendsto_principal.mpr
    exact Eventually.of_forall fun n => rhDomain_pos_real (by positivity)

private theorem det_one_scaled_trace (P : RHMatrix) (z : ℂ) (_hz : z ≠ 0)
    (hP : P.det = 1) :
    let B := z • (P - 1)
    B 0 0 + B 1 1 + z⁻¹ * B.det = 0 := by
  dsimp only
  simp only [Matrix.det_fin_two, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  have hd := hP
  rw [Matrix.det_fin_two] at hd
  field_simp
  linear_combination z * hd

/-- The actual first model coefficient is traceless. This follows from determinant one and
the normalized infinity expansion, with no Lax identity or entry parametrization premise. -/
theorem ModelRH.coefficient_diagonal_sum_zero {a x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (h : ModelRH a x Ψ C) : C 0 0 + C 1 1 = 0 := by
  let z (n : ℕ) : ℂ := ((n + 1 : ℕ) : ℂ)
  let P (n : ℕ) : RHMatrix := Ψ (z n) * rhInfinityNormalizer (z n)
  let B (n : ℕ) : RHMatrix := z n • (P n - 1)
  have hB : Tendsto B atTop (𝓝 C) := h.coefficient_tendsto.comp model_positiveNat_tendsto
  have hentry (i j : Fin 2) : Tendsto (fun n => B n i j) atTop (𝓝 (C i j)) :=
    (rhEntryCLM i j).continuous.continuousAt.tendsto.comp hB
  have hdet : Tendsto (fun n => (B n).det) atTop (𝓝 C.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hB
  have hzinv : Tendsto (fun n => (z n)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [z, Pi.inv_apply, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero] using
      ht.inv_tendsto_atTop.ofReal
  have hzero (n : ℕ) : B n 0 0 + B n 1 1 + (z n)⁻¹ * (B n).det = 0 := by
    have hz : z n ≠ 0 := by dsimp [z]; exact_mod_cast (by omega : n + 1 ≠ 0)
    have hdom : z n ∈ rhDomain := rhDomain_pos_real (by positivity)
    have hP : (P n).det = 1 := by
      change (Ψ (z n) * rhInfinityNormalizer (z n)).det = 1
      rw [Matrix.det_mul, h.det_eq_one hdom, det_rhInfinityNormalizer hz, one_mul]
    exact det_one_scaled_trace (P n) (z n) hz hP
  have hlim := ((hentry 0 0).add (hentry 1 1)).add (hzinv.mul hdet)
  simp only [zero_mul, add_zero] at hlim
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun n => (hzero n).symm))

/-- Exact entry form (90) of an actual model coefficient. -/
theorem ModelRH.coefficient_eq_entries {a x : ℝ} {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (h : ModelRH a x Ψ C) :
    C = !![rhModelQ C, -Complex.I * rhModelV C;
      Complex.I * rhModelT C, -rhModelQ C] := by
  have hdiag := h.coefficient_diagonal_sum_zero
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · simp [rhModelV, ← mul_assoc]
  · simp [rhModelT, ← mul_assoc]
  · dsimp [rhModelQ]
    linear_combination hdiag

private theorem iteratedDeriv_entryCLM (L : RHMatrix →L[ℂ] ℂ)
    {C : ℝ → RHMatrix} {x : ℝ} {k : ℕ} (hC : ContDiffAt ℝ k C x) :
    iteratedDeriv k (fun y => L (C y)) x = L (iteratedDeriv k C x) := by
  let K := L.restrictScalars ℝ
  change iteratedDeriv k (K ∘ C) x = K (iteratedDeriv k C x)
  simp only [iteratedDeriv_eq_iteratedFDeriv, K.iteratedFDeriv_comp_left hC le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

theorem iteratedDeriv_rhModelQ {C : ℝ → RHMatrix} {x : ℝ} {k : ℕ}
    (hC : ContDiffAt ℝ k C x) :
    iteratedDeriv k (fun y => rhModelQ (C y)) x = rhModelQ (iteratedDeriv k C x) :=
  iteratedDeriv_entryCLM rhModelQCLM hC

theorem iteratedDeriv_rhModelV {C : ℝ → RHMatrix} {x : ℝ} {k : ℕ}
    (hC : ContDiffAt ℝ k C x) :
    iteratedDeriv k (fun y => rhModelV (C y)) x = rhModelV (iteratedDeriv k C x) :=
  iteratedDeriv_entryCLM rhModelVCLM hC

theorem iteratedDeriv_rhModelT {C : ℝ → RHMatrix} {x : ℝ} {k : ℕ}
    (hC : ContDiffAt ℝ k C x) :
    iteratedDeriv k (fun y => rhModelT (C y)) x = rhModelT (iteratedDeriv k C x) :=
  iteratedDeriv_entryCLM rhModelTCLM hC

theorem norm_rhModelQ_le (C : RHMatrix) : ‖rhModelQ C‖ ≤ ‖C‖ := norm_rhEntry_le C 0 0

theorem norm_rhModelV_le (C : RHMatrix) : ‖rhModelV C‖ ≤ ‖C‖ := by
  rw [rhModelV, norm_mul, Complex.norm_I, one_mul]
  exact norm_rhEntry_le C 0 1

theorem norm_rhModelT_le (C : RHMatrix) : ‖rhModelT C‖ ≤ ‖C‖ := by
  rw [rhModelT, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact norm_rhEntry_le C 1 0

/-- The lower entry has exactly the initial value specified in (77). -/
theorem rhModelT_besselZeroFirstCoefficient (a : ℝ) :
    rhModelT (besselZeroFirstCoefficient a) =
      ((((4 * a ^ 2 - 1) * (4 * a ^ 2 - 9) * (4 * a ^ 2 - 13)) / 1536 : ℝ) : ℂ) := by
  simp only [rhModelT, besselZeroFirstCoefficient, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  push_cast
  calc
    _ = ((4 * (a : ℂ) ^ 2 - 1) * (4 * (a : ℂ) ^ 2 - 9) *
      (4 * (a : ℂ) ^ 2 - 13) / 1536) * (-(Complex.I * Complex.I)) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

theorem rhModelQ_besselZeroFirstCoefficient (a : ℝ) :
    rhModelQ (besselZeroFirstCoefficient a) =
      ((((4 * a ^ 2 - 1) * (4 * a ^ 2 - 9)) / 128 : ℝ) : ℂ) := by
  simp only [rhModelQ, besselZeroFirstCoefficient, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero]
  push_cast
  ring

theorem det_rhSigma3Conjugate (Q : RHMatrix) (hQ : Q.det = 1) :
    (rhSigma3Conjugate Q).det = -1 := by
  have hd : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hQ
  rw [rhSigma3Conjugate_entries, Matrix.det_fin_two]
  dsimp
  calc
    _ = -(Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) ^ 2 := by ring
    _ = -1 := by rw [hd]; norm_num

/-- Division-free form of (77), for the actual time-residue matrix. -/
theorem rhModelEntry_residue_product (Q : RHMatrix) (hQ : Q.det = 1) :
    rhModelV (rhSigma3Conjugate Q) * rhModelT (rhSigma3Conjugate Q) =
      1 - (rhModelQ (rhSigma3Conjugate Q)) ^ 2 := by
  have hd := det_rhSigma3Conjugate Q hQ
  rw [Matrix.det_fin_two, rhSigma3Conjugate_entries] at hd
  dsimp at hd
  rw [rhModelV, rhModelT, rhModelQ, rhSigma3Conjugate_entries]
  dsimp
  have hI := Complex.I_mul_I
  calc
    _ = -4 * Q 0 0 * Q 0 1 * Q 1 0 * Q 1 1 := by
      linear_combination 4 * Q 0 0 * Q 0 1 * Q 1 0 * Q 1 1 * hI
    _ = _ := by linear_combination -hd

/-- The scalar derivative identity needs only the explicitly identified Lax residue.
It makes no nonvanishing assumption on `v′`. -/
theorem rhModelEntry_derivative_product {C : ℝ → RHMatrix} {D Q : RHMatrix} {x : ℝ}
    (hC : HasDerivAt C D x) (hQ : Q.det = 1) (hResidue : D = rhSigma3Conjugate Q) :
    deriv (fun y => rhModelV (C y)) x * deriv (fun y => rhModelT (C y)) x =
      1 - (deriv (fun y => rhModelQ (C y)) x) ^ 2 := by
  have hV := (rhModelVCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hC
  have hT := (rhModelTCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hC
  have hq := (rhModelQCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hC
  change HasDerivAt (fun y => rhModelV (C y)) (rhModelV D) x at hV
  change HasDerivAt (fun y => rhModelT (C y)) (rhModelT D) x at hT
  change HasDerivAt (fun y => rhModelQ (C y)) (rhModelQ D) x at hq
  rw [hV.deriv, hT.deriv, hq.deriv, hResidue]
  exact rhModelEntry_residue_product Q hQ

/-- All three scalar jets are bounded by the corresponding full matrix jet. -/
theorem norm_iteratedDeriv_rhModelEntries_le {C : ℝ → RHMatrix} {x : ℝ} {k : ℕ}
    (hC : ContDiffAt ℝ k C x) :
    ‖iteratedDeriv k (fun y => rhModelQ (C y)) x‖ +
      ‖iteratedDeriv k (fun y => rhModelV (C y)) x‖ +
      ‖iteratedDeriv k (fun y => rhModelT (C y)) x‖ ≤ 3 * ‖iteratedDeriv k C x‖ := by
  rw [iteratedDeriv_rhModelQ hC, iteratedDeriv_rhModelV hC, iteratedDeriv_rhModelT hC]
  linarith [norm_rhModelQ_le (iteratedDeriv k C x), norm_rhModelV_le (iteratedDeriv k C x),
    norm_rhModelT_le (iteratedDeriv k C x)]

/-- The exact small-time model supplies the upper bounds (78), (79), and (111) for its
literal matrix entries, throughout `a > -1`, including `-1 < a ≤ 0`. No lower bound for
`v′` or differentiated value asymptotic is needed for these upper estimates. -/
theorem exists_smallTimeModel_entry_higher_derivatives {a : ℝ} (ha : -1 < a) :
    ∃ (C : ℝ → RHMatrix) (ε : ℝ), 0 < ε ∧
      ContDiffOn ℝ ∞ C (Ioo (0 : ℝ) ε) ∧
      (∀ x ∈ Ioo (0 : ℝ) ε, ∃ Ψ : ℂ → RHMatrix, ModelRH a x Ψ (C x)) ∧
      (∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) ε,
        ‖iteratedDeriv k (fun y => rhModelQ (C y)) x‖ +
          ‖iteratedDeriv k (fun y => rhModelV (C y)) x‖ +
          ‖iteratedDeriv k (fun y => rhModelT (C y)) x‖ ≤ K * rho a k x) ∧
      (∀ m : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) ε,
        ‖iteratedDeriv m (deriv (fun y => rhModelT (C y))) x‖ ≤ K * rho a (m + 1) x) ∧
      Tendsto (fun x => rhModelT (C x)) (𝓝[>] (0 : ℝ))
        (𝓝 (((((4 * a ^ 2 - 1) * (4 * a ^ 2 - 9) * (4 * a ^ 2 - 13)) / 1536 : ℝ) : ℂ))) := by
  obtain ⟨C, ε, hε, hSmooth, hModel, hBounds⟩ :=
    exists_smallTimeModel_coefficient_higher_derivatives ha
  have hC (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) ε) : ContDiffAt ℝ ∞ C x :=
    hSmooth.contDiffAt (isOpen_Ioo.mem_nhds hx)
  refine ⟨C, ε, hε, hSmooth, hModel, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨K, hKpos, hK⟩ := hBounds k
    refine ⟨3 * K, by positivity, fun x hx => ?_⟩
    exact (norm_iteratedDeriv_rhModelEntries_le ((hC x hx).of_le (by simp))).trans
      ((mul_le_mul_of_nonneg_left (hK x hx) (by norm_num)).trans_eq (by ring))
  · intro m
    obtain ⟨K, hKpos, hK⟩ := hBounds (m + 1)
    refine ⟨K, hKpos, fun x hx => ?_⟩
    rw [← iteratedDeriv_succ', iteratedDeriv_rhModelT ((hC x hx).of_le (by simp))]
    exact (norm_rhModelT_le _).trans (hK x hx)
  · have hModel' : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Ψ, ModelRH a x Ψ (C x) :=
      eventually_of_mem (Ioo_mem_nhdsGT hε) (fun x hx => hModel x hx)
    have ht := rhModelTCLM.continuous.continuousAt.tendsto.comp
      (tendsto_modelRH_coefficient_besselZero ha hModel')
    simpa only [Function.comp_def, rhModelTCLM_apply, rhModelT_besselZeroFirstCoefficient] using ht

end PainleveOrthogonalSymplectic
