module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic

/-! Literal partition-shifted Hankel algebra for arXiv:2407.19233v3,
Definitions 4.5–4.6 and Lemmas 4.8–4.9 (source lines 1105–1180).
Column `j` uses the padded part numbered `N-j` from the right. An oversized
partition has determinant zero by explicit convention, including rank zero. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace ExchangeableArrays

/-- Positive, weakly decreasing parts of an integer partition. -/
structure HankelPartition where
  parts : List ℕ
  decreasing : parts.Pairwise (· ≥ ·)
  positive : ∀ a ∈ parts, 0 < a

def emptyHankelPartition : HankelPartition := ⟨[], by simp, by simp⟩

def HankelPartition.length (lam : HankelPartition) : ℕ := lam.parts.length

/-- Parts are padded by zero beyond the length of the partition. -/
def HankelPartition.part (lam : HankelPartition) (i : ℕ) : ℕ := lam.parts[i]?.getD 0

/-- The paper's `i+j+lam_(N-j)` with zero-based row and column indices. -/
def shiftedHankelIndex (N : ℕ) (lam : HankelPartition) (i j : Fin N) : ℕ :=
  i.val + j.val + lam.part (N - 1 - j.val)

/-- Adding `h` to every padded part implements the translation `S_h lam`. -/
def shiftedHankelMatrix {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) (lam : HankelPartition) (h : ℕ) : Matrix (Fin N) (Fin N) R :=
  if lam.length ≤ N then Matrix.of (fun i j => ψ (shiftedHankelIndex N lam i j + h)) else 0

def weightedShiftedHankelMatrix {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) (lam : HankelPartition) (h : ℕ) : Matrix (Fin N) (Fin N) R :=
  if lam.length ≤ N then Matrix.of (fun i j =>
    ((shiftedHankelIndex N lam i j + h : ℕ) : R) * ψ (shiftedHankelIndex N lam i j + h)) else 0

/-- The explicit cutoff preserves the partition-length convention at rank zero. -/
def shiftedHankelDet {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) (lam : HankelPartition) : R :=
  if lam.length ≤ N then (shiftedHankelMatrix ψ N lam 0).det else 0

/-- The unweighted trace-adjugate operator of Definition 4.5. -/
def shiftedHankelTrace {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) (lam : HankelPartition) (h : ℕ) : R :=
  ((shiftedHankelMatrix ψ N lam 0).adjugate * shiftedHankelMatrix ψ N lam h).trace

/-- The weighted trace-adjugate operator, with an unweighted base adjugate. -/
def weightedShiftedHankelTrace {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) (lam : HankelPartition) (h : ℕ) : R :=
  ((shiftedHankelMatrix ψ N lam 0).adjugate * weightedShiftedHankelMatrix ψ N lam h).trace

@[simp] theorem shiftedHankelDet_eq_zero_of_length_lt {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (hlam : N < lam.length) :
    shiftedHankelDet ψ N lam = 0 := by
  simp only [shiftedHankelDet, ite_eq_right (not_le.mpr hlam)]

@[simp] theorem shiftedHankelTrace_eq_zero_of_length_lt {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) (hlam : N < lam.length) :
    shiftedHankelTrace ψ N lam h = 0 := by
  simp [shiftedHankelTrace, shiftedHankelMatrix, not_le.mpr hlam]

@[simp] theorem weightedShiftedHankelTrace_eq_zero_of_length_lt {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) (hlam : N < lam.length) :
    weightedShiftedHankelTrace ψ N lam h = 0 := by
  simp [weightedShiftedHankelTrace, shiftedHankelMatrix, weightedShiftedHankelMatrix, not_le.mpr hlam]

@[simp] theorem shiftedHankelDet_zero_empty {R : Type*} [CommRing R] (ψ : ℕ → R) :
    shiftedHankelDet ψ 0 emptyHankelPartition = 1 := by
  simp [shiftedHankelDet, HankelPartition.length, emptyHankelPartition]

@[simp] theorem shiftedHankelTrace_rank_zero {R : Type*} [CommRing R]
    (ψ : ℕ → R) (lam : HankelPartition) (h : ℕ) : shiftedHankelTrace ψ 0 lam h = 0 := by
  simp [shiftedHankelTrace, Matrix.trace]

@[simp] theorem weightedShiftedHankelTrace_rank_zero {R : Type*} [CommRing R]
    (ψ : ℕ → R) (lam : HankelPartition) (h : ℕ) : weightedShiftedHankelTrace ψ 0 lam h = 0 := by
  simp [weightedShiftedHankelTrace, Matrix.trace]

/-- Trace-adjugate pairing is the sum of determinants with one column replaced. -/
theorem trace_adjugate_mul_eq_sum_det_updateCol {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (A B : Matrix n n R) :
    (A.adjugate * B).trace = ∑ j, (A.updateCol j (fun i => B i j)).det := by
  apply Finset.sum_congr rfl
  intro j _
  exact (congrFun (Matrix.cramer_eq_adjugate_mulVec A (fun i => B i j)) j).symm

theorem shiftedHankelTrace_eq_sum_columns {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    shiftedHankelTrace ψ N lam h =
      ∑ j, ((shiftedHankelMatrix ψ N lam 0).updateCol j
        (fun i => shiftedHankelMatrix ψ N lam h i j)).det :=
  trace_adjugate_mul_eq_sum_det_updateCol _ _

theorem weightedShiftedHankelTrace_eq_sum_columns {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    weightedShiftedHankelTrace ψ N lam h =
      ∑ j, ((shiftedHankelMatrix ψ N lam 0).updateCol j
        (fun i => weightedShiftedHankelMatrix ψ N lam h i j)).det :=
  trace_adjugate_mul_eq_sum_det_updateCol _ _

/-- The linear functional used to lift all scalar entry recurrences. -/
def adjugateTraceLinearMap {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) : Matrix n n R →ₗ[R] R where
  toFun B := (A.adjugate * B).trace
  map_add' B C := by simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c B := by simp [Matrix.trace_smul, smul_eq_mul]

@[simp] theorem adjugateTraceLinearMap_apply {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) : adjugateTraceLinearMap A B = (A.adjugate * B).trace := rfl

/-- Determinant differentiation from literal entry jets, including empty matrices. -/
theorem hasDerivAt_matrix_det_of_entry_jets {𝕜 n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [Fintype n] [DecidableEq n]
    (A : 𝕜 → Matrix n n ℂ) (B : Matrix n n ℂ) (t : 𝕜)
    (hA : ∀ i j, HasDerivAt (fun u => A u i j) (B i j) t) :
    HasDerivAt (fun u => (A u).det) ((A t).adjugate * B).trace t := by
  have hprod (σ : Equiv.Perm n) := HasDerivAt.fun_finsetProd
    (fun i (_ : i ∈ (Finset.univ : Finset n)) => hA (σ i) i)
  have h := HasDerivAt.fun_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm n))) =>
    (hprod σ).const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ)))
  have hder : (∑ σ : Equiv.Perm n, (((Equiv.Perm.sign σ : ℤ) : ℂ)) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, A t (σ j) j) * B (σ i) i) =
      ((A t).adjugate * B).trace := by
    rw [trace_adjugate_mul_eq_sum_det_updateCol]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    have hp : (∏ j, (A t).updateCol i (fun k => B k i) (σ j) j) =
        (∏ j ∈ Finset.univ.erase i, A t (σ j) j) * B (σ i) i := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Matrix.updateCol_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [Matrix.updateCol_apply, ite_eq_right (Finset.mem_erase.mp hj).1]
    rw [hp]
  simpa only [smul_eq_mul, ← hder, Matrix.det_apply'] using h


/-- Jacobi's self-pairing identity has the rank as its exact coefficient. -/
theorem trace_adjugate_mul_self {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) : (A.adjugate * A).trace = (Fintype.card n : R) * A.det := by
  rw [Matrix.adjugate_mul, Matrix.trace_smul, Matrix.trace_one]
  simp only [smul_eq_mul, mul_comm]

theorem shiftedHankelTrace_zero {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) (lam : HankelPartition) :
    shiftedHankelTrace ψ N lam 0 = (N : R) * shiftedHankelDet ψ N lam := by
  by_cases hlam : lam.length ≤ N
  · rw [shiftedHankelTrace, trace_adjugate_mul_self]
    simp only [Fintype.card_fin, shiftedHankelDet, ite_eq_left hlam]
  · simp [shiftedHankelTrace, shiftedHankelMatrix, shiftedHankelDet, hlam]

/-- Entrywise jets lift to a derivative of the literal shifted determinant. -/
theorem hasDerivAt_shiftedHankelDet_of_entry_jets {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (ψ : 𝕜 → ℕ → ℂ) (χ : ℕ → ℂ)
    (N : ℕ) (lam : HankelPartition) (t : 𝕜)
    (hψ : ∀ γ, HasDerivAt (fun u => ψ u γ) (χ γ) t) :
    HasDerivAt (fun u => shiftedHankelDet (ψ u) N lam)
      (((shiftedHankelMatrix (ψ t) N lam 0).adjugate) * shiftedHankelMatrix χ N lam 0).trace t := by
  by_cases hlam : lam.length ≤ N
  · have hentry (i j : Fin N) :
        HasDerivAt (fun u => shiftedHankelMatrix (ψ u) N lam 0 i j)
          (shiftedHankelMatrix χ N lam 0 i j) t := by
      simpa [shiftedHankelMatrix, hlam] using
        hψ (shiftedHankelIndex N lam i j)
    have h := hasDerivAt_matrix_det_of_entry_jets (fun u => shiftedHankelMatrix (ψ u) N lam 0)
      (shiftedHankelMatrix χ N lam 0) t hentry
    simpa only [shiftedHankelDet, ite_eq_left hlam] using h
  · simpa [shiftedHankelDet, shiftedHankelMatrix, hlam] using hasDerivAt_const t (0 : ℂ)

/-- Lemma 4.9's higher-time derivative identity, for arbitrary entry jets. -/
theorem hasDerivAt_shiftedHankelDet_of_shift_jets {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (ψ : 𝕜 → ℕ → ℂ) (N : ℕ) (lam : HankelPartition) (q : ℕ) (t : 𝕜)
    (hψ : ∀ γ, HasDerivAt (fun u => ψ u γ) ((N : ℂ)⁻¹ * ψ t (γ+q)) t) :
    HasDerivAt (fun u => shiftedHankelDet (ψ u) N lam)
      ((N : ℂ)⁻¹ * shiftedHankelTrace (ψ t) N lam q) t := by
  have hm : shiftedHankelMatrix (fun γ => (N : ℂ)⁻¹ * ψ t (γ+q)) N lam 0 =
      (N : ℂ)⁻¹ • shiftedHankelMatrix (ψ t) N lam q := by
    unfold shiftedHankelMatrix
    split_ifs
    · rfl
    · simp
  have h := hasDerivAt_shiftedHankelDet_of_entry_jets ψ _ N lam t hψ
  rw [hm, Matrix.mul_smul, Matrix.trace_smul] at h
  simpa only [smul_eq_mul, shiftedHankelTrace] using h

/-- The first-time formula in Lemma 4.9, with its exact `N/2` coefficient.
The rank-zero case is included by the explicit cutoff and empty trace conventions. -/
theorem shiftedHankelTrace_one_eq_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (ψ : 𝕜 → ℕ → ℂ) (N : ℕ) (lam : HankelPartition) (t : 𝕜)
    (hψ : ∀ γ, HasDerivAt (fun u => ψ u γ)
      ((N : ℂ)⁻¹ * ψ t γ - (2 * (N : ℂ)⁻¹) * ψ t (γ+1)) t) :
    shiftedHankelTrace (ψ t) N lam 1 =
      -(N : ℂ) / 2 * deriv (fun u => shiftedHankelDet (ψ u) N lam) t +
        (N : ℂ) / 2 * shiftedHankelDet (ψ t) N lam := by
  by_cases hN : N = 0
  · subst N
    simp only [shiftedHankelTrace_rank_zero, Nat.cast_zero, neg_zero, zero_div, zero_mul, add_zero]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hm : shiftedHankelMatrix
      (fun γ => (N : ℂ)⁻¹ * ψ t γ - (2 * (N : ℂ)⁻¹) * ψ t (γ+1)) N lam 0 =
      (N : ℂ)⁻¹ • shiftedHankelMatrix (ψ t) N lam 0 -
        (2 * (N : ℂ)⁻¹) • shiftedHankelMatrix (ψ t) N lam 1 := by
    unfold shiftedHankelMatrix
    split_ifs
    · rfl
    · simp
  have h := hasDerivAt_shiftedHankelDet_of_entry_jets ψ _ N lam t hψ
  rw [hm, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul] at h
  have hv : deriv (fun u => shiftedHankelDet (ψ u) N lam) t =
      (N : ℂ)⁻¹ * ((N : ℂ) * shiftedHankelDet (ψ t) N lam) -
        (2 * (N : ℂ)⁻¹) * shiftedHankelTrace (ψ t) N lam 1 := by
    have hh := h.deriv
    change deriv (fun u => shiftedHankelDet (ψ u) N lam) t =
      (N : ℂ)⁻¹ * shiftedHankelTrace (ψ t) N lam 0 -
        (2 * (N : ℂ)⁻¹) * shiftedHankelTrace (ψ t) N lam 1 at hh
    rwa [shiftedHankelTrace_zero] at hh
  rw [hv]
  field_simp [hNc]
  ring


/-- The adjacent-time coefficient in equations (47) and (50). -/
def hankelTimeDifference (τ : ℕ → ℂ) (q : ℕ) : ℂ :=
  ((q-1 : ℕ) : ℂ) * τ (q-1) - (q : ℂ) * τ q

/-- Lemma 4.8: the literal scalar recurrence (47) lifts by the linearity of
the trace-adjugate pairing. Writing `q=r+2` avoids truncated subtraction in
its statement and covers every `q≥2`. -/
theorem shiftedHankelTrace_scalar_recurrence (ψ : ℕ → ℂ) (N k : ℕ)
    (lam : HankelPartition) (s : ℂ) (τ : ℕ → ℂ) (r : ℕ)
    (hT : τ 1 + τ 2 ≠ 0)
    (hrec : ∀ γ : ℕ, ψ (γ+2) =
      ((N : ℂ) * ((N : ℂ)+s-1-(γ : ℂ)) / (2*(τ 1+τ 2))) * ψ γ +
      (((N : ℂ)*(2-2*(N : ℂ)-2*s+(γ : ℂ)) / (2*(τ 1+τ 2))) +
        τ 1 / (τ 1+τ 2)) * ψ (γ+1) +
      (1 / (2*(τ 1+τ 2))) *
        ∑ q ∈ Finset.Icc 3 k, hankelTimeDifference τ q * ψ (γ+q) +
      ((k : ℂ)*τ k / (2*(τ 1+τ 2))) * ψ (γ+k+1)) :
    shiftedHankelTrace ψ N lam (r+2) =
      ((N : ℂ)*((N : ℂ)+s-1) / (2*(τ 1+τ 2))) * shiftedHankelTrace ψ N lam r -
      ((N : ℂ) / (2*(τ 1+τ 2))) * weightedShiftedHankelTrace ψ N lam r +
      ((N : ℂ)*(1-2*(N : ℂ)-2*s) / (2*(τ 1+τ 2))) * shiftedHankelTrace ψ N lam (r+1) +
      ((N : ℂ) / (2*(τ 1+τ 2))) * weightedShiftedHankelTrace ψ N lam (r+1) +
      (τ 1 / (τ 1+τ 2)) * shiftedHankelTrace ψ N lam (r+1) +
      ((k : ℂ)*τ k / (2*(τ 1+τ 2))) * shiftedHankelTrace ψ N lam (r+k+1) +
      (1 / (2*(τ 1+τ 2))) *
        ∑ q ∈ Finset.Icc 3 k, hankelTimeDifference τ q * shiftedHankelTrace ψ N lam (r+q) := by
  have hM : shiftedHankelMatrix ψ N lam (r+2) =
      ((N : ℂ)*((N : ℂ)+s-1) / (2*(τ 1+τ 2))) • shiftedHankelMatrix ψ N lam r -
      ((N : ℂ) / (2*(τ 1+τ 2))) • weightedShiftedHankelMatrix ψ N lam r +
      ((N : ℂ)*(1-2*(N : ℂ)-2*s) / (2*(τ 1+τ 2))) • shiftedHankelMatrix ψ N lam (r+1) +
      ((N : ℂ) / (2*(τ 1+τ 2))) • weightedShiftedHankelMatrix ψ N lam (r+1) +
      (τ 1 / (τ 1+τ 2)) • shiftedHankelMatrix ψ N lam (r+1) +
      ((k : ℂ)*τ k / (2*(τ 1+τ 2))) • shiftedHankelMatrix ψ N lam (r+k+1) +
      (1 / (2*(τ 1+τ 2))) •
        ∑ q ∈ Finset.Icc 3 k, hankelTimeDifference τ q • shiftedHankelMatrix ψ N lam (r+q) := by
    unfold shiftedHankelMatrix weightedShiftedHankelMatrix
    split_ifs
    · ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, smul_eq_mul]
      have h := hrec (shiftedHankelIndex N lam i j + r)
      simp only [Nat.add_assoc] at h ⊢
      rw [h]
      push_cast
      field_simp [hT]
      ring
    · simp
  have h := congrArg (adjugateTraceLinearMap (shiftedHankelMatrix ψ N lam 0)) hM
  simp only [map_add, map_sub, map_smul, map_sum, smul_eq_mul] at h
  simpa only [adjugateTraceLinearMap_apply, shiftedHankelTrace, weightedShiftedHankelTrace] using h

/-- For positive ranks the explicit cutoff agrees with the paper's determinant
of the zero matrix convention. -/
theorem shiftedHankelDet_eq_det_matrix_of_pos {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (hN : 0 < N) (lam : HankelPartition) :
    shiftedHankelDet ψ N lam = (shiftedHankelMatrix ψ N lam 0).det := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  by_cases hlam : lam.length ≤ N
  · simp only [shiftedHankelDet, ite_eq_left hlam]
  · simp [shiftedHankelDet, shiftedHankelMatrix, hlam]

/-- The hook partition `(n-q+1,1,...,1)` of Definition 4.6. -/
def hookHankelPartition (n q : ℕ) (_hq : 1 ≤ q) (_hqn : q ≤ n) : HankelPartition where
  parts := (n-q+1) :: List.replicate (q-1) 1
  decreasing := by
    apply List.pairwise_cons.mpr
    constructor
    · intro a ha
      have ha1 := (List.mem_replicate.mp ha).2
      omega
    · simp
  positive := by
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · omega
    · have ha1 := (List.mem_replicate.mp ha).2
      omega

@[simp] theorem hookHankelPartition_length (n q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n) :
    (hookHankelPartition n q hq hqn).length = q := by
  simp only [HankelPartition.length, hookHankelPartition, List.length_cons, List.length_replicate]
  omega

theorem hookHankelPartition_sum (n q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n) :
    (hookHankelPartition n q hq hqn).parts.sum = n := by
  simp only [hookHankelPartition, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one]
  omega

end ExchangeableArrays
