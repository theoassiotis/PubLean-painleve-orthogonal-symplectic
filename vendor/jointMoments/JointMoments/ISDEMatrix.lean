import JointMoments.ISDETrace
import JointMoments.MatrixCorners
import JointMoments.PearsonMoments
import ISDE.Intertwiners.HaarCornerDiagonals
import OrbitalBeta.Foundations.CoherentDiagonalExchangeability

/-! Proposition 2.11 and equation (15) of arXiv:2005.13961v2.
Finite unitary invariance, corner coherence, matrix trace transport, and
permutation invariance of the diagonal laws are kept as separate steps. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
open OV.MatrixModel OrbitalBetaRandomEntire OrbitalBetaRandomEntire.FiniteMatrix
open OrbitalBeta OrbitalBeta.Foundations ISDE.Approximation

namespace JointMoments

set_option backward.isDefEq.respectTransparency false

noncomputable section

-- The Haar-corner declarations use the inherited measurable space on
-- Hermitian matrices. Choose it explicitly alongside the diffusion imports.
local instance (priority := 2000) (N : ℕ) : MeasurableSpace (Hermitian N) :=
  Subtype.instMeasurableSpace

/-- The invariant Hermitian matrix law with the finite Hua–Pickrell spectrum. -/
def huaPickrellCorner (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    ProbabilityMeasure (Hermitian (n + 1)) :=
  ⟨ISDE.haarSpectralMixture n (ISDE.huaPickrellSignedRow (s : ℂ)
    (by rw [Complex.ofReal_re]; linarith) n).toMeasure, inferInstance⟩

theorem huaPickrellCorner_invariant (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    UnitarilyInvariant (huaPickrellCorner s hs n).toMeasure :=
  ISDE.haarSpectralMixture_invariant n _

private theorem huaPickrellTuple_coherent (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    let hsc : (-1 / 2 : ℝ) < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
    OV.Orbital.dixonAndersonKernel (n + 1) 1 (by norm_num) ∘ₘ
      ((ISDE.huaPickrellSignedRow (s : ℂ) hsc (n + 1)).toMeasure.map toTuple) =
      ((ISDE.huaPickrellSignedRow (s : ℂ) hsc n).toMeasure.map toTuple) := by
  dsimp only
  let hsc : (-1 / 2 : ℝ) < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  apply (rowEquiv (n + 1)).symm.measurableEmbedding.map_injective
  change Measure.map ofTuple _ = Measure.map ofTuple _
  rw [Measure.map_map (measurable_ofTuple _) (measurable_toTuple _),
    show ofTuple ∘ toTuple = id from funext (ofTuple_toTuple (N := n + 1)), Measure.map_id,
    ← ISDE.huaPickrellSignedRow_coherent (s : ℂ) hsc n]
  rw [Measure.map_bind (Kernel.aemeasurable _) (measurable_ofTuple _).aemeasurable]
  let K := OV.Orbital.dixonAndersonKernel (n + 1) 1 (by norm_num)
  have hmap_eq : (fun a => (K a).map (ofTuple (N := n + 1))) =
      ⇑(K.map (ofTuple (N := n + 1))) :=
    funext fun a => (Kernel.map_apply K (measurable_ofTuple _) a).symm
  have hmap : Measurable (fun a => (K a).map (ofTuple (N := n + 1))) :=
    hmap_eq ▸ (K.map (ofTuple (N := n + 1))).measurable
  rw [Measure.bind_map (measurable_toTuple _).aemeasurable hmap.aemeasurable]
  have hkernel (x : OrbitalBeta.Draft.Row (n + 2)) :
      (OV.Orbital.dixonAndersonKernel (n + 1) 1 (by norm_num) (toTuple x)).map ofTuple =
        dixonAnderson (.finite thetaOne) n x := by
    with_unfolding_all
      exact native_dixonAnderson_map_ofTuple thetaOne n (toTuple x)
  apply Measure.bind_congr_right
  exact ae_of_all _ hkernel

theorem huaPickrellCorner_coherent (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    (huaPickrellCorner s hs (n + 1)).toMeasure.map (restrict (Nat.le_succ (n + 1))) =
      (huaPickrellCorner s hs n).toMeasure := by
  change (ISDE.haarSpectralMixture (n + 1) _).map _ = ISDE.haarSpectralMixture n _
  unfold ISDE.haarSpectralMixture
  rw [spectralMixture_compression, huaPickrellTuple_coherent s hs n]

/-- The trace of the invariant Hermitian corner equals the spectral sum in law. -/
theorem map_huaPickrellCorner_trace (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    (huaPickrellCorner s hs n).toMeasure.map (fun A => A.val.trace.re) =
      (huaPickrell (n + 1) s).map traceSum := by
  let σ := fun A : Hermitian (n + 1) => ofTuple (eigenvalues A)
  have hσ : Measurable σ := (measurable_ofTuple _).comp (measurable_eigenvalues _)
  have hsum : Measurable (traceSum (N := n + 1)) := by unfold traceSum; fun_prop
  have hf : (fun A : Hermitian (n + 1) => A.val.trace.re) = traceSum ∘ Subtype.val ∘ σ := by
    funext A
    exact (eigenvalues_sum_eq_trace_re A).symm
  rw [hf, ← Measure.map_map hsum (measurable_subtype_coe.comp hσ),
    ← Measure.map_map measurable_subtype_coe hσ]
  let hsc : (-1 / 2 : ℝ) < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  let μ := (ISDE.huaPickrellSignedRow (s : ℂ) hsc n).toMeasure
  change (((ISDE.haarSpectralMixture n μ).map
    (fun A : Hermitian (n + 1) => ofTuple (eigenvalues A))).map Subtype.val).map traceSum = _
  rw [ISDE.haarSpectralMixture_map_spectrum]
  change ((ISDE.huaPickrellSignedRowMeasure (s : ℂ) (n + 1) hsc).map Subtype.val).map traceSum = _
  rw [map_isde_signedRow_eq_huaPickrell s (Nat.succ_pos n) hs]

/-- Conjugation by a permutation matrix permutes the actual diagonal entries. -/
theorem realDiagonal_permutation_conjugate {N : ℕ} (σ : Equiv.Perm (Fin N)) (A : Hermitian N) :
    realDiagonal (conjugate (CauchyMoments.permutationUnitary σ) A) = realDiagonal A ∘ σ := by
  funext i
  change (((↑(CauchyMoments.permutationUnitary σ) : Matrix (Fin N) (Fin N) ℂ) * A.val *
    star (↑(CauchyMoments.permutationUnitary σ) : Matrix (Fin N) (Fin N) ℂ)) i i).re =
      (A.val (σ i) (σ i)).re
  rw [CauchyMoments.permutationUnitary_conj_matrix]
  rfl

theorem map_realDiagonal_perm_of_invariant {N : ℕ} (μ : Measure (Hermitian N))
    (hμ : UnitarilyInvariant μ) (σ : Equiv.Perm (Fin N)) :
    (μ.map realDiagonal).map (fun x : Row N => x ∘ σ) = μ.map realDiagonal := by
  let U := CauchyMoments.permutationUnitary σ
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_map (by fun_prop) (measurable_realDiagonal N),
    show (fun x : Row N => x ∘ σ) ∘ realDiagonal = realDiagonal ∘ conjugate U from
      funext fun A => (realDiagonal_permutation_conjugate σ A).symm,
    ← Measure.map_map (measurable_realDiagonal N) hU, hμ U]

/-- The actual diagonal of an infinite Hermitian matrix. -/
def infiniteRealDiagonal (A : InfiniteHermitian) (j : ℕ) : ℝ := (A.val j j).re

theorem measurable_infiniteRealDiagonal : Measurable infiniteRealDiagonal := by
  exact Measurable.of_eval fun i => Complex.continuous_re.measurable.comp
    ((measurable_pi_apply i).comp ((measurable_pi_apply i).comp measurable_subtype_coe))

/-- The finite diagonal prefixes are all taken from a single infinite
Hermitian matrix with the prescribed invariant corners. -/
theorem exists_huaPickrell_matrix_law (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∃ P : ProbabilityMeasure InfiniteHermitian, ∀ n : ℕ,
      P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure :=
  exists_hermitian_probability_with_corners (huaPickrellCorner s hs) (huaPickrellCorner_coherent s hs)

theorem map_initial_infiniteDiagonal {s : ℝ} {hs : -(1 / 2 : ℝ) < s}
    {P : ProbabilityMeasure InfiniteHermitian}
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure)
    (n : ℕ) :
    (P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates n) =
      (huaPickrellCorner s hs n).toMeasure.map realDiagonal := by
  rw [Measure.map_map (measurable_initialCoordinates n) measurable_infiniteRealDiagonal,
    ← hP n, Measure.map_map (measurable_realDiagonal _) (measurable_corner _)]
  rfl

/-- Finite permutation invariance of the actual infinite diagonal sequence. -/
theorem huaPickrellDiagonal_exchangeable_prefix {s : ℝ} {hs : -(1 / 2 : ℝ) < s}
    {P : ProbabilityMeasure InfiniteHermitian}
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure)
    (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    ((P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates n)).map (fun x => x ∘ σ) =
      (P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates n) := by
  rw [map_initial_infiniteDiagonal hP n]
  exact map_realDiagonal_perm_of_invariant _ (huaPickrellCorner_invariant s hs n) σ

theorem huaPickrellDiagonal_exchangeable_swap {s : ℝ} {hs : -(1 / 2 : ℝ) < s}
    {P : ProbabilityMeasure InfiniteHermitian}
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure)
    (i j : ℕ) :
    (P.toMeasure.map infiniteRealDiagonal).map (fun x => x ∘ Equiv.swap i j) =
      P.toMeasure.map infiniteRealDiagonal :=
  sequenceLaw_map_swap_of_initial_permutations _ (huaPickrellDiagonal_exchangeable_prefix hP) i j

/-- Equation (15), as equality of the two laws of the unaveraged sum. -/
theorem map_huaPickrellDiagonal_traceSum {s : ℝ} {hs : -(1 / 2 : ℝ) < s}
    {P : ProbabilityMeasure InfiniteHermitian}
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure)
    (n : ℕ) :
    ((P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates n)).map traceSum =
      (huaPickrell (n + 1) s).map traceSum := by
  have hsum : Measurable (traceSum (N := n + 1)) := by unfold traceSum; fun_prop
  rw [map_initial_infiniteDiagonal hP n, Measure.map_map hsum (measurable_realDiagonal _)]
  have he : traceSum ∘ (@realDiagonal (n + 1)) = fun A => A.val.trace.re := by
    funext A
    change (∑ i : Fin (n + 1), Complex.reCLM (A.val i i)) =
      Complex.reCLM (∑ i : Fin (n + 1), A.val i i)
    exact (map_sum Complex.reCLM _ _).symm
  rw [he, map_huaPickrellCorner_trace s hs n]

/-- The first diagonal entry is the rank-one Hua–Pickrell variable.
Exchangeability then makes this the marginal at every index. -/
theorem map_huaPickrellDiagonal_coordinate {s : ℝ} {hs : -(1 / 2 : ℝ) < s}
    {P : ProbabilityMeasure InfiniteHermitian}
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure)
    (i : ℕ) :
    (P.toMeasure.map infiniteRealDiagonal).map (fun x => x i) = pearsonIV s := by
  let ρ := P.toMeasure.map infiniteRealDiagonal
  have h₀ := map_huaPickrellDiagonal_traceSum hP 0
  have hsum₁ : traceSum (N := 1) = fun x : Row 1 => x 0 := by
    funext x
    simp [traceSum]
  rw [hsum₁, Measure.map_map (measurable_pi_apply 0) (measurable_initialCoordinates 0),
    map_huaPickrell_one_eq_pearsonIV] at h₀
  have h₀' : ρ.map (fun x => x 0) = pearsonIV s := h₀
  have hsigma : Measurable (fun x : ℕ → ℝ => x ∘ Equiv.swap 0 i) := by fun_prop
  have he := congrArg (Measure.map (fun x : ℕ → ℝ => x 0))
    (huaPickrellDiagonal_exchangeable_swap hP 0 i)
  change (ρ.map (fun x => x ∘ Equiv.swap 0 i)).map (fun x => x 0) = ρ.map (fun x => x 0) at he
  rw [Measure.map_map (measurable_pi_apply 0) hsigma, h₀'] at he
  simpa only [Function.comp_def, Equiv.swap_apply_left] using he

theorem map_huaPickrellDiagonal_prefix_coordinate {s : ℝ} {hs : -(1 / 2 : ℝ) < s}
    {P : ProbabilityMeasure InfiniteHermitian}
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure)
    (n : ℕ) (i : Fin (n + 1)) :
    ((P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates n)).map (fun x => x i) =
      pearsonIV s := by
  rw [Measure.map_map (measurable_pi_apply i) (measurable_initialCoordinates n)]
  exact map_huaPickrellDiagonal_coordinate hP i.val

end

end JointMoments
