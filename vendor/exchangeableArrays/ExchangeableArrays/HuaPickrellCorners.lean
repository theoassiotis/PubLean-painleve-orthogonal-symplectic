import ExchangeableArrays.MatrixMinors
import ExchangeableArrays.NewtonLimits
import ExchangeableArrays.CauchyLaw
import Mathlib.MeasureTheory.Constructions.Cylinders
import JointMoments.ISDEMatrixDensity

/-! The coherent Hua–Pickrell Hermitian law on the project's matrix carrier.
Finite Haar-corner invariance is transported through actual matrix entries. -/

open MeasureTheory Set
open scoped BigOperators
namespace ExchangeableArrays
noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) (N : ℕ) : MeasurableSpace (OV.MatrixModel.Hermitian N) :=
  Subtype.instMeasurableSpace

private def matrixEntrySequence (H : InfiniteHermitian) : ℕ × ℕ → ℂ :=
  fun p => H.val p.1 p.2

private theorem measurableEmbedding_matrixEntrySequence : MeasurableEmbedding matrixEntrySequence := by
  have hm : MeasurableSet {A : Matrix ℕ ℕ ℂ | A.IsHermitian} := by
    simp only [Matrix.IsHermitian.ext_iff, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    apply measurableSet_eq_fun <;> fun_prop
  exact (MeasurableEquiv.curry ℕ ℕ ℂ).symm.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe hm)

/-- All finite corner laws determine the entire infinite Hermitian law. -/
theorem measure_eq_of_corner_laws (μ ν : Measure InfiniteHermitian)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, μ.map (corner (n+1)) = ν.map (corner (n+1))) : μ = ν := by
  classical
  have hcorner (n : ℕ) : Measurable (corner (n+1)) := by
    unfold corner
    fun_prop
  apply measurableEmbedding_matrixEntrySequence.map_injective
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ × ℕ => ℂ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro E hE
    obtain ⟨I, U, hU, rfl⟩ := (mem_measurableCylinders E).mp hE
    let n := I.sup (fun p => max p.1 p.2)
    have hni (p : I) : p.val.1 < n+1 ∧ p.val.2 < n+1 := by
      have hp : max p.val.1 p.val.2 ≤ n := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) p.property
      exact ⟨by omega, by omega⟩
    let proj : Matrix (Fin (n+1)) (Fin (n+1)) ℂ → (I → ℂ) :=
      fun A p => A ⟨p.val.1, (hni p).1⟩ ⟨p.val.2, (hni p).2⟩
    have hp : Measurable proj := by
      apply measurable_pi_iff.mpr
      intro p
      fun_prop
    have he := congrArg (fun ρ : Measure (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) => ρ (proj ⁻¹' U)) (h n)
    rw [Measure.map_apply (hcorner n) (hp hU), Measure.map_apply (hcorner n) (hp hU)] at he
    have hrestr : Measurable (fun f : ℕ × ℕ → ℂ => fun i : I => f i.val) :=
      Measurable.of_eval (fun i : I => measurable_pi_apply i.val)
    have hcyl : MeasurableSet (cylinder I U) := hrestr hU
    rw [Measure.map_apply measurableEmbedding_matrixEntrySequence.measurable hcyl,
      Measure.map_apply measurableEmbedding_matrixEntrySequence.measurable hcyl]
    exact he
  · have he := congrArg (fun ρ : Measure (Matrix (Fin 1) (Fin 1) ℂ) => ρ univ) (h 0)
    simpa only [Measure.map_apply measurableEmbedding_matrixEntrySequence.measurable MeasurableSet.univ,
      Measure.map_apply (hcorner 0) MeasurableSet.univ, preimage_univ] using he

private theorem permutation_lt_iff {T : ℕ} {σ : Equiv.Perm ℕ} (hσ : FixesFrom T σ) (i : ℕ) :
    σ i < T ↔ i < T := by
  constructor
  · intro hi
    by_contra hn
    rw [hσ i (by omega)] at hi
    omega
  · intro hi
    by_contra hn
    have he := hσ (σ i) (by omega)
    have he' : σ i = i := σ.injective he
    omega

private def prefixRestriction {T : ℕ} (σ : Equiv.Perm ℕ) (hσ : FixesFrom T σ) :
    Equiv.Perm (Fin T) where
  toFun i := ⟨σ i.val, (permutation_lt_iff hσ i.val).mpr i.isLt⟩
  invFun i := ⟨σ.symm i.val, (permutation_lt_iff hσ (σ.symm i.val)).mp (by simp)⟩
  left_inv i := Fin.ext (σ.symm_apply_apply i.val)
  right_inv i := Fin.ext (σ.apply_symm_apply i.val)

/-- Finite-corner permutation invariance implies invariance of the entire
matrix law under every finitely supported label permutation. -/
theorem isPermutationInvariant_of_corner_permutations (μ : Measure InfiniteHermitian)
    [IsFiniteMeasure μ]
    (hfinite : ∀ (n : ℕ) (e : Equiv.Perm (Fin (n+1))),
      (μ.map (corner (n+1))).map (fun A => A.submatrix e e) = μ.map (corner (n+1))) :
    IsPermutationInvariant μ := by
  intro N σ hσ
  apply measure_eq_of_corner_laws
  intro n
  let t := max N n
  have hNt : N ≤ t+1 := (Nat.le_max_left N n).trans (Nat.le_succ _)
  have hnt : n+1 ≤ t+1 := Nat.succ_le_succ (Nat.le_max_right N n)
  have hσt : FixesFrom (t+1) σ := fun i hi => hσ i (hNt.trans hi)
  let e := prefixRestriction σ hσt
  let π : Matrix (Fin (t+1)) (Fin (t+1)) ℂ → Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    fun A => A.submatrix (Fin.castLE hnt) (Fin.castLE hnt)
  have hπ : Measurable π := by unfold π; fun_prop
  have hperm : Measurable (fun A : Matrix (Fin (t+1)) (Fin (t+1)) ℂ => A.submatrix e e) := by
    fun_prop
  have hc : Measurable (corner (t+1)) := by unfold corner; fun_prop
  have hcomp : (π ∘ (fun A : Matrix (Fin (t+1)) (Fin (t+1)) ℂ => A.submatrix e e)) ∘ corner (t+1) =
      corner (n+1) ∘ matrixRelabel σ := by
    funext H
    rfl
  have hproj : π ∘ corner (t+1) = corner (n+1) := rfl
  have hp := congrArg (Measure.map π) (hfinite t e)
  rw [Measure.map_map hπ hperm, Measure.map_map (hπ.comp hperm) hc,
    Measure.map_map hπ hc, hcomp, hproj] at hp
  rw [Measure.map_map (by unfold corner; fun_prop) (measurable_matrixRelabel σ)]
  exact hp


 
def huaPickrellInfiniteHermitianEquiv : InfiniteHermitian ≃ᵐ OV.MatrixModel.InfiniteHermitian :=
  MeasurableEquiv.refl _

/-- Package the project's matrix-valued corner into the Hermitian corner carrier. -/
def hermitianCorner (N : ℕ) (H : InfiniteHermitian) : OV.MatrixModel.Hermitian N :=
  ⟨corner N H, corner_isHermitian N H⟩

@[simp] theorem hermitianCorner_eq_source (N : ℕ) (H : InfiniteHermitian) :
    hermitianCorner N H = OV.MatrixModel.corner N H := rfl

@[fun_prop] theorem measurable_hermitianCorner (N : ℕ) : Measurable (hermitianCorner N) :=
  OV.MatrixModel.measurable_corner N

/-- Finite Haar-unitary invariance includes the actual reindexing action of
every permutation matrix on the finite corner entries. -/
theorem huaPickrellCorner_map_permutation (s : ℝ) (hs : -(1/2 : ℝ) < s)
    (n : ℕ) (e : Equiv.Perm (Fin (n+1))) :
    (((JointMoments.huaPickrellCorner s hs n).toMeasure).map Subtype.val).map
      (fun A => A.submatrix e e) =
      ((JointMoments.huaPickrellCorner s hs n).toMeasure).map Subtype.val := by
  let U := CauchyMoments.permutationUnitary e
  have hU : Measurable (OV.MatrixModel.conjugate U) :=
    ((OV.MatrixModel.continuous_conjugate (n+1)).comp (continuous_const.prodMk continuous_id)).measurable
  have heq : (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => A.submatrix e e) ∘
      (Subtype.val : OV.MatrixModel.Hermitian (n+1) → _) =
      Subtype.val ∘ OV.MatrixModel.conjugate U := by
    funext A
    change A.val.submatrix e e =
      ((↑U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * A.val *
        star (↑U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
    rw [CauchyMoments.permutationUnitary_conj_matrix]
  rw [Measure.map_map (by fun_prop) measurable_subtype_coe, heq,
    ← Measure.map_map measurable_subtype_coe hU,
    JointMoments.huaPickrellCorner_invariant s hs n U]

/-- Coherent Hua–Pickrell corners make the entire infinite Hermitian law
permutation invariant in the project's exact sense. -/
theorem isPermutationInvariant_of_huaPickrell_corners (s : ℝ) (hs : -(1/2 : ℝ) < s)
    (μ : Measure InfiniteHermitian) [IsProbabilityMeasure μ]
    (hμ : ∀ n : ℕ, μ.map (hermitianCorner (n+1)) =
      (JointMoments.huaPickrellCorner s hs n).toMeasure) : IsPermutationInvariant μ := by
  have hproj (n : ℕ) : μ.map (corner (n+1)) =
      ((JointMoments.huaPickrellCorner s hs n).toMeasure).map Subtype.val := by
    rw [← hμ n, Measure.map_map measurable_subtype_coe (measurable_hermitianCorner _)]
    rfl
  apply isPermutationInvariant_of_corner_permutations μ
  intro n e
  rw [hproj]
  exact huaPickrellCorner_map_permutation s hs n e

/-- The actual coherent Hua–Pickrell law, with its finite corners and full
finite-label permutation invariance. -/
theorem exists_huaPickrell_permutationInvariant_matrixLaw (s : ℝ) (hs : -(1/2 : ℝ) < s) :
    ∃ P : ProbabilityMeasure InfiniteHermitian, IsPermutationInvariant P.toMeasure ∧
      ∀ n : ℕ, P.toMeasure.map (hermitianCorner (n+1)) =
        (JointMoments.huaPickrellCorner s hs n).toMeasure := by
  obtain ⟨P, hP⟩ := JointMoments.exists_huaPickrell_matrix_law s hs
  exact ⟨P, isPermutationInvariant_of_huaPickrell_corners s hs P.toMeasure hP, hP⟩

/-- A fixed choice of the coherent invariant Hua–Pickrell matrix law. -/
def huaPickrellMatrixLaw (s : ℝ) (hs : -(1/2 : ℝ) < s) : ProbabilityMeasure InfiniteHermitian :=
  (exists_huaPickrell_permutationInvariant_matrixLaw s hs).choose

theorem huaPickrellMatrixLaw_invariant (s : ℝ) (hs : -(1/2 : ℝ) < s) :
    IsPermutationInvariant (huaPickrellMatrixLaw s hs).toMeasure :=
  (exists_huaPickrell_permutationInvariant_matrixLaw s hs).choose_spec.1

theorem huaPickrellMatrixLaw_map_hermitianCorner (s : ℝ) (hs : -(1/2 : ℝ) < s) (n : ℕ) :
    (huaPickrellMatrixLaw s hs).toMeasure.map (hermitianCorner (n+1)) =
      (JointMoments.huaPickrellCorner s hs n).toMeasure :=
  (exists_huaPickrell_permutationInvariant_matrixLaw s hs).choose_spec.2 n

/-- Corner-law equality in the project's original matrix-valued corner API. -/
theorem huaPickrellMatrixLaw_map_corner (s : ℝ) (hs : -(1/2 : ℝ) < s) (n : ℕ) :
    (huaPickrellMatrixLaw s hs).toMeasure.map (corner (n+1)) =
      ((JointMoments.huaPickrellCorner s hs n).toMeasure).map Subtype.val := by
  rw [← huaPickrellMatrixLaw_map_hermitianCorner s hs n,
    Measure.map_map measurable_subtype_coe (measurable_hermitianCorner _)]
  rfl

/-- The actual decreasing spectral row of a matrix corner. -/
def cornerSpectrumRow (N : ℕ) (H : InfiniteHermitian) : JointMoments.Row N :=
  (OV.MatrixModel.eigenvalues (hermitianCorner N H)).x

@[fun_prop] theorem measurable_cornerSpectrumRow (N : ℕ) : Measurable (cornerSpectrumRow N) :=
  measurable_subtype_coe.comp ((OrbitalBetaRandomEntire.measurable_ofTuple N).comp
    ((OV.MatrixModel.measurable_eigenvalues N).comp (measurable_hermitianCorner N)))

/-- The finite spectral law of the coherent matrix is exactly the normalized
descending-chamber Hua–Pickrell law. -/
theorem huaPickrellMatrixLaw_map_cornerSpectrumRow (s : ℝ) (hs : -(1/2 : ℝ) < s) (n : ℕ) :
    (huaPickrellMatrixLaw s hs).toMeasure.map (cornerSpectrumRow (n+1)) =
      JointMoments.huaPickrell (n+1) s := by
  let σ : OV.MatrixModel.Hermitian (n+1) → OrbitalBeta.Draft.Row (n+1) :=
    fun A => OrbitalBetaRandomEntire.ofTuple (OV.MatrixModel.eigenvalues A)
  have hσ : Measurable σ :=
    (OrbitalBetaRandomEntire.measurable_ofTuple _).comp (OV.MatrixModel.measurable_eigenvalues _)
  have heq : cornerSpectrumRow (n+1) = Subtype.val ∘ σ ∘ hermitianCorner (n+1) := rfl
  rw [heq, ← Measure.map_map measurable_subtype_coe (hσ.comp (measurable_hermitianCorner _)),
    ← Measure.map_map hσ (measurable_hermitianCorner _), huaPickrellMatrixLaw_map_hermitianCorner]
  change ((ISDE.haarSpectralMixture n _).map σ).map Subtype.val = _
  rw [ISDE.haarSpectralMixture_map_spectrum]
  exact JointMoments.map_isde_signedRow_eq_huaPickrell s (Nat.succ_pos n) hs

/-- Every measurable finite spectral statistic can be integrated under its
literal Hua–Pickrell row law. -/
theorem integral_huaPickrellMatrixLaw_cornerSpectrumRow (s : ℝ) (hs : -(1/2 : ℝ) < s)
    (n : ℕ) (f : JointMoments.Row (n+1) → ℝ) (hf : Measurable f) :
    (∫ H, f (cornerSpectrumRow (n+1) H) ∂(huaPickrellMatrixLaw s hs).toMeasure) =
      ∫ x, f x ∂JointMoments.huaPickrell (n+1) s := by
  rw [← huaPickrellMatrixLaw_map_cornerSpectrumRow s hs n,
    integral_map (measurable_cornerSpectrumRow _).aemeasurable hf.aestronglyMeasurable]

private theorem product_singletons_toAdd {N : ℕ} (x : Fin N → ℝ) :
    Multiplicative.toAdd (∏ i, Multiplicative.ofAdd ({x i} : Multiset ℝ)) =
      Finset.univ.val.map x := by
  rw [toAdd_prod]
  change (∑ i, ({x i} : Multiset ℝ)) = _
  rw [← Finset.sum_map_val]
  simpa only [Multiset.map_map, Function.comp_def] using
    Multiset.sum_map_singleton (Finset.univ.val.map x)

/-- The spectral row preserves the elementary statistic exactly, without a
simple-spectrum or a distinctness assumption. -/
theorem elementaryOfCorner_eq_rowElementary_spectrum (N d : ℕ) (H : InfiniteHermitian) :
    elementaryOfCorner N d H = rowElementary (cornerSpectrumRow N H) d := by
  have hprod := OV.MatrixModel.prod_eigenvalues (hermitianCorner N H)
    (fun t : ℝ => Multiplicative.ofAdd ({t} : Multiset ℝ))
  have hm := congrArg Multiplicative.toAdd hprod
  rw [product_singletons_toAdd, product_singletons_toAdd] at hm
  change rowElementary (corner_isHermitian N H).eigenvalues d =
    rowElementary (cornerSpectrumRow N H) d
  exact (Finset.esymm_map_val _ Finset.univ d).symm.trans
    ((congrArg (fun m : Multiset ℝ => m.esymm d) hm).trans
      (Finset.esymm_map_val _ Finset.univ d))

/-- Newton's signed factorial polynomial of the normalized corner spectrum
is precisely d! times the project's characteristic coefficient. -/
theorem newtonY_cornerSpectrum_eq_factorial_mul_coefficient
    (N d : ℕ) (H : InfiniteHermitian) :
    newtonY (normalizedRowPowerSum (cornerSpectrumRow N H)) d =
      (d.factorial : ℝ) * coefficient N d H := by
  rw [newtonY_normalizedRowPowerSum, normalizedRowY,
    ← elementaryOfCorner_eq_rowElementary_spectrum, coefficient_eq_elementaryOfCorner]
  ring

/-- Finite-vector form of the exact Newton-to-coefficient bridge. -/
theorem newtonYVector_cornerSpectrum_eq_factorial_mul_coefficient
    (D N : ℕ) (H : InfiniteHermitian) (i : Fin (D+1)) :
    newtonYVector D (fun j => normalizedRowPowerSum (cornerSpectrumRow N H) (j.val+1)) i =
      (i.val.factorial : ℝ) * coefficient N i.val H := by
  rw [newtonYVector_eq_newtonY]
  exact newtonY_cornerSpectrum_eq_factorial_mul_coefficient N i.val H

/-- The same finite corner on the self-adjoint carrier used by the labeled
matrix-density theorem; all entries are retained. -/
def cauchyCorner (N : ℕ) (H : InfiniteHermitian) : CauchyMoments.HermitianMatrix N :=
  (JointMoments.cauchyHermitianEquiv N).symm (hermitianCorner N H)

@[simp] theorem cauchyCorner_val (N : ℕ) (H : InfiniteHermitian) :
    (cauchyCorner N H).val = corner N H := rfl

@[fun_prop] theorem measurable_cauchyCorner (N : ℕ) : Measurable (cauchyCorner N) :=
  (JointMoments.cauchyHermitianEquiv N).symm.measurable.comp (measurable_hermitianCorner N)

/-- The coherent corner is the actual independently normalized matrix density. -/
theorem huaPickrellMatrixLaw_map_cauchyCorner (s : ℝ) (hs : -(1/2 : ℝ) < s) (n : ℕ) :
    (huaPickrellMatrixLaw s hs).toMeasure.map (cauchyCorner (n+1)) =
      MatrixBougerol.HuaPickrellMatrix.matrixMeasure (s : ℂ) (n+1)
        (by rw [Complex.ofReal_re]; linarith) := by
  change (huaPickrellMatrixLaw s hs).toMeasure.map
    ((JointMoments.cauchyHermitianEquiv (n+1)).symm ∘ hermitianCorner (n+1)) = _
  rw [← Measure.map_map (JointMoments.cauchyHermitianEquiv (n+1)).symm.measurable
      (measurable_hermitianCorner _), huaPickrellMatrixLaw_map_hermitianCorner,
    JointMoments.huaPickrellCorner_eq_matrixMeasure,
    Measure.map_map (JointMoments.cauchyHermitianEquiv (n+1)).symm.measurable
      (JointMoments.cauchyHermitianEquiv (n+1)).measurable,
    show (JointMoments.cauchyHermitianEquiv (n+1)).symm ∘
      JointMoments.cauchyHermitianEquiv (n+1) = id from
      funext (JointMoments.cauchyHermitianEquiv (n+1)).symm_apply_apply,
    Measure.map_id]

/-- Every measurable conjugacy-invariant corner statistic has exactly the
paper's labeled eigenvalue-density law. -/
theorem huaPickrellMatrixLaw_map_classStatistic {β : Type*} [MeasurableSpace β]
    (s : ℝ) (hs : -(1/2 : ℝ) < s) (n : ℕ)
    (f : CauchyMoments.HermitianMatrix (n+1) → β) (hf : Measurable f)
    (hclass : CauchyMoments.HermitianClassFunction f) :
    (huaPickrellMatrixLaw s hs).toMeasure.map (f ∘ cauchyCorner (n+1)) =
      (MatrixBougerol.HuaPickrellMatrix.labeledEigenvalueMeasure (s : ℂ) (n+1)
        (by rw [Complex.ofReal_re]; linarith)).map
          (fun x => f (CauchyMoments.hermitianDiagonal x)) := by
  rw [← Measure.map_map hf (measurable_cauchyCorner _), huaPickrellMatrixLaw_map_cauchyCorner]
  exact MatrixBougerol.HuaPickrellMatrix.map_matrixMeasure_classStatistic _ _ _ f hf hclass

/-- The corresponding symmetric integral adapter keeps the actual labeled
finite density, with no extra normalization factor. -/
theorem integral_huaPickrellMatrixLaw_classStatistic
    (s : ℝ) (hs : -(1/2 : ℝ) < s) (n : ℕ)
    (f : CauchyMoments.HermitianMatrix (n+1) → ℝ) (hf : Measurable f)
    (hclass : CauchyMoments.HermitianClassFunction f) :
    (∫ H, f (cauchyCorner (n+1) H) ∂(huaPickrellMatrixLaw s hs).toMeasure) =
      ∫ x, f (CauchyMoments.hermitianDiagonal x)
        ∂MatrixBougerol.HuaPickrellMatrix.labeledEigenvalueMeasure (s : ℂ) (n+1)
          (by rw [Complex.ofReal_re]; linarith) := by
  have he := congrArg (fun ρ : Measure ℝ => ∫ y, y ∂ρ)
    (huaPickrellMatrixLaw_map_classStatistic s hs n f hf hclass)
  rw [integral_map (f := fun y : ℝ => y) (hf.comp (measurable_cauchyCorner _)).aemeasurable
      measurable_id.aestronglyMeasurable,
    integral_map (φ := fun x : Fin (n+1) → ℝ => f (CauchyMoments.hermitianDiagonal x))
      (f := fun y : ℝ => y) (hf.comp (CauchyMoments.measurable_hermitianDiagonal _)).aemeasurable
      measurable_id.aestronglyMeasurable] at he
  exact he

/-- The paper's labeled real density. Its normalizer is N! times the
normalizer of the descending-chamber law. -/
def huaPickrellLabeledLaw (N : ℕ) (s : ℝ) : Measure (JointMoments.Row N) :=
  volume.withDensity (fun x => ENNReal.ofReal
    (JointMoments.huaPickrellWeight s x /
      ((N.factorial : ℝ) * JointMoments.huaPickrellNormalizer N s)))

/-- The independently normalized labeled source density has precisely the
real weight and factorial normalization used in the paper. -/
theorem huaPickrellLabeledLaw_eq_source (s : ℝ) (hs : -(1/2 : ℝ) < s)
    {N : ℕ} (hN : 0 < N) :
    huaPickrellLabeledLaw N s =
      MatrixBougerol.HuaPickrellMatrix.labeledEigenvalueMeasure (s : ℂ) N
        (by rw [Complex.ofReal_re]; linarith) := by
  have hw : MatrixBougerol.ChamberDensity.eigenvalueWeight (s : ℂ) N =
      JointMoments.huaPickrellWeight s := by
    funext x
    simp only [MatrixBougerol.ChamberDensity.eigenvalueWeight,
      MatrixBougerol.HuaPickrellIntegrability.scalarWeight_ofReal,
      JointMoments.huaPickrellWeight, MatrixBougerol.ChamberDensity.vandermonde,
      CauchyMoments.eigenvalueVandermonde, CauchyMoments.cauchyWeight]
    congr 2
    funext i
    congr 1
    ring
  unfold huaPickrellLabeledLaw MatrixBougerol.HuaPickrellMatrix.labeledEigenvalueMeasure
  congr 1
  funext x
  congr 1
  rw [MatrixBougerol.HuaPickrellMatrix.labeledEigenvalueDensity, hw,
    JointMoments.integral_huaPickrellWeight s hN hs]

/-- A measurable corner class statistic is integrated against the literal
labeled density, with its printed factorial multiplicity. -/
theorem integral_huaPickrellMatrixLaw_classStatistic_labeled
    (s : ℝ) (hs : -(1/2 : ℝ) < s) (n : ℕ)
    (f : CauchyMoments.HermitianMatrix (n+1) → ℝ) (hf : Measurable f)
    (hclass : CauchyMoments.HermitianClassFunction f) :
    (∫ H, f (cauchyCorner (n+1) H) ∂(huaPickrellMatrixLaw s hs).toMeasure) =
      ∫ x, f (CauchyMoments.hermitianDiagonal x) ∂huaPickrellLabeledLaw (n+1) s := by
  rw [huaPickrellLabeledLaw_eq_source s hs (Nat.succ_pos n)]
  exact integral_huaPickrellMatrixLaw_classStatistic s hs n f hf hclass

/-- The determinant is the product of the actual corner spectral row. -/
theorem corner_det_re_eq_prod_spectrum (N : ℕ) (H : InfiniteHermitian) :
    (corner N H).det.re = ∏ i, cornerSpectrumRow N H i := by
  calc
    _ = ∏ i, (corner_isHermitian N H).eigenvalues i := by
      rw [(corner_isHermitian N H).det_eq_prod_eigenvalues]
      norm_cast
    _ = _ := OV.MatrixModel.prod_eigenvalues (hermitianCorner N H) (fun t : ℝ => t)

/-- The labeled law is the checked generalized Cauchy eigenvalue probability
used by the project's Cauchy moment bound. -/
theorem huaPickrellLabeledLaw_eq_generalizedCauchyEigenvalueMeasure
    (s : ℝ) (hs : -(1/2 : ℝ) < s) {N : ℕ} (hN : 0 < N) :
    huaPickrellLabeledLaw N s = CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith) := by
  have hw (x : Fin N → ℝ) : JointMoments.huaPickrellWeight s x = cauchyDensityWeight N s x := by
    simp only [JointMoments.huaPickrellWeight, cauchyDensityWeight,
      squaredVandermonde_eq_eigenvalueVandermonde_sq, neg_add, sub_eq_add_neg]
  unfold huaPickrellLabeledLaw CauchyMoments.generalizedCauchyEigenvalueMeasure
  congr 1
  funext x
  congr 1
  rw [generalizedCauchyEigenvalueDensity_eq_weight_div,
    JointMoments.generalizedCauchyEigenvalueNormalizer_eq N s hN hs, hw]

/-- The literal corner determinant has the labeled eigenvalue-product law. -/
theorem huaPickrellMatrixLaw_map_corner_det (s : ℝ) (hs : -(1/2 : ℝ) < s) (n : ℕ) :
    (huaPickrellMatrixLaw s hs).toMeasure.map (fun H => (corner (n+1) H).det.re) =
      (CauchyMoments.generalizedCauchyEigenvalueMeasure s (n+1) (by linarith)).map
        (fun x => ∏ i, x i) := by
  let f : CauchyMoments.HermitianMatrix (n+1) → ℝ := fun A => A.val.det.re
  have hf : Measurable f := by unfold f; fun_prop
  have hclass : CauchyMoments.HermitianClassFunction f := by
    intro U A
    change (Matrix.det (Unitary.conjStarAlgAut ℂ _ U A.val)).re = A.val.det.re
    rw [CauchyMoments.det_unitary_conjugation]
  have heq : (fun x : Fin (n+1) → ℝ => f (CauchyMoments.hermitianDiagonal x)) =
      (fun x => ∏ i, x i) := by
    funext x
    simp only [f, CauchyMoments.hermitianDiagonal, Matrix.det_diagonal,
      ← Complex.ofReal_prod, Complex.ofReal_re]
  have hmap := huaPickrellMatrixLaw_map_classStatistic s hs n f hf hclass
  rw [heq, ← huaPickrellLabeledLaw_eq_source s hs (Nat.succ_pos n),
    huaPickrellLabeledLaw_eq_generalizedCauchyEigenvalueMeasure s hs (Nat.succ_pos n)] at hmap
  exact hmap

/-- The determinant Lᵖ hypothesis needed by the exchangeable-array matrix
limit theorem follows from the checked Cauchy bound, at the full source strip. -/
theorem memLp_huaPickrellMatrixLaw_corner_det
    (s p : ℝ) (hs : -(1/2 : ℝ) < s) (hp : 0 < p) (hps : p < 2*s+1) (N : ℕ) :
    MemLp (fun H => (corner N H).det.re) (ENNReal.ofReal p) (huaPickrellMatrixLaw s hs).toMeasure := by
  cases N with
  | zero =>
    convert (memLp_const (1 : ℝ) : MemLp (fun _ : InfiniteHermitian => (1 : ℝ))
      (ENNReal.ofReal p) (huaPickrellMatrixLaw s hs).toMeasure) using 1
    funext H
    simp
  | succ n =>
    have hm := memLp_prod_generalizedCauchyEigenvalueMeasure s (n+1) (by linarith) hp hps
    have hprod : Measurable (fun x : Fin (n+1) → ℝ => ∏ i, x i) := by fun_prop
    have hid := (memLp_map_measure_iff measurable_id.aestronglyMeasurable hprod.aemeasurable).mpr hm
    rw [← huaPickrellMatrixLaw_map_corner_det s hs n] at hid
    have hdet : Measurable (fun H : InfiniteHermitian => (corner (n+1) H).det.re) := by
      unfold corner
      fun_prop
    exact hid.comp_of_map hdet.aemeasurable

/-- The corresponding absolute-power determinant moment, including p=0. -/
theorem integrable_huaPickrellMatrixLaw_corner_det_absRpow
    (s p : ℝ) (hs : -(1/2 : ℝ) < s) (hp : 0 ≤ p) (hps : p < 2*s+1) (N : ℕ) :
    Integrable (fun H => |(corner N H).det.re|^p) (huaPickrellMatrixLaw s hs).toMeasure := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa only [Real.rpow_zero] using (integrable_const (1 : ℝ) :
      Integrable (fun _ : InfiniteHermitian => (1 : ℝ)) (huaPickrellMatrixLaw s hs).toMeasure)
  · have hm := memLp_huaPickrellMatrixLaw_corner_det s p hs hp hps N
    simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
      hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private def cauchySpectrumRow {N : ℕ} (A : CauchyMoments.HermitianMatrix N) : Fin N → ℝ :=
  (OV.MatrixModel.eigenvalues (JointMoments.cauchyHermitianEquiv N A)).x
private theorem measurable_cauchySpectrumRow (N : ℕ) : Measurable (cauchySpectrumRow (N := N)) :=
  (OV.Tuple.measurable_x).comp ((OV.MatrixModel.measurable_eigenvalues N).comp (JointMoments.cauchyHermitianEquiv N).measurable)
private theorem cauchySpectrumRow_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (A : CauchyMoments.HermitianMatrix N) :
    cauchySpectrumRow (CauchyMoments.hermitianConjugate U A) = cauchySpectrumRow A := by
  have he : JointMoments.cauchyHermitianEquiv N (CauchyMoments.hermitianConjugate U A) =
      OV.MatrixModel.conjugate U (JointMoments.cauchyHermitianEquiv N A) := Subtype.ext rfl
  unfold cauchySpectrumRow
  rw [he, OV.MatrixModel.eigenvalues_conjugate]
private theorem rowElementary_cauchySpectrumRow_diagonal {N : ℕ} (x : Fin N → ℝ) (d : ℕ) :
    rowElementary (cauchySpectrumRow (CauchyMoments.hermitianDiagonal x)) d = rowElementary x d := by
  have hp := OV.MatrixModel.prod_eigenvalues (JointMoments.cauchyHermitianEquiv N (CauchyMoments.hermitianDiagonal x))
    (fun t : ℝ => Multiplicative.ofAdd ({t} : Multiset ℝ))
  have hm := congrArg Multiplicative.toAdd hp
  rw [product_singletons_toAdd, product_singletons_toAdd] at hm
  have hdiag := CauchyMoments.hermitianDiagonal_eigenvalues_multiset x
  have heq : Finset.univ.val.map (cauchySpectrumRow (CauchyMoments.hermitianDiagonal x)) =
      Finset.univ.val.map x := hm.symm.trans hdiag
  exact (Finset.esymm_map_val _ Finset.univ d).symm.trans
    ((congrArg (fun m : Multiset ℝ => m.esymm d) heq).trans (Finset.esymm_map_val _ Finset.univ d))
private def elementaryClassProduct {ι : Type*} [Fintype ι] (N : ℕ) (d r : ι → ℕ)
    (A : CauchyMoments.HermitianMatrix N) : ℝ :=
  ∏ i, rowElementary (cauchySpectrumRow A) (d i) ^ r i
private theorem measurable_elementaryClassProduct {ι : Type*} [Fintype ι] (N : ℕ) (d r : ι → ℕ) :
    Measurable (elementaryClassProduct N d r) := by
  apply Finset.measurable_prod
  intro i _
  have h : Measurable (fun x : Fin N → ℝ => rowElementary x (d i)) := by
    unfold rowElementary
    fun_prop
  exact (h.comp (measurable_cauchySpectrumRow N)).pow_const _
private theorem class_elementaryClassProduct {ι : Type*} [Fintype ι] (N : ℕ) (d r : ι → ℕ) :
    CauchyMoments.HermitianClassFunction (elementaryClassProduct N d r) := by
  intro U A
  simp only [elementaryClassProduct, cauchySpectrumRow_conjugate]
private theorem elementaryClassProduct_diagonal {ι : Type*} [Fintype ι] (N : ℕ)
    (d r : ι → ℕ) (x : Fin N → ℝ) :
    elementaryClassProduct N d r (CauchyMoments.hermitianDiagonal x) =
      ∏ i, rowElementary x (d i) ^ r i := by
  simp only [elementaryClassProduct, rowElementary_cauchySpectrumRow_diagonal]
private theorem elementaryClassProduct_cauchyCorner {ι : Type*} [Fintype ι] (N : ℕ)
    (d r : ι → ℕ) (H : InfiniteHermitian) :
    elementaryClassProduct N d r (cauchyCorner N H) =
      ∏ i, elementaryOfCorner N (d i) H ^ r i := by
  have hs : cauchySpectrumRow (cauchyCorner N H) = cornerSpectrumRow N H := by
    exact congrArg (fun A : OV.MatrixModel.Hermitian N => (OV.MatrixModel.eigenvalues A).x)
      ((JointMoments.cauchyHermitianEquiv N).apply_symm_apply (hermitianCorner N H))
  unfold elementaryClassProduct
  rw [hs]
  exact Finset.prod_congr rfl (fun i _ => congrArg (fun t : ℝ => t ^ r i)
    (elementaryOfCorner_eq_rowElementary_spectrum N (d i) H).symm)

/-- The literal labeled density agrees with the checked generalized Cauchy
law also in dimension zero. -/
theorem huaPickrellLabeledLaw_eq_generalizedCauchyEigenvalueMeasure_all
    (s : ℝ) (hs : -(1/2 : ℝ) < s) (N : ℕ) :
    huaPickrellLabeledLaw N s = CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith) := by
  cases N with
  | zero =>
    have hnorm : JointMoments.huaPickrellNormalizer 0 s = 1 := by
      simp [JointMoments.huaPickrellNormalizer, JointMoments.finiteGammaProduct_eq]
    unfold huaPickrellLabeledLaw CauchyMoments.generalizedCauchyEigenvalueMeasure
    congr 1
    funext x
    simp [CauchyMoments.generalizedCauchyEigenvalueDensity,
      CauchyMoments.generalizedCauchyEigenvalueNormalizer,
      JointMoments.huaPickrellWeight, CauchyMoments.eigenvalueVandermonde, hnorm]
  | succ n => exact huaPickrellLabeledLaw_eq_generalizedCauchyEigenvalueMeasure s hs (Nat.succ_pos n)

/-- The exact elementary-product expectation used in the finite formula of
Section 3.2. Zero-dimensional corners, zero orders and zero powers are retained. -/
theorem integral_elementaryOfCorner_prod_pow_labeled {ι : Type*} [Fintype ι]
    (s : ℝ) (hs : -(1/2 : ℝ) < s) (N : ℕ) (d r : ι → ℕ) :
    (∫ H, ∏ i, elementaryOfCorner N (d i) H ^ r i ∂(huaPickrellMatrixLaw s hs).toMeasure) =
      ∫ x : Fin N → ℝ, ∏ i, rowElementary x (d i) ^ r i ∂huaPickrellLabeledLaw N s := by
  cases N with
  | zero =>
    rw [huaPickrellLabeledLaw_eq_generalizedCauchyEigenvalueMeasure_all s hs]
    let x0 : Fin 0 → ℝ := fun i => Fin.elim0 i
    have he (D : ℕ) (H : InfiniteHermitian) : elementaryOfCorner 0 D H = rowElementary x0 D := by
      cases D with
      | zero => simp [elementaryOfCorner, rowElementary]
      | succ D =>
        have hem : (Finset.univ : Finset (Fin 0)).powersetCard (D+1) = ∅ :=
          Finset.powersetCard_eq_empty.mpr (by simp)
        simp only [elementaryOfCorner, rowElementary, hem, Finset.sum_empty]
    simp_rw [he]
    have hc : (fun x : Fin 0 → ℝ => ∏ i, rowElementary x (d i) ^ r i) =
        (fun _ : Fin 0 → ℝ => ∏ i, rowElementary x0 (d i) ^ r i) := by
      funext x
      rw [Subsingleton.elim x x0]
    rw [hc]
    simp
  | succ n =>
    have hi := integral_huaPickrellMatrixLaw_classStatistic_labeled s hs n
      (elementaryClassProduct (n+1) d r) (measurable_elementaryClassProduct _ d r)
      (class_elementaryClassProduct _ d r)
    simpa only [elementaryClassProduct_cauchyCorner, elementaryClassProduct_diagonal] using hi

/-- The same expectation identity in the checked Cauchy probability-law API. -/
theorem integral_elementaryOfCorner_prod_pow_generalizedCauchy {ι : Type*} [Fintype ι]
    (s : ℝ) (hs : -(1/2 : ℝ) < s) (N : ℕ) (d r : ι → ℕ) :
    (∫ H, ∏ i, elementaryOfCorner N (d i) H ^ r i ∂(huaPickrellMatrixLaw s hs).toMeasure) =
      ∫ x : Fin N → ℝ, ∏ i, rowElementary x (d i) ^ r i
        ∂CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith) := by
  rw [← huaPickrellLabeledLaw_eq_generalizedCauchyEigenvalueMeasure_all s hs N]
  exact integral_elementaryOfCorner_prod_pow_labeled s hs N d r


/-- Every measurable function of finitely many elementary corner statistics
has the literal labeled-row integral, including the empty corner. -/
theorem integral_elementaryOfCorner_vector_labeled {ι : Type*} [Fintype ι]
    (s : ℝ) (hs : -(1/2 : ℝ) < s) (N : ℕ) (orders : ι → ℕ)
    (F : (ι → ℝ) → ℝ) (hF : Measurable F) :
    (∫ H, F (fun i => elementaryOfCorner N (orders i) H)
      ∂(huaPickrellMatrixLaw s hs).toMeasure) =
    ∫ x : Fin N → ℝ, F (fun i => rowElementary x (orders i))
      ∂huaPickrellLabeledLaw N s := by
  cases N with
  | zero =>
    rw [huaPickrellLabeledLaw_eq_generalizedCauchyEigenvalueMeasure_all s hs]
    let x0 : Fin 0 → ℝ := fun i => Fin.elim0 i
    have he (D : ℕ) (H : InfiniteHermitian) :
        elementaryOfCorner 0 D H = rowElementary x0 D := by
      cases D with
      | zero => simp [elementaryOfCorner, rowElementary]
      | succ D =>
        have hem : (Finset.univ : Finset (Fin 0)).powersetCard (D+1) = ∅ :=
          Finset.powersetCard_eq_empty.mpr (by simp)
        simp only [elementaryOfCorner, rowElementary, hem, Finset.sum_empty]
    simp_rw [he]
    have hc : (fun x : Fin 0 → ℝ => F (fun i => rowElementary x (orders i))) =
        (fun _ : Fin 0 → ℝ => F (fun i => rowElementary x0 (orders i))) := by
      funext x
      rw [Subsingleton.elim x x0]
    rw [hc]
    simp
  | succ n =>
    let f : CauchyMoments.HermitianMatrix (n+1) → ℝ :=
      fun A => F (fun i => rowElementary (cauchySpectrumRow A) (orders i))
    have hf : Measurable f := by
      apply hF.comp
      apply Measurable.of_eval
      intro i
      have he : Measurable (fun x : Fin (n+1) → ℝ => rowElementary x (orders i)) := by
        unfold rowElementary
        fun_prop
      exact he.comp (measurable_cauchySpectrumRow _)
    have hclass : CauchyMoments.HermitianClassFunction f := by
      intro U A
      simp only [f, cauchySpectrumRow_conjugate]
    have hi := integral_huaPickrellMatrixLaw_classStatistic_labeled s hs n f hf hclass
    have hcorner (H : InfiniteHermitian) :
        f (cauchyCorner (n+1) H) = F (fun i => elementaryOfCorner (n+1) (orders i) H) := by
      have he : cauchySpectrumRow (cauchyCorner (n+1) H) = cornerSpectrumRow (n+1) H := by
        exact congrArg (fun A : OV.MatrixModel.Hermitian (n+1) => (OV.MatrixModel.eigenvalues A).x)
          ((JointMoments.cauchyHermitianEquiv (n+1)).apply_symm_apply (hermitianCorner (n+1) H))
      simp only [f, he, ← elementaryOfCorner_eq_rowElementary_spectrum]
    have hdiag (x : Fin (n+1) → ℝ) :
        f (CauchyMoments.hermitianDiagonal x) = F (fun i => rowElementary x (orders i)) := by
      simp only [f, rowElementary_cauchySpectrumRow_diagonal]
    simpa only [hcorner, hdiag] using hi

/-- The finite vector form, retaining order zero through the requested order. -/
theorem integral_elementaryOfCorner_finVector_labeled
    (s : ℝ) (hs : -(1/2 : ℝ) < s) (N D : ℕ)
    (F : (Fin (D+1) → ℝ) → ℝ) (hF : Measurable F) :
    (∫ H, F (fun j : Fin (D+1) => elementaryOfCorner N j.val H)
      ∂(huaPickrellMatrixLaw s hs).toMeasure) =
    ∫ x : Fin N → ℝ, F (fun j : Fin (D+1) => rowElementary x j.val)
      ∂huaPickrellLabeledLaw N s :=
  integral_elementaryOfCorner_vector_labeled s hs N (fun j : Fin (D+1) => j.val) F hF

end
end ExchangeableArrays
