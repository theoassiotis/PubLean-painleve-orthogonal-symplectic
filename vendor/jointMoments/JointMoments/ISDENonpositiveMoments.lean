import JointMoments.ISDEMatrix
import JointMoments.ConfigurationLimit
import JointMoments.ConditionalAverages
import JointMoments.IntensityVarianceMoment
import OrbitalBeta.Foundations.DiagonalMoments
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The conditional independent diagonal laws in Lemma 2.12 and their
application to the nonpositive parameter range of Proposition 2.10. -/

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology ProbabilityTheory
open OV.MatrixModel OrbitalBetaRandomEntire OrbitalBetaRandomEntire.FiniteMatrix
open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations ISDE.Approximation

namespace JointMoments
noncomputable section

local instance measurableHermitianForNonpositiveMoments (N : ℕ) :
    MeasurableSpace (Hermitian N) := Subtype.instMeasurableSpace

private def rowDiagonalKernel (n : ℕ) : Kernel (OrbitalBeta.Draft.Row (n + 1)) (Row (n + 1)) :=
  ((matrixOrbitalKernel (n + 1)).comap toTuple (measurable_toTuple _)).map realDiagonal

private theorem rowDiagonalKernel_comp (n : ℕ) (ρ : Measure (OrbitalBeta.Draft.Row (n + 1))) :
    rowDiagonalKernel n ∘ₘ ρ = (ISDE.haarSpectralMixture n ρ).map realDiagonal := by
  unfold rowDiagonalKernel ISDE.haarSpectralMixture
  rw [Measure.bind_map (measurable_toTuple _).aemeasurable (Kernel.aemeasurable _)]
  change (((matrixOrbitalKernel (n + 1)).comap toTuple (measurable_toTuple _)).map realDiagonal) ∘ₘ ρ =
    (((matrixOrbitalKernel (n + 1)).comap toTuple (measurable_toTuple _)) ∘ₘ ρ).map realDiagonal
  exact (Measure.map_comp ρ _ (measurable_realDiagonal _)).symm

/-- The conditional law of the entire actual finite diagonal prefix. -/
def conditionalDiagonalKernel (n : ℕ) : Kernel Omega (Row (n + 1)) :=
  rowDiagonalKernel n ∘ₖ ISDE.boundaryDACorner n

/-- Given the boundary, every finite actual diagonal prefix is a repeated
product of the same scalar diagonal law. -/
theorem conditionalDiagonalKernel_apply (n : ℕ) (ω : Omega) :
    conditionalDiagonalKernel n ω =
      Measure.pi (fun _ : Fin (n + 1) => finiteDiagonalLaw thetaOne ω) := by
  rw [conditionalDiagonalKernel, Kernel.comp_apply]
  rw [rowDiagonalKernel_comp, ISDE.haarSpectralMixture_boundary_map_diagonal]

/-- The exact conditional i.i.d. mixture identity for actual matrix diagonals. -/
theorem huaPickrellCorner_diagonal_eq_conditionalMixture (s : ℝ)
    (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    (huaPickrellCorner s hs n).toMeasure.map realDiagonal =
      conditionalDiagonalKernel n ∘ₘ
        (ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
          (by rw [Complex.ofReal_re]; linarith)).toMeasure := by
  rw [conditionalDiagonalKernel, ← Measure.comp_assoc,
    ISDE.huaPickrellBoundaryEquilibrium_marginal, rowDiagonalKernel_comp]
  rfl

/-- The same conditional product mixture describes prefixes of a single
infinite matrix with the prescribed invariant corners. -/
theorem huaPickrellDiagonal_prefix_eq_conditionalMixture {s : ℝ}
    {hs : -(1 / 2 : ℝ) < s} {P : ProbabilityMeasure InfiniteHermitian}
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure)
    (n : ℕ) :
    (P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates n) =
      conditionalDiagonalKernel n ∘ₘ
        (ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
          (by rw [Complex.ofReal_re]; linarith)).toMeasure := by
  rw [map_initial_infiniteDiagonal hP n, huaPickrellCorner_diagonal_eq_conditionalMixture]

instance conditionalDiagonalKernel_isMarkov (n : ℕ) : IsMarkovKernel (conditionalDiagonalKernel n) where
  isProbabilityMeasure ω := by rw [conditionalDiagonalKernel_apply]; infer_instance

/-- The centered conditional bound with the exact boundary mean and variance. -/
theorem conditionalDiagonalKernel_centeredAverage (n : ℕ) (ω : Omega) (p : ℝ)
    (hp : 0 ≤ p) (hp2 : p ≤ 2) :
    Integrable (fun x : Row (n + 1) => |normalizedTrace x - ω.gamma1| ^ p)
      (conditionalDiagonalKernel n ω) ∧
      (∫ x : Row (n + 1), |normalizedTrace x - ω.gamma1| ^ p ∂conditionalDiagonalKernel n ω) ≤
        (ω.delta / ((n + 1 : ℕ) : ℝ)) ^ (p / 2) := by
  rw [conditionalDiagonalKernel_apply]
  have h := centeredAverage_rpow_le (Nat.succ_pos n) p hp hp2
    (finiteDiagonalLaw thetaOne ω).toProbabilityMeasure (memLp_two_id_finiteDiagonalLaw thetaOne ω)
  simpa only [Measure.coe_toProbabilityMeasure, integral_id_finiteDiagonalLaw,
    variance_id_finiteDiagonalLaw, thetaOne, div_one] using h

/-- Integrating the centered conditional Jensen bound gives the precise
power-of-rank decay from Lemma 2.12. -/
theorem integrable_centeredAverage_conditionalJoint (μ : ProbabilityMeasure Omega)
    (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp2 : p ≤ 2)
    (hδ : Integrable (fun ω : Omega => ω.delta ^ (p / 2)) μ.toMeasure) :
    Integrable (fun z : Omega × Row (n + 1) => |normalizedTrace z.2 - z.1.gamma1| ^ p)
      (μ.toMeasure ⊗ₘ conditionalDiagonalKernel n) ∧
      (∫ z : Omega × Row (n + 1), |normalizedTrace z.2 - z.1.gamma1| ^ p
        ∂(μ.toMeasure ⊗ₘ conditionalDiagonalKernel n)) ≤
        (∫ ω, ω.delta ^ (p / 2) ∂μ.toMeasure) / (((n + 1 : ℕ) : ℝ) ^ (p / 2)) := by
  let F : Omega × Row (n + 1) → ℝ := fun z => |normalizedTrace z.2 - z.1.gamma1| ^ p
  have hT : Measurable (normalizedTrace (N := n + 1)) := by
    unfold normalizedTrace traceSum
    fun_prop
  have hF : Measurable F :=
    (Real.continuous_rpow_const hp).measurable.comp
      (continuous_abs.measurable.comp
        ((hT.comp measurable_snd).sub (measurable_gamma1.comp measurable_fst)))
  have hF0 (z : Omega × Row (n + 1)) : 0 ≤ F z := Real.rpow_nonneg (abs_nonneg _) _
  have hbound (ω : Omega) :
      (∫ x, F (ω, x) ∂conditionalDiagonalKernel n ω) ≤
        ω.delta ^ (p / 2) / (((n + 1 : ℕ) : ℝ) ^ (p / 2)) := by
    simpa only [F, Real.div_rpow (omega_delta_nonneg ω) (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity) (p / 2)] using
      (conditionalDiagonalKernel_centeredAverage n ω p hp hp2).2
  have hB : Integrable (fun ω : Omega => ω.delta ^ (p / 2) /
      (((n + 1 : ℕ) : ℝ) ^ (p / 2))) μ.toMeasure := hδ.div_const _
  have hI : Integrable (fun ω => ∫ x, F (ω, x) ∂conditionalDiagonalKernel n ω) μ.toMeasure :=
    hB.mono_nonneg (hF.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
      (Eventually.of_forall fun ω => integral_nonneg fun x => hF0 (ω, x))
      (Eventually.of_forall hbound)
  have hInt : Integrable F (μ.toMeasure ⊗ₘ conditionalDiagonalKernel n) := by
    apply (Measure.integrable_compProd_iff hF.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun ω => (conditionalDiagonalKernel_centeredAverage n ω p hp hp2).1
    · simpa only [Real.norm_of_nonneg (hF0 _)] using hI
  refine ⟨hInt, ?_⟩
  rw [Measure.integral_compProd hInt, ← integral_div]
  exact integral_mono hI hB hbound

/-- The subadditive absolute power is Hölder with constant one. -/
theorem abs_absRpow_sub_le (a b p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    abs (|a| ^ p - |b| ^ p) ≤ |a - b| ^ p := by
  have hab : |a| ^ p ≤ |a - b| ^ p + |b| ^ p := by
    calc
      _ ≤ (|a - b| + |b|) ^ p := Real.rpow_le_rpow (abs_nonneg _)
        (by simpa only [sub_add_cancel] using abs_add_le (a - b) b) hp
      _ ≤ _ := Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp hp1
  have hba : |b| ^ p ≤ |a - b| ^ p + |a| ^ p := by
    have := abs_add_le (b - a) a
    rw [sub_add_cancel, abs_sub_comm] at this
    exact (Real.rpow_le_rpow (abs_nonneg _) this hp).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp hp1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Integrable conditional means and conditional variance powers imply
low absolute-moment convergence for the actual conditional mixtures. -/
theorem tendsto_absRpow_conditionalMixture (μ : ProbabilityMeasure Omega)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hγ : Integrable (fun ω : Omega => |ω.gamma1| ^ p) μ.toMeasure)
    (hδ : Integrable (fun ω : Omega => ω.delta ^ (p / 2)) μ.toMeasure) :
    (∀ n : ℕ, Integrable (fun x : Row (n + 1) => |normalizedTrace x| ^ p)
      (conditionalDiagonalKernel n ∘ₘ μ.toMeasure)) ∧
      Tendsto (fun n : ℕ => ∫ x : Row (n + 1), |normalizedTrace x| ^ p
        ∂(conditionalDiagonalKernel n ∘ₘ μ.toMeasure)) atTop
        (𝓝 (∫ ω, |ω.gamma1| ^ p ∂μ.toMeasure)) := by
  let J (n : ℕ) := μ.toMeasure ⊗ₘ conditionalDiagonalKernel n
  have hT (n : ℕ) : Measurable (normalizedTrace (N := n + 1)) := by
    unfold normalizedTrace traceSum
    fun_prop
  have hpow : Measurable (fun x : ℝ => |x| ^ p) :=
    (Real.continuous_rpow_const hp.le).measurable.comp continuous_abs.measurable
  have hraw (n : ℕ) : Measurable (fun x : Row (n + 1) => |normalizedTrace x| ^ p) :=
    hpow.comp (hT n)
  have hγJ (n : ℕ) : Integrable (fun z : Omega × Row (n + 1) => |z.1.gamma1| ^ p) (J n) := by
    have hmp : MeasurePreserving (Prod.fst : Omega × Row (n + 1) → Omega) (J n) μ.toMeasure :=
      ⟨measurable_fst, Measure.fst_compProd _ _⟩
    exact hmp.integrable_comp_of_integrable hγ
  have herror (n : ℕ) := integrable_centeredAverage_conditionalJoint μ n p hp.le (by linarith) hδ
  have hrawJ (n : ℕ) : Integrable (fun z : Omega × Row (n + 1) => |normalizedTrace z.2| ^ p) (J n) := by
    refine ((herror n).1.add (hγJ n)).mono_nonneg ((hraw n).comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _) ?_
    exact Eventually.of_forall fun z => by
      change |normalizedTrace z.2| ^ p ≤ |normalizedTrace z.2 - z.1.gamma1| ^ p + |z.1.gamma1| ^ p
      have h := abs_absRpow_sub_le (normalizedTrace z.2) z.1.gamma1 p hp.le hp1
      have hle := (le_abs_self (|normalizedTrace z.2| ^ p - |z.1.gamma1| ^ p)).trans h
      linarith
  have hI (n : ℕ) : Integrable (fun x : Row (n + 1) => |normalizedTrace x| ^ p)
      (conditionalDiagonalKernel n ∘ₘ μ.toMeasure) :=
    (Measure.integrable_compProd_snd_iff (hraw n).aestronglyMeasurable).mp (hrawJ n)
  have hγint (n : ℕ) : (∫ z : Omega × Row (n + 1), |z.1.gamma1| ^ p ∂J n) =
      ∫ ω, |ω.gamma1| ^ p ∂μ.toMeasure := by
    have he := integral_map measurable_fst.aemeasurable
      (hpow.comp measurable_gamma1).aestronglyMeasurable (μ := J n)
    rw [← Measure.fst, Measure.fst_compProd] at he
    exact he.symm
  have hrawint (n : ℕ) : (∫ z : Omega × Row (n + 1), |normalizedTrace z.2| ^ p ∂J n) =
      ∫ x : Row (n + 1), |normalizedTrace x| ^ p ∂(conditionalDiagonalKernel n ∘ₘ μ.toMeasure) := by
    have he := integral_map measurable_snd.aemeasurable (hraw n).aestronglyMeasurable (μ := J n)
    rw [← Measure.snd, Measure.snd_compProd] at he
    exact he.symm
  have hdiff (n : ℕ) :
      |(∫ x : Row (n + 1), |normalizedTrace x| ^ p ∂(conditionalDiagonalKernel n ∘ₘ μ.toMeasure)) -
        (∫ ω, |ω.gamma1| ^ p ∂μ.toMeasure)| ≤
        (∫ ω, ω.delta ^ (p / 2) ∂μ.toMeasure) / (((n + 1 : ℕ) : ℝ) ^ (p / 2)) := by
    rw [← hrawint n, ← hγint n, ← integral_sub (hrawJ n) (hγJ n)]
    apply abs_integral_le_integral_abs.trans
    exact (integral_mono ((hrawJ n).sub (hγJ n)).abs (herror n).1
      (fun z => abs_absRpow_sub_le _ _ p hp.le hp1)).trans (herror n).2
  refine ⟨hI, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => by simpa only [Real.norm_eq_abs] using hdiff n)
  apply tendsto_const_nhds.div_atTop
  apply (tendsto_rpow_atTop (show 0 < p / 2 by linarith)).comp
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

/-- The integrable first absolute moment omitted in the printed Lemma 2.12
makes the conditional mean integrable even when p is below one. -/
theorem integrable_gamma1_absRpow_of_conditionalFirst (μ : ProbabilityMeasure Omega)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hFirst : Integrable (fun x : Row 1 => |normalizedTrace x| ^ p)
      (conditionalDiagonalKernel 0 ∘ₘ μ.toMeasure))
    (hδ : Integrable (fun ω : Omega => ω.delta ^ (p / 2)) μ.toMeasure) :
    Integrable (fun ω : Omega => |ω.gamma1| ^ p) μ.toMeasure := by
  let J := μ.toMeasure ⊗ₘ conditionalDiagonalKernel 0
  have hT : Measurable (normalizedTrace (N := 1)) := by unfold normalizedTrace traceSum; fun_prop
  have hpow : Measurable (fun x : ℝ => |x| ^ p) :=
    (Real.continuous_rpow_const hp.le).measurable.comp continuous_abs.measurable
  have hFirstJ : Integrable (fun z : Omega × Row 1 => |normalizedTrace z.2| ^ p) J :=
    (Measure.integrable_compProd_snd_iff (hpow.comp hT).aestronglyMeasurable).mpr hFirst
  have herror := (integrable_centeredAverage_conditionalJoint μ 0 p hp.le (by linarith) hδ).1
  have hγJ : Integrable (fun z : Omega × Row 1 => |z.1.gamma1| ^ p) J := by
    refine (hFirstJ.add herror).mono_nonneg
      ((hpow.comp measurable_gamma1).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _) ?_
    exact Eventually.of_forall fun z => by
      change |z.1.gamma1| ^ p ≤ |normalizedTrace z.2| ^ p + |normalizedTrace z.2 - z.1.gamma1| ^ p
      have h := abs_absRpow_sub_le (normalizedTrace z.2) z.1.gamma1 p hp.le hp1
      have hl := (neg_le_abs (|normalizedTrace z.2| ^ p - |z.1.gamma1| ^ p)).trans h
      linarith
  have hmap : Integrable (fun ω : Omega => |ω.gamma1| ^ p) (J.map Prod.fst) :=
    (integrable_map_measure (hpow.comp measurable_gamma1).aestronglyMeasurable
      measurable_fst.aemeasurable).mpr hγJ
  rw [← Measure.fst, Measure.fst_compProd] at hmap
  exact hmap

/-- Lemma 2.12 in the range needed for nonpositive s, with the explicit
integrable first-moment hypothesis and the exact independent fibers. -/
theorem conditional_absRpow_moment_transfer (μ : ProbabilityMeasure Omega)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hFirst : Integrable (fun x : Row 1 => |normalizedTrace x| ^ p)
      (conditionalDiagonalKernel 0 ∘ₘ μ.toMeasure))
    (hδ : Integrable (fun ω : Omega => ω.delta ^ (p / 2)) μ.toMeasure) :
    Integrable (fun ω : Omega => |ω.gamma1| ^ p) μ.toMeasure ∧
      (∀ n : ℕ, Integrable (fun x : Row (n + 1) => |normalizedTrace x| ^ p)
        (conditionalDiagonalKernel n ∘ₘ μ.toMeasure)) ∧
      Tendsto (fun n : ℕ => ∫ x : Row (n + 1), |normalizedTrace x| ^ p
        ∂(conditionalDiagonalKernel n ∘ₘ μ.toMeasure)) atTop
        (𝓝 (∫ ω, |ω.gamma1| ^ p ∂μ.toMeasure)) := by
  have hγ := integrable_gamma1_absRpow_of_conditionalFirst μ p hp hp1 hFirst hδ
  exact ⟨hγ, tendsto_absRpow_conditionalMixture μ p hp hp1 hγ hδ⟩

/-- Averaging the actual conditional diagonals has precisely the spectral
normalized-trace law, by equation (16). -/
theorem conditionalMixture_map_normalizedTrace (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    (conditionalDiagonalKernel n ∘ₘ
      (ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
        (by rw [Complex.ofReal_re]; linarith)).toMeasure).map normalizedTrace =
      (huaPickrell (n + 1) s).map normalizedTrace := by
  obtain ⟨P, hP⟩ := exists_huaPickrell_matrix_law s hs
  rw [← huaPickrellDiagonal_prefix_eq_conditionalMixture hP n]
  let g : ℝ → ℝ := fun t => t / ((n + 1 : ℕ) : ℝ)
  have hg : Measurable g := by unfold g; fun_prop
  have hsum : Measurable (traceSum (N := n + 1)) := by unfold traceSum; fun_prop
  have he := congrArg (fun m : Measure ℝ => m.map g) (map_huaPickrellDiagonal_traceSum hP n)
  rw [Measure.map_map hg hsum, Measure.map_map hg hsum] at he
  exact he

/-- The rank-one Pearson moment supplies the first-sample hypothesis in
the corrected conditional Lemma 2.12. -/
theorem integrable_first_conditionalMixture_absRpow (s p : ℝ)
    (hs : -(1 / 2 : ℝ) < s) (hp : 0 ≤ p) (hps : p < 2 * s + 1) :
    Integrable (fun x : Row 1 => |normalizedTrace x| ^ p)
      (conditionalDiagonalKernel 0 ∘ₘ
        (ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
          (by rw [Complex.ofReal_re]; linarith)).toMeasure) := by
  let μ := ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
    (by rw [Complex.ofReal_re]; linarith)
  have hT : Measurable (normalizedTrace (N := 1)) := by unfold normalizedTrace traceSum; fun_prop
  have hPearson : (conditionalDiagonalKernel 0 ∘ₘ μ.toMeasure).map normalizedTrace = pearsonIV s := by
    rw [conditionalMixture_map_normalizedTrace s hs 0]
    have he : normalizedTrace (N := 1) = fun x : Row 1 => x 0 := by
      funext x
      simp [normalizedTrace, traceSum]
    rw [he, map_huaPickrell_one_eq_pearsonIV]
  have hi : Integrable (fun y : ℝ => |y| ^ p)
      ((conditionalDiagonalKernel 0 ∘ₘ μ.toMeasure).map normalizedTrace) := by
    rw [hPearson]
    exact integrable_absRpow_pearsonIV s p hs hp hps
  exact hi.comp_measurable hT

/-- Proposition 2.10 for nonpositive s. The intensity estimate supplies
the conditional variance power, and Pearson supplies the first moment. -/
theorem tendsto_normalizedTrace_absRpow_gamma1_of_nonpos (s h : ℝ)
    (hs : -(1 / 2 : ℝ) < s) (hs0 : s ≤ 0) (hh : 0 ≤ h) (hhs : h < s + 1 / 2) :
    let μInf := ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
      (by rw [Complex.ofReal_re]; linarith)
    Integrable (fun ω => |ω.gamma1| ^ (2 * h)) μInf.toMeasure ∧
      Tendsto (fun n : ℕ =>
        ∫ x, |normalizedTrace x| ^ (2 * h) ∂huaPickrell (n + 1) s) atTop
        (𝓝 (∫ ω, |ω.gamma1| ^ (2 * h) ∂μInf.toMeasure)) := by
  dsimp only
  let μInf := ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
    (by rw [Complex.ofReal_re]; linarith)
  by_cases hh0 : h = 0
  · subst h
    have (n : ℕ) : IsProbabilityMeasure (huaPickrell (n + 1) s) :=
      huaPickrellFiniteLaw _ s (Nat.succ_pos n) hs
    constructor
    · simp
    · simp
  have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hh0)
  have hδ : Integrable (fun ω : Omega => ω.delta ^ h) μInf.toMeasure := by
    apply integrable_delta_rpow_of_determinantal hs hhpos (by linarith) (by linarith)
    · exact ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith)
    · exact ISDE.ae_huaPickrellBoundaryEquilibrium_gaussianRemainder_zero (s : ℂ)
        (by rw [Complex.ofReal_re]; linarith)
  have hp : 0 < 2 * h := by positivity
  have hp1 : 2 * h ≤ 1 := by linarith
  have hδ' : Integrable (fun ω : Omega => ω.delta ^ ((2 * h) / 2)) μInf.toMeasure := by
    simpa only [mul_div_cancel_left₀ h (by norm_num : (2 : ℝ) ≠ 0)] using hδ
  obtain ⟨hγ, hI, ht⟩ := conditional_absRpow_moment_transfer μInf (2 * h) hp hp1
    (integrable_first_conditionalMixture_absRpow s (2 * h) hs hp.le (by linarith)) hδ'
  have hRpow : Measurable (fun t : ℝ => |t| ^ (2 * h)) :=
    (Real.continuous_rpow_const hp.le).measurable.comp continuous_abs.measurable
  have hT (n : ℕ) : Measurable (normalizedTrace (N := n + 1)) := by
    unfold normalizedTrace traceSum
    fun_prop
  have he (n : ℕ) :
      (∫ x : Row (n + 1), |normalizedTrace x| ^ (2 * h)
        ∂(conditionalDiagonalKernel n ∘ₘ μInf.toMeasure)) =
      ∫ x : Row (n + 1), |normalizedTrace x| ^ (2 * h) ∂huaPickrell (n + 1) s := by
    have hm := conditionalMixture_map_normalizedTrace s hs n
    have hi := congrArg (fun m : Measure ℝ => ∫ t, |t| ^ (2 * h) ∂m) hm
    rw [integral_map (hT n).aemeasurable hRpow.aestronglyMeasurable,
      integral_map (hT n).aemeasurable hRpow.aestronglyMeasurable] at hi
    exact hi
  exact ⟨hγ, ht.congr' (Eventually.of_forall fun n => he n)⟩


/-- The nonpositive-s trace moment convergence on the exact configuration
carrier of Definition 1.1. -/
theorem tendsto_normalizedTrace_absRpow_configuration_of_nonpos (s h : ℝ)
    (hs : -(1 / 2 : ℝ) < s) (hs0 : s ≤ 0) (hh : 0 ≤ h) (hhs : h < s + 1 / 2) :
    let μ := huaPickrellConfiguration s hs
    Integrable (fun C => |C.principalValue| ^ (2 * h)) μ.toMeasure ∧
      Tendsto (fun n : ℕ => ∫ x, |normalizedTrace x| ^ (2 * h) ∂huaPickrell (n + 1) s)
        atTop (𝓝 (principalRpowMoment μ h)) := by
  let f := fun u : ℝ => |u| ^ (2 * h)
  have hf : Measurable f :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ 2 * h)).measurable.comp continuous_abs.measurable
  obtain ⟨hi, ht⟩ := tendsto_normalizedTrace_absRpow_gamma1_of_nonpos s h hs hs0 hh hhs
  have hfc := (hf.comp Configuration.measurable_principalValue).aestronglyMeasurable
    (μ := (huaPickrellConfiguration s hs).toMeasure)
  constructor
  · change Integrable (fun C => f C.principalValue)
      ((realBoundaryEquilibrium s hs).toMeasure.map configurationFromISDE)
    apply (integrable_map_measure hfc measurable_configurationFromISDE.aemeasurable).mpr
    apply hi.congr
    filter_upwards [ae_principalValue_boundary_gamma1 s hs] with ω hω
    exact congrArg f hω.symm
  · change Tendsto _ _ (𝓝 (∫ C, f C.principalValue ∂(huaPickrellConfiguration s hs).toMeasure))
    rw [integral_principalValue_huaPickrellConfiguration s hs hf]
    exact ht

end
end JointMoments
