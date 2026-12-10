import JointMoments.ISDENonpositiveMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Finset.Max

/-! The conditional independent product identity in equation (24) of
arXiv:2005.13961v2. The products below use actual diagonal entries of a
single coherent infinite Hermitian matrix. -/

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
open OV.MatrixModel OrbitalBetaRandomEntire OrbitalBetaRandomEntire.FiniteMatrix
open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations ISDE.Approximation

namespace JointMoments
noncomputable section

local instance (priority := 2000) measurableHermitianForConditionalProductMoment (N : ℕ) : MeasurableSpace (Hermitian N) :=
  Subtype.instMeasurableSpace

/-- Finite product Fubini gives the exact power of the conditional mean. -/
theorem conditionalDiagonalKernel_integral_product (n : ℕ) (ω : Omega) :
    (∫ x : Row (n + 1), ∏ i, x i ∂conditionalDiagonalKernel n ω) = ω.gamma1 ^ (n + 1) := by
  rw [conditionalDiagonalKernel_apply,
    integral_fintype_prod_eq_pow (fun x : ℝ => x), integral_id_finiteDiagonalLaw,
    Fintype.card_fin]

/-- A finite product is dominated by the sum of the corresponding full
powers. This elementary bound is enough for its Pearson integrability. -/
theorem abs_product_le_sum_absPow {N : ℕ} (hN : 0 < N) (x : Row N) :
    |∏ i, x i| ≤ ∑ i, |x i| ^ N := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin N => |x i|)
    Finset.univ_nonempty
  calc
    |∏ i, x i| = ∏ i, |x i| := Finset.abs_prod _ _
    _ ≤ ∏ _ : Fin N, |x j| := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
      (fun i hi => hmax i hi)
    _ = |x j| ^ N := by simp
    _ ≤ ∑ i, |x i| ^ N := Finset.single_le_sum (f := fun i : Fin N => |x i| ^ N)
      (fun i _ => pow_nonneg (abs_nonneg _) _) hj

/-- Common full-order absolute moments make a finite coordinate product
integrable, without any independence hypothesis. -/
theorem integrable_coordinate_product {N : ℕ} (hN : 0 < N) (μ : Measure (Row N))
    (hI : ∀ i : Fin N, Integrable (fun x : Row N => |x i| ^ N) μ) :
    Integrable (fun x : Row N => ∏ i, x i) μ := by
  refine (integrable_finsetSum Finset.univ (fun i _ => hI i)).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using abs_product_le_sum_absPow hN x

/-- Every actual diagonal-prefix product is integrable up to the Pearson
moment threshold, as required before mixing the conditional identity. -/
theorem integrable_huaPickrellDiagonal_prefix_product {s : ℝ}
    {hs : -(1 / 2 : ℝ) < s} {P : ProbabilityMeasure InfiniteHermitian}
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure)
    (n : ℕ) (hn : (n + 1 : ℕ) < 2 * s + 1) :
    Integrable (fun x : Row (n + 1) => ∏ i, x i)
      ((P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates n)) := by
  apply integrable_coordinate_product (Nat.succ_pos n)
  intro i
  have hi := integrable_absRpow_pearsonIV s (n + 1 : ℕ) hs (by positivity) hn
  rw [← map_huaPickrellDiagonal_prefix_coordinate hP n i] at hi
  have hj := hi.comp_measurable (measurable_pi_apply i)
  simpa only [Function.comp_def, Real.rpow_natCast] using hj

/-- Equation (24): the conditional product of actual independent diagonal
entries integrates to the corresponding power of the boundary mean. -/
theorem integral_gamma1_pow_eq_diagonal_prefix_product {s : ℝ}
    {hs : -(1 / 2 : ℝ) < s} {P : ProbabilityMeasure InfiniteHermitian}
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure)
    (n : ℕ) (hn : (n + 1 : ℕ) < 2 * s + 1) :
    let μInf := ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
      (by rw [Complex.ofReal_re]; linarith)
    Integrable (fun ω => ω.gamma1 ^ (n + 1)) μInf.toMeasure ∧
      (∫ ω, ω.gamma1 ^ (n + 1) ∂μInf.toMeasure) =
        ∫ x : Row (n + 1), ∏ i, x i
          ∂((P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates n)) := by
  dsimp only
  let μInf := ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
    (by rw [Complex.ofReal_re]; linarith)
  have hi := integrable_huaPickrellDiagonal_prefix_product hP n hn
  rw [huaPickrellDiagonal_prefix_eq_conditionalMixture hP n,
    Measure.comp_eq_comp_const_apply] at hi
  have hiMean := hi.integral_comp
  have hEq := ProbabilityTheory.Kernel.integral_comp hi
  simp only [Kernel.const_apply, conditionalDiagonalKernel_integral_product] at hiMean hEq
  refine ⟨hiMean, ?_⟩
  rw [huaPickrellDiagonal_prefix_eq_conditionalMixture hP n,
    Measure.comp_eq_comp_const_apply]
  exact hEq.symm

/-- The same conditional identity written directly on the single infinite
Hermitian matrix, rather than its finite-prefix pushforward. -/
theorem integral_gamma1_pow_eq_matrix_diagonal_product {s : ℝ}
    {hs : -(1 / 2 : ℝ) < s} {P : ProbabilityMeasure InfiniteHermitian}
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure)
    (n : ℕ) (hn : (n + 1 : ℕ) < 2 * s + 1) :
    let μInf := ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
      (by rw [Complex.ofReal_re]; linarith)
    Integrable (fun ω => ω.gamma1 ^ (n + 1)) μInf.toMeasure ∧
      Integrable (fun A => ∏ i : Fin (n + 1), infiniteRealDiagonal A i.val) P.toMeasure ∧
      (∫ ω, ω.gamma1 ^ (n + 1) ∂μInf.toMeasure) =
        ∫ A, ∏ i : Fin (n + 1), infiniteRealDiagonal A i.val ∂P.toMeasure := by
  obtain ⟨hγ, he⟩ := integral_gamma1_pow_eq_diagonal_prefix_product hP n hn
  have hi := integrable_huaPickrellDiagonal_prefix_product hP n hn
  have hi' := (hi.comp_measurable (measurable_initialCoordinates n)).comp_measurable
    measurable_infiniteRealDiagonal
  have hprod : Measurable (fun x : Row (n + 1) => ∏ i, x i) := by fun_prop
  have hseq : Measurable (fun d : ℕ → ℝ => ∏ i : Fin (n + 1), d i.val) := by fun_prop
  rw [integral_map (measurable_initialCoordinates n).aemeasurable hprod.aestronglyMeasurable] at he
  change (∫ ω : Omega, ω.gamma1 ^ (n + 1) ∂_) =
    ∫ d : ℕ → ℝ, ∏ i : Fin (n + 1), d i.val ∂(P.toMeasure.map infiniteRealDiagonal) at he
  rw [integral_map measurable_infiniteRealDiagonal.aemeasurable hseq.aestronglyMeasurable] at he
  exact ⟨hγ, hi', he⟩

/-- Equation (24) with the literal first 2h actual diagonal entries. -/
theorem integral_gamma1_evenPow_eq_matrix_diagonal_product (s : ℝ) (h : ℕ)
    (hs : -(1 / 2 : ℝ) < s) (hh : 0 < h) (hhs : (h : ℝ) < s + 1 / 2)
    (P : ProbabilityMeasure InfiniteHermitian)
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure) :
    let μInf := ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
      (by rw [Complex.ofReal_re]; linarith)
    Integrable (fun ω => ω.gamma1 ^ (2 * h)) μInf.toMeasure ∧
      Integrable (fun A => ∏ i : Fin (2 * h), infiniteRealDiagonal A i.val) P.toMeasure ∧
      (∫ ω, ω.gamma1 ^ (2 * h) ∂μInf.toMeasure) =
        ∫ A, ∏ i : Fin (2 * h), infiniteRealDiagonal A i.val ∂P.toMeasure := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * h ≠ 0)
  rw [hn]
  apply integral_gamma1_pow_eq_matrix_diagonal_product hP n
  have he : ((n + 1 : ℕ) : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hn.symm
  linarith

/-- The principal even moment of the exact configuration law equals the
product moment of the first 2h actual matrix diagonals. -/
theorem principalEvenMoment_eq_matrix_diagonal_product (s : ℝ) (h : ℕ)
    (hs : -(1 / 2 : ℝ) < s) (hh : 0 < h) (hhs : (h : ℝ) < s + 1 / 2)
    (P : ProbabilityMeasure InfiniteHermitian)
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure) :
    Integrable (fun C : Configuration => C.principalValue ^ (2 * h))
      (huaPickrellConfiguration s hs).toMeasure ∧
      Integrable (fun A => ∏ i : Fin (2 * h), infiniteRealDiagonal A i.val) P.toMeasure ∧
      principalEvenMoment (huaPickrellConfiguration s hs) h =
        ∫ A, ∏ i : Fin (2 * h), infiniteRealDiagonal A i.val ∂P.toMeasure := by
  obtain ⟨hγ, hprod, he⟩ := integral_gamma1_evenPow_eq_matrix_diagonal_product s h hs hh hhs P hP
  have hf : Measurable (fun u : ℝ => u ^ (2 * h)) := by fun_prop
  refine ⟨?_, hprod, ?_⟩
  · have hfc := (hf.comp Configuration.measurable_principalValue).aestronglyMeasurable
      (μ := (huaPickrellConfiguration s hs).toMeasure)
    change Integrable (fun C : Configuration => C.principalValue ^ (2 * h))
      ((realBoundaryEquilibrium s hs).toMeasure.map configurationFromISDE)
    apply (integrable_map_measure hfc measurable_configurationFromISDE.aemeasurable).mpr
    apply hγ.congr
    filter_upwards [ae_principalValue_boundary_gamma1 s hs] with ω hω
    exact congrArg (fun u : ℝ => u ^ (2 * h)) hω.symm
  · unfold principalEvenMoment
    rw [integral_principalValue_huaPickrellConfiguration s hs hf]
    exact he

end
end JointMoments
