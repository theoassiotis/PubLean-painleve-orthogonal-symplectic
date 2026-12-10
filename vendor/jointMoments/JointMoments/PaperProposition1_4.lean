import JointMoments.ConditionalProductMoment
import JointMoments.ExchangeableSubsetMoments
import JointMoments.PaperFinite
import JointMoments.Polarization

/-! The moment identity of Proposition 1.4, by the conditional product
(24), the exchangeability and counting in (25), and polarization (26). -/

open MeasureTheory OrbitalBeta.Foundations OV.MatrixModel
open scoped BigOperators

namespace JointMoments

noncomputable section

local instance (priority := 2000) measurableHermitianForProposition1_4 (N : ℕ) :
    MeasurableSpace (Hermitian N) := Subtype.instMeasurableSpace

theorem integrable_evenTrace {N : ℕ} (hN : 0 < N) (s : ℝ) (h : ℕ)
    (hs : -(1 / 2 : ℝ) < s) (hhs : (h : ℝ) < s + 1 / 2) :
    Integrable (fun x : Row N => traceSum x ^ (2 * h)) (huaPickrell N s) := by
  have he (x : Row N) : |traceSum x| ^ (2 * (h : ℝ)) = traceSum x ^ (2 * h) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast,
      Even.pow_abs ⟨h, two_mul h⟩]
  have hh : -(1 / 2 : ℝ) < (h : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) h]
  simpa only [he] using (proposition2_7 N s (h : ℝ) hN hs hh hhs).2.1

private theorem diagonalProduct_polarized_expectation {s : ℝ} {hs : -(1 / 2 : ℝ) < s}
    {P : ProbabilityMeasure InfiniteHermitian}
    (hP : ∀ n : ℕ, P.toMeasure.map (corner (n + 1)) = (huaPickrellCorner s hs n).toMeasure)
    (m h : ℕ) (hm : m + 1 = 2 * h) (hhs : (h : ℝ) < s + 1 / 2) :
    ((m + 1).factorial : ℝ) * (∫ x : Row (m + 1), ∏ i, x i
      ∂((P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates m))) =
      ∑ k ∈ Finset.Icc 1 (m + 1),
        (-1 : ℝ) ^ (m + 1 - k) * ((m + 1).choose k : ℝ) * traceEvenMoment k s h := by
  classical
  let μ := (P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates m)
  let U : Finset (Fin (m + 1)) := Finset.univ
  let f := fun (S : Finset (Fin (m + 1))) (x : Row (m + 1)) => (∑ j ∈ S, x j) ^ (m + 1)
  let c := fun k : ℕ => (-1 : ℝ) ^ (m + 1 - k)
  have hI (S : Finset (Fin (m + 1))) : Integrable (f S) μ := by
    by_cases hZero : S = ∅
    · subst S
      simp [f]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hZero : S.card ≠ 0)
    let g := fun x : Row (m + 1) => ∑ j ∈ S, x j
    have hg : Measurable g := by unfold g; fun_prop
    have ht : Measurable (traceSum (N := n + 1)) := by unfold traceSum; fun_prop
    have hp : Measurable (fun y : ℝ => y ^ (2 * h)) := by fun_prop
    have hFinite := integrable_evenTrace (Nat.succ_pos n) s h hs hhs
    have hMap := (integrable_map_measure hp.aestronglyMeasurable ht.aemeasurable).mpr hFinite
    rw [← map_huaPickrellDiagonal_subset_sum hP S hn] at hMap
    simpa only [f, g, hm, Function.comp_def] using hMap.comp_measurable hg
  let value := fun k : ℕ => if k = 0 then 0 else c k * traceEvenMoment k s h
  have hClass (S : Finset (Fin (m + 1))) :
      c S.card * (∫ x, f S x ∂μ) = value S.card := by
    by_cases hZero : S = ∅
    · subst S
      simp [value, f]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hZero : S.card ≠ 0)
    have hPow : ∫ x, f S x ∂μ = ∫ x : Row (m + 1), (∑ j ∈ S, x j) ^ (2 * h) ∂μ := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
        congrArg (fun p : ℕ => (∑ j ∈ S, x j) ^ p) hm)
    rw [hPow, integral_huaPickrellDiagonal_subset_pow hP S hn]
    simp [value, hn]
  have hCard (k : ℕ) :
      (U.powerset.filter fun S => S.card = k) = U.powersetCard k := by
    ext S
    simp
  have hMaps : ∀ S ∈ U.powerset, S.card ∈ Finset.Icc 0 (m + 1) := by
    intro S hS
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S⟩
  change ((m + 1).factorial : ℝ) * (∫ x : Row (m + 1), ∏ i, x i ∂μ) = _
  calc
    _ = ∫ x : Row (m + 1), ((m + 1).factorial : ℝ) * ∏ i, x i ∂μ :=
      (integral_const_mul _ _).symm
    _ = ∫ x : Row (m + 1), ∑ S ∈ U.powerset, c S.card * f S x ∂μ := by
      exact integral_congr_ae (Filter.Eventually.of_forall polarization_finite_tuple)
    _ = ∑ S ∈ U.powerset, value S.card := by
      rw [integral_finsetSum _ (fun S _ => (hI S).const_mul _)]
      exact Finset.sum_congr rfl fun S _ => (integral_const_mul _ _).trans (hClass S)
    _ = ∑ k ∈ Finset.Icc 0 (m + 1), ((m + 1).choose k : ℝ) * value k := by
      rw [← Finset.sum_fiberwise_of_maps_to' hMaps value]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hCard k, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
      simp [U]
    _ = _ := by
      have hsubset : Finset.Icc 1 (m + 1) ⊆ Finset.Icc 0 (m + 1) := by
        intro k hk
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hk).2⟩
      rw [← Finset.sum_subset hsubset (by
        intro k hk hk'
        have hZero : k = 0 := by
          simp only [Finset.mem_Icc] at hk hk'
          omega
        simp [value, hZero])]
      apply Finset.sum_congr rfl
      intro k hk
      have hn : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp only [value, if_neg hn, c]
      ring

/-- Formula (5) of Proposition 1.4, for every law of Definition 1.1. -/
theorem proposition1_4_moment_formula (s : ℝ) (h : ℕ) (μ : ProbabilityMeasure Configuration)
    (hh : 0 < h) (hhs : (h : ℝ) - 1 / 2 < s) (hμ : IsHuaPickrellPointLaw s μ) :
    Integrable (fun C => C.principalValue ^ (2 * h)) μ.toMeasure ∧
      principalEvenMoment μ h =
        (1 / ((2 * h).factorial : ℝ)) * ∑ k ∈ Finset.Icc 1 (2 * h),
          (-1 : ℝ) ^ (2 * h - k) * ((2 * h).choose k : ℝ) * traceEvenMoment k s h := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hs : -(1 / 2 : ℝ) < s := by linarith
  have hhs' : (h : ℝ) < s + 1 / 2 := by linarith
  have hUnique := (configurationLawFromISDE_spec (realBoundaryEquilibrium s hs)
    (ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith))
    (ae_isde_strict_cutoff_tendsto_gamma1 s hs)).2.1
  have he : μ = huaPickrellConfiguration s hs := hUnique μ hμ
  subst μ
  obtain ⟨P, hP⟩ := exists_huaPickrell_matrix_law s hs
  obtain ⟨hi, _, hProd⟩ := principalEvenMoment_eq_matrix_diagonal_product s h hs hh hhs' P hP
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * h ≠ 0)
  have hprefix : (∫ x : Row (m + 1), ∏ i, x i
      ∂((P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates m))) =
      ∫ A, ∏ i : Fin (m + 1), infiniteRealDiagonal A i.val ∂P.toMeasure := by
    have hprod : Measurable (fun x : Row (m + 1) => ∏ i, x i) := by fun_prop
    have hseq : Measurable (fun d : ℕ → ℝ => ∏ i : Fin (m + 1), d i.val) := by fun_prop
    rw [integral_map (measurable_initialCoordinates m).aemeasurable hprod.aestronglyMeasurable]
    change (∫ d : ℕ → ℝ, ∏ i : Fin (m + 1), d i.val ∂(P.toMeasure.map infiniteRealDiagonal)) = _
    exact integral_map measurable_infiniteRealDiagonal.aemeasurable hseq.aestronglyMeasurable
  have hb := diagonalProduct_polarized_expectation hP m h hm.symm hhs'
  have hm' : 2 * h = m + 1 := hm
  rw [hprefix, ← hm', ← hProd] at hb
  refine ⟨hi, ?_⟩
  rw [← hb]
  field_simp

end
end JointMoments
