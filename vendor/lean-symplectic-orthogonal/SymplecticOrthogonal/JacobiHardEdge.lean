module

public import SymplecticOrthogonal.JacobiCountBounds
public import SymplecticOrthogonal.JacobiCountPartition
import SymplecticOrthogonal.JacobiWindowMoments
import SymplecticOrthogonal.JointCountMoments

/-! The ordered Jacobi hard-edge limit from the joint compact-window counts. -/

open Filter MeasureTheory Set InverseWishart
open scoped Topology

public noncomputable section

namespace SymplecticOrthogonal

private theorem tendsto_jacobiFactorialTest_borel_all (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {W : Set Positive} (hW : IsCompact W)
    (r : ℕ) (φ : (Fin r → Positive) → ℝ) (hφ : Measurable φ) (hA : ∀ x, ‖φ x‖ ≤ 1)
    (hs : Function.support φ ⊆ univ.pi (fun _ => W)) :
    Tendsto (fun N : ℕ => ∫ x, Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x)
      ∂jacobiLaw N a b) atTop (𝓝 (∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure)) := by
  cases r with
  | zero =>
    let z : Fin 0 → Positive := Fin.elim0
    have hfinite {N : ℕ} (x : Fin N → ℝ) : Draft.finiteFactorialTest φ x = φ z := by
      simp only [Draft.finiteFactorialTest, Finset.univ_unique, Finset.sum_singleton,
        Fin.forall_fin_zero, dite_true]
      exact congrArg φ (Subsingleton.elim _ _)
    have hinfinite (ω : Omega) : quarterBesselFactorialTest φ ω = φ z := by
      simp only [quarterBesselFactorialTest, factorialTest, tsum_fintype, Finset.univ_unique,
        Finset.sum_singleton, Function.comp_apply, Fin.forall_fin_zero, dite_true]
      exact congrArg φ (Subsingleton.elim _ _)
    have (N : ℕ) : IsProbabilityMeasure (jacobiLaw N a b) :=
      jacobi_isProbability N a b (by linarith) hb
    simp_rw [hfinite, hinfinite, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul]
    exact tendsto_const_nhds
  | succ r =>
    exact tendsto_jacobiFactorialTest_borel a b ha hb hν r hφ hA
      (isCompact_univ_pi fun _ => hW) hs

/-- Joint count probabilities for disjoint windows at the Jacobi hard edge. -/
theorem jacobiDisjointWindowCountConvergence : JacobiDisjointWindowCountConvergence := by
  intro a b ν ha hb hν m s hsm hd δ R hδ _ hsR A
  have ha' : -1 < a := by linarith
  have (N : ℕ) : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha' hb
  let X (N : ℕ) (x : Fin N → ℝ) (i : Fin m) :=
    jacobiWindowCount (s i) (fun j => (N : ℝ) ^ 2 * x j)
  let Y (ω : Omega) (i : Fin m) := ({j : ℕ | besselPoint ω j ∈ s i} : Set ℕ).ncard
  have hX (N : ℕ) : Measurable (X N) := Measurable.of_eval fun i => by
    simp only [X, jacobiWindowCount_eq_ncard]
    exact measurable_ncard_preimages (fun j => (measurable_pi_apply j).const_mul _) (hsm i)
  have hY : Measurable Y := Measurable.of_eval fun i =>
    measurable_ncard_preimages (fun j => (measurable_pi_apply j).comp measurable_besselPoint) (hsm i)
  let μ (N : ℕ) : ProbabilityMeasure (Fin N → ℝ) := ⟨jacobiLaw N a b, inferInstance⟩
  let μX (N : ℕ) := (μ N).map (X N)
  let νY := ν.map Y
  let W : Set Positive := Subtype.val ⁻¹' Icc δ R
  have hW : IsCompact W :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' isCompact_Icc (by
      intro x hx
      exact ⟨⟨x, hδ.trans_le hx.1⟩, rfl⟩)
  have hWs (i : Fin m) : Subtype.val ⁻¹' s i ⊆ W := fun _ h => Ioc_subset_Icc_self (hsR i h)
  have hXeq (N : ℕ) (hN : 0 < N) (k : Fin m → ℕ) :
      (fun x => Draft.finiteFactorialTest (windowFactorialTest s k) (((N : ℝ) ^ 2) • x))
        =ᵐ[jacobiLaw N a b] mixedCountMoment k ∘ X N := by
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    exact finiteFactorialTest_windowFactorialTest hd k _ (fun j => mul_pos (sq_pos_of_pos hN') (hx.2 j))
  have hYeq (k : Fin m → ℕ) :
      quarterBesselFactorialTest (windowFactorialTest s k) =ᵐ[ν.toMeasure] mixedCountMoment k ∘ Y := by
    filter_upwards [ae_alphaPlus_pos_of_isBesselLaw ha' hν, ae_tendsto_besselPoint_atTop ha' hν]
      with ω hp ht
    exact quarterBesselFactorialTest_windowFactorialTest hd k ω hp fun i =>
      (finite_sublevel_of_tendsto_atTop ht R).subset fun _ hj => (hsR i hj).2
  have hMX (N : ℕ) (k : Fin m → ℕ) : AEStronglyMeasurable (mixedCountMoment k)
      (μX N).toMeasure := (measurable_of_countable _).aestronglyMeasurable
  have hMY (k : Fin m → ℕ) : AEStronglyMeasurable (mixedCountMoment k) νY.toMeasure :=
    (measurable_of_countable _).aestronglyMeasurable
  have hIX (N : ℕ) (k : Fin m → ℕ) :
      (∫ n, mixedCountMoment k n ∂(μX N).toMeasure) =
        ∫ x, (mixedCountMoment k ∘ X N) x ∂jacobiLaw N a b :=
    integral_map (hX N).aemeasurable (hMX N k)
  have hIY (k : Fin m → ℕ) :
      (∫ n, mixedCountMoment k n ∂νY.toMeasure) = ∫ ω, (mixedCountMoment k ∘ Y) ω ∂ν.toMeasure :=
    integral_map hY.aemeasurable (hMY k)
  obtain ⟨C, hC, hfin, hlim⟩ := compactWindow_factorial_bound a b ha hb hν hW
  have hμmom : ∀ᶠ N in atTop, ∀ k, Integrable (mixedCountMoment k) (μX N).toMeasure ∧
      (∫ n, mixedCountMoment k n ∂(μX N).toMeasure) ≤ C ^ (∑ i, k i) := by
    filter_upwards [hfin, eventually_gt_atTop (0 : ℕ)] with N hfin hN k
    obtain ⟨hI, hB⟩ := hfin _ _ (measurable_windowFactorialTest hsm k)
      (norm_windowFactorialTest_le_one s k) (windowFactorialTest_support s k hWs)
    refine ⟨(integrable_map_measure (hMX N k) (hX N).aemeasurable).2
      (hI.congr (hXeq N hN k)), ?_⟩
    rw [hIX, ← integral_congr_ae (hXeq N hN k)]
    exact (le_abs_self _).trans hB
  have hνmom (k : Fin m → ℕ) : Integrable (mixedCountMoment k) νY.toMeasure ∧
      (∫ n, mixedCountMoment k n ∂νY.toMeasure) ≤ C ^ (∑ i, k i) := by
    obtain ⟨hI, hB⟩ := hlim _ _ (measurable_windowFactorialTest hsm k)
      (norm_windowFactorialTest_le_one s k) (windowFactorialTest_support s k hWs)
    refine ⟨(integrable_map_measure (hMY k) hY.aemeasurable).2 (hI.congr (hYeq k)), ?_⟩
    rw [hIY, ← integral_congr_ae (hYeq k)]
    exact (le_abs_self _).trans hB
  have hM (k : Fin m → ℕ) : Tendsto (fun N => ∫ n, mixedCountMoment k n ∂(μX N).toMeasure)
      atTop (𝓝 (∫ n, mixedCountMoment k n ∂νY.toMeasure)) := by
    rw [hIY, ← integral_congr_ae (hYeq k)]
    refine (tendsto_jacobiFactorialTest_borel_all a b ha hb hν hW _ _
      (measurable_windowFactorialTest hsm k) (norm_windowFactorialTest_le_one s k)
      (windowFactorialTest_support s k hWs)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [hIX, integral_congr_ae (hXeq N hN k)]
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have ht := tendsto_jointCount_measure_of_moments μX νY C hC hμmom hνmom hM A
  simp_rw [measureReal_def, show ∀ N, (μX N).toMeasure A =
      (jacobiLaw N a b) (X N ⁻¹' A) from fun N => (μ N).map_apply' (hX N).aemeasurable hA,
    show νY.toMeasure A = ν.toMeasure (Y ⁻¹' A) from ν.map_apply' hY.aemeasurable hA] at ht
  exact ht

theorem jacobiTruncatedCountConvergence : JacobiTruncatedCountConvergence :=
  jacobiTruncatedCountConvergence_of_disjointWindowCounts jacobiDisjointWindowCountConvergence

/-- The scaled increasing Jacobi points converge to the quarter-scale Bessel points. -/
theorem jacobiOrderedHardEdge : JacobiOrderedHardEdge :=
  jacobiOrderedHardEdge_of_truncatedCountConvergence jacobiTruncatedCountConvergence

end SymplecticOrthogonal
