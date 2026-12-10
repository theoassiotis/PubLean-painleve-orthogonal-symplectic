import JointMoments.ISDEMatrix
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset

/-! The exchangeability step in (25) of arXiv:2005.13961v2, p. 25.
Each nonempty subset of the same size has the law of an initial sum,
by an actual permutation of a finite diagonal prefix. -/

open MeasureTheory OrbitalBeta.Foundations
open scoped BigOperators

namespace JointMoments

noncomputable section

local instance (priority := 2000) measurableHermitianForSubsetMoments (N : ℕ) :
    MeasurableSpace (OV.MatrixModel.Hermitian N) := Subtype.instMeasurableSpace

private theorem exists_perm_map_castLE {m k : ℕ} (hk : k ≤ m)
    (S : Finset (Fin m)) (hS : S.card = k) :
    ∃ σ : Equiv.Perm (Fin m), (Finset.univ.map (Fin.castLEEmb hk)).map σ.toEmbedding = S := by
  classical
  let T := Finset.univ.map (Fin.castLEEmb hk)
  have hT : T.card = k := by simp [T]
  let e : T ≃ S := (Finset.equivFinOfCardEq hT).trans (Finset.equivFinOfCardEq hS).symm
  refine ⟨e.extendSubtype, ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact Equiv.extendSubtype_mem e j hj
  · intro hi
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
    apply Finset.mem_map.mpr
    refine ⟨j, j.property, ?_⟩
    exact (Equiv.extendSubtype_apply_of_mem e j j.property).trans (congrArg Subtype.val hj)

/-- The sum over any `n+1` members of an exchangeable diagonal prefix
has the finite rank-`n+1` Hua–Pickrell trace law. -/
theorem map_huaPickrellDiagonal_subset_sum {s : ℝ} {hs : -(1 / 2 : ℝ) < s}
    {P : ProbabilityMeasure OV.MatrixModel.InfiniteHermitian}
    (hP : ∀ m : ℕ, P.toMeasure.map (OV.MatrixModel.corner (m + 1)) =
      (huaPickrellCorner s hs m).toMeasure)
    {m n : ℕ} (S : Finset (Fin (m + 1))) (hS : S.card = n + 1) :
    ((P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates m)).map
        (fun x => ∑ j ∈ S, x j) = (huaPickrell (n + 1) s).map traceSum := by
  classical
  have hle : n + 1 ≤ m + 1 := by
    simpa only [hS, Fintype.card_fin] using Finset.card_le_univ S
  obtain ⟨σ, hσ⟩ := exists_perm_map_castLE hle S hS
  let ρ := P.toMeasure.map infiniteRealDiagonal
  let μ := ρ.map (initialCoordinates m)
  let f : Row (m + 1) → ℝ := fun x => ∑ j : Fin (n + 1), x (Fin.castLE hle j)
  let perm : Row (m + 1) → Row (m + 1) := fun x => x ∘ σ
  have hf : Measurable f := by unfold f; fun_prop
  have hperm : Measurable perm := by unfold perm; fun_prop
  have he : (fun x : Row (m + 1) => ∑ j ∈ S, x j) = f ∘ perm := by
    funext x
    rw [← hσ, Finset.sum_map, Finset.sum_map]
    rfl
  have hprefix : f ∘ (initialCoordinates m) = (traceSum (N := n + 1)) ∘ (initialCoordinates n) := rfl
  have ht : Measurable (traceSum (N := n + 1)) := by unfold traceSum; fun_prop
  change μ.map _ = _
  rw [he, ← Measure.map_map hf hperm]
  rw [show μ.map perm = μ from huaPickrellDiagonal_exchangeable_prefix hP m σ]
  change (ρ.map (initialCoordinates m)).map f = _
  rw [Measure.map_map hf (measurable_initialCoordinates m), hprefix,
    ← Measure.map_map ht (measurable_initialCoordinates n)]
  exact map_huaPickrellDiagonal_traceSum hP n

/-- The expectation is constant on each cardinality class of the
alternating subset sum in (25). -/
theorem integral_huaPickrellDiagonal_subset_pow {s : ℝ} {hs : -(1 / 2 : ℝ) < s}
    {P : ProbabilityMeasure OV.MatrixModel.InfiniteHermitian}
    (hP : ∀ m : ℕ, P.toMeasure.map (OV.MatrixModel.corner (m + 1)) =
      (huaPickrellCorner s hs m).toMeasure)
    {m n : ℕ} (S : Finset (Fin (m + 1))) (hS : S.card = n + 1) (h : ℕ) :
    (∫ x, (∑ j ∈ S, x j) ^ (2 * h)
      ∂((P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates m))) =
        traceEvenMoment (n + 1) s h := by
  have hmeas : Measurable (fun x : Row (m + 1) => ∑ j ∈ S, x j) := by fun_prop
  have ht : Measurable (traceSum (N := n + 1)) := by unfold traceSum; fun_prop
  have hpow : Measurable (fun y : ℝ => y ^ (2 * h)) := by fun_prop
  have he := congrArg (fun μ : Measure ℝ => ∫ y, y ^ (2 * h) ∂μ)
    (map_huaPickrellDiagonal_subset_sum hP S hS)
  rw [integral_map hmeas.aemeasurable hpow.aestronglyMeasurable,
    integral_map ht.aemeasurable hpow.aestronglyMeasurable] at he
  exact he

end
end JointMoments
