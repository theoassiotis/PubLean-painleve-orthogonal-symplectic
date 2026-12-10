module

public import ExchangeableArrays.Section2Statements
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Analysis.SpecialFunctions.Choose

/-! The finite conditional-expectation identity for subset averages. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace ExchangeableArrays

noncomputable section

/-- Permutations of the first `N` labels act transitively on subsets of a fixed size. -/
theorem exists_prefixPermutation {N : ℕ} (s t : Finset ℕ)
    (hs : s ⊆ Finset.range N) (ht : t ⊆ Finset.range N) (hc : s.card = t.card) :
    ∃ σ : Equiv.Perm ℕ, FixesFrom N σ ∧ s.map σ.toEmbedding = t := by
  classical
  let e := s.equivOfCardEq hc
  let f : s → {i : ℕ // i < N} := fun x => ⟨x, Finset.mem_range.mp (hs x.property)⟩
  let g : s → {i : ℕ // i < N} := fun x =>
    ⟨e x, Finset.mem_range.mp (ht (e x).property)⟩
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair f g
    (fun x y h => Subtype.ext (congrArg (fun z : {i : ℕ // i < N} => z.val) h))
    (fun x y h => e.injective (Subtype.ext
      (congrArg (fun z : {i : ℕ // i < N} => z.val) h)))
  let σ := ρ.extendDomain (Equiv.refl {i : ℕ // i < N})
  refine ⟨σ, ?_, Finset.eq_of_subset_of_card_le ?_ (by simp [hc])⟩
  · intro i hi
    exact Equiv.Perm.extendDomain_apply_not_subtype _ _ (by omega)
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have h := congrArg Subtype.val (hρ ⟨j, hj⟩)
    have hσ : σ j = (e ⟨j, hj⟩ : ℕ) := by
      change ρ.extendDomain (Equiv.refl {i : ℕ // i < N}) j = _
      rw [Equiv.Perm.extendDomain_apply_subtype (p := fun i : ℕ => i < N)
        ρ (Equiv.refl _) (b := j) (Finset.mem_range.mp (hs hj))]
      exact h
    exact hσ ▸ (e ⟨j, hj⟩).property

private theorem coordinate_map {k : ℕ} (a : Array k ℝ) (s : Finset ℕ)
    (σ : Equiv.Perm ℕ) :
    coordinate (relabel σ.toEmbedding a) s = coordinate a (s.map σ.toEmbedding) := by
  classical
  unfold coordinate
  split_ifs with h h' h'
  · rfl
  · exact False.elim (h' (by simpa using h))
  · exact False.elim (h (by simpa using h'))
  · rfl

theorem measurable_uStatistic {k : ℕ} (d N : ℕ) :
    Measurable (uStatistic (k := k) d N) := by
  classical
  unfold uStatistic subsetSum coordinate
  fun_prop

private theorem uStatistic_relabel {k : ℕ} (d N : ℕ) (a : Array k ℝ)
    (σ : Equiv.Perm ℕ) (hσ : FixesFrom N σ) :
    uStatistic d N (relabel σ.toEmbedding a) = uStatistic d N a := by
  classical
  have hr : (Finset.range N).map σ.toEmbedding = Finset.range N :=
    Finset.map_perm (fun i hi => Finset.mem_range.mpr (by
      by_contra hn
      have h := hσ i (by omega)
      exact hi h))
  have hp := Finset.powersetCard_map σ.toEmbedding d (Finset.range N)
  rw [hr] at hp
  unfold uStatistic subsetSum
  congr 1
  conv_rhs => rw [hp]
  simp only [Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => coordinate_map a s σ

theorem measurable_uStatistic_exchangeableAt {k : ℕ} (d N : ℕ) :
    Measurable[exchangeableAt N] (uStatistic (k := k) d N) := by
  intro s hs
  refine ⟨measurable_uStatistic d N hs, fun σ hσ => ?_⟩
  ext a
  change uStatistic d N (relabel σ.toEmbedding a) ∈ s ↔ uStatistic d N a ∈ s
  rw [uStatistic_relabel d N a σ hσ]

private theorem integrable_coordinate_of_card_eq {k N : ℕ}
    {μ : Measure (Array k ℝ)} (hμ : IsExchangeable μ) (J : Index k)
    (hJ : J.val ⊆ Finset.range N) (hInt : Integrable (fun a => a J) μ)
    (s : Finset ℕ) (hs : s ∈ (Finset.range N).powersetCard J.val.card) :
    Integrable (fun a => coordinate a s) μ := by
  obtain ⟨hsN, hsc⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨σ, hσ, he⟩ := exists_prefixPermutation J.val s hJ hsN hsc.symm
  have hp : MeasurePreserving (relabel σ.toEmbedding) μ μ :=
    ⟨measurable_relabel _, hμ N σ hσ⟩
  have hc : (fun a => coordinate a s) = (fun a => a J) ∘ relabel σ.toEmbedding := by
    funext a
    have hvalid : 0 < s.card ∧ s.card ≤ k := hsc ▸ J.property
    simp only [coordinate, dite_eq_left hvalid, Function.comp_def, relabel]
    congr 1
    exact Subtype.ext he.symm
  rw [hc]
  exact hp.integrable_comp_of_integrable hInt

theorem integrable_uStatistic {k N : ℕ} {μ : Measure (Array k ℝ)}
    (hμ : IsExchangeable μ) (J : Index k) (hJ : J.val ⊆ Finset.range N)
    (hInt : Integrable (fun a => a J) μ) : Integrable (uStatistic J.val.card N) μ := by
  exact (integrable_finsetSum _ (fun s hs =>
    integrable_coordinate_of_card_eq hμ J hJ hInt s hs)).div_const _

/-- An event invariant under the prefix permutations gives the same integral
for every subset coordinate of the reference cardinality. -/
theorem setIntegral_uStatistic {k N : ℕ} {μ : Measure (Array k ℝ)}
    (hμ : IsExchangeable μ) (J : Index k) (hJ : J.val ⊆ Finset.range N)
    (hInt : Integrable (fun a => a J) μ) {A : Set (Array k ℝ)}
    (hA : MeasurableSet[exchangeableAt N] A) :
    (∫ a in A, uStatistic J.val.card N a ∂μ) = ∫ a in A, a J ∂μ := by
  classical
  have hiEq (s : Finset ℕ) (hs : s ∈ (Finset.range N).powersetCard J.val.card) :
      (∫ a in A, coordinate a s ∂μ) = ∫ a in A, a J ∂μ := by
    obtain ⟨hsN, hsc⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨σ, hσ, he⟩ := exists_prefixPermutation J.val s hJ hsN hsc.symm
    have hp : MeasurePreserving (relabel σ.toEmbedding) μ μ :=
      ⟨measurable_relabel _, hμ N σ hσ⟩
    have hpre : relabel σ.toEmbedding ⁻¹' A = A := hA.2 σ hσ
    have hmap : Measure.map (relabel σ.toEmbedding) (μ.restrict A) = μ.restrict A := by
      calc
        _ = Measure.map (relabel σ.toEmbedding)
          (μ.restrict (relabel σ.toEmbedding ⁻¹' A)) := by rw [hpre]
        _ = (Measure.map (relabel σ.toEmbedding) μ).restrict A :=
          (Measure.restrict_map hp.measurable hA.1).symm
        _ = _ := by rw [hp.map_eq]
    have hi := integral_map (μ := μ.restrict A) hp.measurable.aemeasurable
      (measurable_pi_apply J).aestronglyMeasurable
    rw [hmap] at hi
    have hc : (fun a => coordinate a s) = (fun a => a J) ∘ relabel σ.toEmbedding := by
      funext a
      have hvalid : 0 < s.card ∧ s.card ≤ k := hsc ▸ J.property
      simp only [coordinate, dite_eq_left hvalid, Function.comp_def, relabel]
      congr 1
      exact Subtype.ext he.symm
    rw [hc]
    exact hi.symm
  unfold uStatistic subsetSum
  rw [integral_div, integral_finsetSum _ (fun s hs =>
    (integrable_coordinate_of_card_eq hμ J hJ hInt s hs).integrableOn)]
  rw [Finset.sum_congr rfl hiEq]
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by
    exact_mod_cast Nat.choose_ne_zero (by simpa using Finset.card_le_card hJ))

/-- The finite-level identity of Proposition 2.7. -/
theorem uStatistic_ae_eq_condExp : UStatisticCondExp := by
  intro k μ _ hμ N J hJ hInt
  exact ae_eq_condExp_of_forall_setIntegral_eq (exchangeableAt_le N) hInt
    (fun _ _ _ => (integrable_uStatistic hμ J hJ hInt).integrableOn)
    (fun _ hA _ => setIntegral_uStatistic hμ J hJ hInt hA)
    (measurable_uStatistic_exchangeableAt J.val.card N).aestronglyMeasurable

/-- Express the printed scaling as a scalar multiple of the binomial average. -/
theorem scaledUStatistic_eq_mul_uStatistic {k d N : ℕ} (hdN : d ≤ N)
    (a : Array k ℝ) :
    scaledUStatistic d N a =
      ((d.factorial : ℝ) * (N.choose d : ℝ) / (N : ℝ)^d) * uStatistic d N a := by
  have hc : (N.choose d : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hdN
  unfold scaledUStatistic uStatistic
  field_simp

/-- The two normalisations in Proposition 2.7 have ratio tending to one. -/
theorem tendsto_factorial_mul_choose_div_pow (d : ℕ) :
    Tendsto (fun N : ℕ => (d.factorial : ℝ) * (N.choose d : ℝ) / (N : ℝ)^d)
      atTop (𝓝 1) := by
  have hz : ∀ᶠ N : ℕ in atTop, (N : ℝ)^d ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact pow_ne_zero _ (by exact_mod_cast (show N ≠ 0 by omega))
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial d)
  convert h using 1
  funext N
  simp [Nat.descFactorial_eq_factorial_mul_choose]

end
end ExchangeableArrays
