module

public import ExchangeableArrays.MatrixLimits
public import ExchangeableArrays.DisjointMoments
public import ExchangeableArrays.BlockCounting
public import ExchangeableArrays.BlockExpansion

/-! Integer corner moments, assembled from disjoint block factorisation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ENNReal

namespace ExchangeableArrays

noncomputable section

/-- The minor-array statistic is independent of its ambient order once the
subset size is within that order. -/
theorem scaledElementaryOfCorner_eq_scaledUStatistic_of_le {k d : ℕ}
    (hd : 0 < d) (hdk : d ≤ k) (N : ℕ) (H : InfiniteHermitian) :
    scaledElementaryOfCorner N d H = scaledUStatistic d N (minorArray k H) := by
  unfold scaledElementaryOfCorner scaledUStatistic subsetSum
  rw [elementaryOfCorner_eq_sum_principalMinor]
  congr 1
  apply Finset.sum_congr rfl
  intro J hJ
  have hcard : J.card = d := (Finset.mem_powersetCard.mp hJ).2
  unfold coordinate
  rw [dite_eq_left (show 0 < J.card ∧ J.card ≤ k by omega)]
  rfl

/-- The invariant conditional mean computed in any sufficiently large minor
array agrees with the matrix limit. -/
theorem condLimit_minorArray_prefix_ae_eq_symmetricLimit {μ : Measure InfiniteHermitian}
    [IsProbabilityMeasure μ] (hμ : IsPermutationInvariant μ) {k d : ℕ}
    (hd : 0 < d) (hdk : d ≤ k) {p : ℝ} (hp : 1 ≤ p)
    (hdet : MemLp (fun H => (corner d H).det.re) (ENNReal.ofReal p) μ) :
    (fun H => condLimit (μ.map (minorArray k)) (prefixIndex hd hdk) (minorArray k H))
      =ᵐ[μ] symmetricLimit μ d := by
  let I : Index k := prefixIndex hd hdk
  have hI : MemLp (fun a : Array k ℝ => a I) (ENNReal.ofReal p) (μ.map (minorArray k)) := by
    apply (memLp_map_measure_iff (measurable_pi_apply I).aestronglyMeasurable
      (measurable_minorArray k).aemeasurable).mpr
    simpa only [Function.comp_def, minorArray, I, prefixIndex, principalMinor_range] using hdet
  have ha := (proposition2_7 k (μ.map (minorArray k))
    (isExchangeable_map_minorArray k hμ) I p hp hI).1
  have hcard : I.val.card = d := by simp [I, prefixIndex]
  rw [hcard] at ha
  have hpull := ae_of_ae_map (measurable_minorArray k).aemeasurable ha
  have hmatrix := (scaledElementaryOfCorner_convergence hμ d hd p hp hdet).1
  filter_upwards [hpull, hmatrix] with H hH hM
  have hA : Tendsto (fun N => scaledElementaryOfCorner N d H) atTop
      (𝓝 (condLimit (μ.map (minorArray k)) I (minorArray k H))) := by
    simpa only [← scaledElementaryOfCorner_eq_scaledUStatistic_of_le hd hdk] using hH
  exact tendsto_nhds_unique hA hM

/-- Disjoint blocks realise the integer moments of the matrix limits. -/
theorem matrix_disjoint_moment_identity {μ : Measure InfiniteHermitian}
    [IsProbabilityMeasure μ] (hμ : IsPermutationInvariant μ)
    {l : ℕ} (d r : Fin l → ℕ) (hd : ∀ j, 0 < d j)
    (hr : 0 < ∑ j, r j)
    (hdet : ∀ j, MemLp (fun H => (corner (d j) H).det.re) (∑ j, (r j : ℝ≥0∞)) μ)
    (K : (Σ j : Fin l, Fin (r j)) → Finset ℕ)
    (hK : ∀ i, (K i).card = d i.1)
    (hdisj : Pairwise (fun i j => Disjoint (K i) (K j))) :
    Integrable (fun H => ∏ j, symmetricLimit μ (d j) H ^ r j) μ ∧
    Integrable (fun H => ∏ i, principalMinor (K i) H) μ ∧
    (∫ H, ∏ j, symmetricLimit μ (d j) H ^ r j ∂μ) =
      ∫ H, ∏ i, principalMinor (K i) H ∂μ := by
  classical
  let k := Finset.univ.sup d
  have hdk (j : Fin l) : d j ≤ k := Finset.le_sup (Finset.mem_univ j)
  let I (j : Fin l) : Index k := prefixIndex (hd j) (hdk j)
  let J (i : Σ j : Fin l, Fin (r j)) : Index k :=
    ⟨K i, by rw [hK i]; exact ⟨hd i.1, hdk i.1⟩⟩
  let ν := μ.map (minorArray k)
  have hI (j : Fin l) : MemLp (fun a : Array k ℝ => a (I j)) (∑ j, (r j : ℝ≥0∞)) ν := by
    apply (memLp_map_measure_iff (measurable_pi_apply (I j)).aestronglyMeasurable
      (measurable_minorArray k).aemeasurable).mpr
    simpa only [Function.comp_def, minorArray, I, prefixIndex, principalMinor_range] using hdet j
  have hCard (i : Σ j : Fin l, Fin (r j)) : (J i).val.card = (I i.1).val.card := by
    simp only [J, I, prefixIndex, Finset.card_range, hK]
  obtain ⟨hleft, hright, heq⟩ := proposition2_9 k l ν
    (isExchangeable_map_minorArray k hμ) I r hr hI J hdisj hCard
  have hreal : (1 : ℝ) ≤ (∑ j, r j : ℕ) := by exact_mod_cast hr
  have hbridge (j : Fin l) :
      (fun H => condLimit ν (I j) (minorArray k H)) =ᵐ[μ] symmetricLimit μ (d j) := by
    apply condLimit_minorArray_prefix_ae_eq_symmetricLimit hμ (hd j) (hdk j) hreal
    rw [ENNReal.ofReal_natCast, Nat.cast_sum]
    exact hdet j
  have hleftEq : (fun H => ∏ j, condLimit ν (I j) (minorArray k H) ^ r j) =ᵐ[μ]
      (fun H => ∏ j, symmetricLimit μ (d j) H ^ r j) := by
    filter_upwards [ae_all_iff.mpr hbridge] with H hH
    exact Finset.prod_congr rfl (fun j _ => congrArg (fun x : ℝ => x ^ r j) (hH j))
  have hLeftInt := (hleft.comp_aemeasurable (measurable_minorArray k).aemeasurable).congr hleftEq
  have hRightInt : Integrable (fun H => ∏ i, principalMinor (K i) H) μ :=
    hright.comp_aemeasurable (measurable_minorArray k).aemeasurable
  refine ⟨hLeftInt, hRightInt, ?_⟩
  rw [← integral_congr_ae hleftEq]
  rw [← integral_map (measurable_minorArray k).aemeasurable hleft.aestronglyMeasurable]
  change (∫ a, ∏ j, condLimit ν (I j) a ^ r j ∂ν) =
    ∫ H, ∏ i, minorArray k H (J i) ∂μ
  rw [← integral_map (measurable_minorArray k).aemeasurable hright.aestronglyMeasurable]
  exact heq

/-- Principal minors of a fixed size inherit the corner's Lᵖ moment. -/
theorem memLp_principalMinor_of_card {μ : Measure InfiniteHermitian}
    [IsProbabilityMeasure μ] (hμ : IsPermutationInvariant μ) {q : ℝ≥0∞}
    {d : ℕ} (s : Finset ℕ) (hs : s.card = d)
    (hdet : MemLp (fun H => (corner d H).det.re) q μ) :
    MemLp (principalMinor s) q μ := by
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (Finset.range d ∪ s)
  obtain ⟨σ, hσ, hmap⟩ := exists_prefixPermutation (Finset.range d) s
    (Finset.subset_union_left.trans hN) (Finset.subset_union_right.trans hN)
    (by simpa using hs.symm)
  have hp : MeasurePreserving (matrixRelabel σ) μ μ :=
    ⟨measurable_matrixRelabel σ, hμ N σ hσ⟩
  have heq : principalMinor s = (fun H => (corner d H).det.re) ∘ matrixRelabel σ := by
    funext H
    rw [Function.comp_apply, ← principalMinor_range, principalMinor_matrixRelabel, hmap]
  rw [heq]
  exact hdet.comp_measurePreserving hp

/-- A finite product of elementary corner functions is integrable whenever
every principal-minor term in its finite expansion is integrable. -/
theorem integrable_prod_elementaryOfCorner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure InfiniteHermitian} (d : ι → ℕ)
    (hInt : ∀ K : ι → Finset ℕ, (∀ i, (K i).card = d i) →
      Integrable (fun H => ∏ i, principalMinor (K i) H) μ) (N : ℕ) :
    Integrable (fun H => ∏ i, elementaryOfCorner N (d i) H) μ := by
  classical
  let choices := Fintype.piFinset (fun i => (Finset.range N).powersetCard (d i))
  have hsum : Integrable (fun H => ∑ K ∈ choices, ∏ i, principalMinor (K i) H) μ := by
    apply integrable_finsetSum
    intro K hK
    exact hInt K (fun i => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hK i)).2)
  have heq : (fun H => ∏ i, elementaryOfCorner N (d i) H) =
      (fun H => ∑ K ∈ choices, ∏ i, principalMinor (K i) H) := by
    funext H
    simp_rw [elementaryOfCorner_eq_sum_principalMinor]
    exact Finset.prod_univ_sum _ _
  rw [heq]
  exact hsum

/-- Integer moment assembly, with the finite inclusion–exclusion identity as
an explicit theorem input. -/
theorem proposition2_12_of_blockExpansion
    (hExpansion : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (μ : Measure InfiniteHermitian) [IsProbabilityMeasure μ], IsPermutationInvariant μ →
      ∀ (d : ι → ℕ),
      (∀ K : ι → Finset ℕ, (∀ i, (K i).card = d i) →
        Integrable (fun H => ∏ i, principalMinor (K i) H) μ) →
      (∑ N ∈ Finset.range ((∑ i, d i) + 1),
        (-1 : ℝ) ^ (N + ∑ i, d i) * ((∑ i, d i).choose N : ℝ) *
          ∫ H, ∏ i, elementaryOfCorner N (d i) H ∂μ) =
      ∑ K ∈ coveringBlocks (Finset.range (∑ i, d i)) d,
        ∫ H, ∏ i, principalMinor (K i) H ∂μ) : Proposition2_12 := by
  intro μ _ hμ l d r hl _hdr hdr hdet
  classical
  let ι := Σ j : Fin l, Fin (r j)
  let D (i : ι) := d i.1
  let L := ∑ j, r j * d j
  let M := ∫ H, ∏ j, symmetricLimit μ (d j) H ^ r j ∂μ
  have hr : 0 < ∑ j, r j := Finset.sum_pos (fun j _ => (hdr j).2)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hl⟩⟩)
  have hcount : Fintype.card ι = ∑ j, r j := by simp [ι, Fintype.card_sigma]
  have hsumD : ∑ i, D i = L := by
    simp only [ι, D, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, L]
  have hInt : ∀ K : ι → Finset ℕ, (∀ i, (K i).card = D i) →
      Integrable (fun H => ∏ i, principalMinor (K i) H) μ := by
    intro K hK
    apply integrable_prod_of_memLp_card (hcount.symm ▸ hr)
    intro i
    have hi := memLp_principalMinor_of_card hμ (K i) (hK i) (hdet i.1)
    have hcast : (∑ j, (r j : ℝ≥0∞)) = (Fintype.card ι : ℝ≥0∞) := by
      rw [← Nat.cast_sum, hcount]
    rwa [hcast] at hi
  have hcard : ∑ i, D i = (Finset.range L).card := by simpa only [Finset.card_range] using hsumD
  obtain ⟨K0, hK0⟩ := coveringBlocks_nonempty (Finset.range L) D hcard
  have hlimInt := (matrix_disjoint_moment_identity hμ d r (fun j => (hdr j).1) hr hdet
    K0 (fun i => (mem_coveringBlocks.mp hK0).1 i |>.2)
    (coveringBlocks_pairwiseDisjoint hcard hK0)).1
  have hEInt (N : ℕ) : Integrable (fun H => ∏ j, elementaryOfCorner N (d j) H ^ r j) μ := by
    simpa only [ι, D, Fintype.prod_sigma, Fin.prod_const] using
      integrable_prod_elementaryOfCorner D hInt N
  refine ⟨hEInt, hlimInt, ?_⟩
  have hEx := hExpansion ι μ hμ D hInt
  rw [hsumD] at hEx
  have hterms (K : ι → Finset ℕ) (hK : K ∈ coveringBlocks (Finset.range L) D) :
      (∫ H, ∏ i, principalMinor (K i) H ∂μ) = M :=
    (matrix_disjoint_moment_identity hμ d r (fun j => (hdr j).1) hr hdet K
      (fun i => (mem_coveringBlocks.mp hK).1 i |>.2)
      (coveringBlocks_pairwiseDisjoint hcard hK)).2.2.symm
  rw [Finset.sum_congr rfl hterms] at hEx
  simp only [Finset.sum_const, nsmul_eq_mul] at hEx
  have hprod : ∏ i : ι, (D i).factorial = ∏ j, (d j).factorial ^ r j := by
    simp only [ι, D, Fintype.prod_sigma, Fin.prod_const]
  have hCardCount := card_coveringBlocks_mul_factorial (Finset.range L) D hcard
  rw [hprod, Finset.card_range] at hCardCount
  have hRealCount : ((coveringBlocks (Finset.range L) D).card : ℝ) *
      (∏ j, ((d j).factorial : ℝ) ^ r j) = (L.factorial : ℝ) := by
    exact_mod_cast hCardCount
  have hEx' : (∑ N ∈ Finset.range (L + 1), (-1 : ℝ) ^ (N + L) * (L.choose N : ℝ) *
      (∫ H, ∏ j, elementaryOfCorner N (d j) H ^ r j ∂μ)) =
      ((coveringBlocks (Finset.range L) D).card : ℝ) * M := by
    simpa only [ι, D, Fintype.prod_sigma, Fin.prod_const] using hEx
  change M = _
  rw [hEx']
  have hfac : (L.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero L
  calc
    M = ((L.factorial : ℝ) / (L.factorial : ℝ)) * M := by rw [div_self hfac, one_mul]
    _ = _ := by rw [← hRealCount]; ring

/-- Proposition 2.12 with the finite expansion and partition count discharged. -/
theorem proposition2_12 : Proposition2_12 :=
  proposition2_12_of_blockExpansion (fun _ _ _ μ _ hμ d hInt =>
    sum_elementaryOfCorner_eq_coveringBlocks μ hμ d hInt)

/-- Collect the sign and degree normalization of an integer coefficient product. -/
theorem prod_coefficient_eq_factor {l : ℕ} (d r : Fin l → ℕ) (N : ℕ)
    (H : InfiniteHermitian) :
    (∏ j, coefficient N (d j) H ^ r j) =
      (-1 : ℝ) ^ (∑ j, r j * d j) / (N : ℝ) ^ (∑ j, r j * d j) *
        ∏ j, elementaryOfCorner N (d j) H ^ r j := by
  simp_rw [coefficient_eq_elementaryOfCorner, mul_pow, div_pow, ← pow_mul,
    Nat.mul_comm (d _) (r _)]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]

/-- Collect the sign and factorial normalization of the limiting product. -/
theorem prod_coefficientLimit_eq_factor {μ : Measure InfiniteHermitian} {l : ℕ}
    (d r : Fin l → ℕ) (H : InfiniteHermitian) :
    (∏ j, coefficientLimit μ (d j) H ^ r j) =
      (-1 : ℝ) ^ (∑ j, r j * d j) / (∏ j, ((d j).factorial : ℝ) ^ r j) *
        ∏ j, symmetricLimit μ (d j) H ^ r j := by
  simp_rw [coefficientLimit, mul_pow, div_pow, ← pow_mul,
    Nat.mul_comm (d _) (r _)]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

private theorem elementaryOfCorner_zero_of_pos {d : ℕ} (hd : 0 < d)
    (H : InfiniteHermitian) : elementaryOfCorner 0 d H = 0 := by
  rw [elementaryOfCorner_eq_sum_principalMinor]
  have he : (Finset.range 0).powersetCard d = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa only [Finset.card_range] using hd)
  rw [he, Finset.sum_empty]

/-- Multiplication by the total degree clears the finite-corner normalization,
including the zero corner, for positive degrees and multiplicities. -/
theorem pow_mul_prod_coefficient {l : ℕ} (hl : 0 < l) (d r : Fin l → ℕ)
    (hdr : ∀ j, 0 < d j ∧ 0 < r j) (N : ℕ) (H : InfiniteHermitian) :
    (N : ℝ) ^ (∑ j, r j * d j) * (∏ j, coefficient N (d j) H ^ r j) =
      (-1 : ℝ) ^ (∑ j, r j * d j) *
        ∏ j, elementaryOfCorner N (d j) H ^ r j := by
  by_cases hN : N = 0
  · subst N
    have hL : 0 < ∑ j, r j * d j := Finset.sum_pos
      (fun j _ => Nat.mul_pos (hdr j).2 (hdr j).1)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hl⟩⟩)
    have hp : (∏ j, elementaryOfCorner 0 (d j) H ^ r j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, hl⟩ : Fin l))
      rw [elementaryOfCorner_zero_of_pos (hdr ⟨0, hl⟩).1, zero_pow (hdr ⟨0, hl⟩).2.ne']
    rw [Nat.cast_zero, zero_pow hL.ne', zero_mul, hp, mul_zero]
  · rw [prod_coefficient_eq_factor]
    have hpow : (N : ℝ) ^ (∑ j, r j * d j) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast hN)
    field_simp

/-- The corrected integer coefficient formula follows from Proposition 2.12. -/
theorem coefficient_integer_moment_formula {μ : Measure InfiniteHermitian}
    [IsProbabilityMeasure μ] (hμ : IsPermutationInvariant μ)
    {l : ℕ} (d r : Fin l → ℕ) (hanti : StrictAnti d)
    (hdr : ∀ j, 0 < d j ∧ 0 < r j)
    (hdet : ∀ j, MemLp (fun H => (corner (d j) H).det.re) (∑ j, (r j : ℝ≥0∞)) μ) :
    let L := ∑ j, r j * d j
    (∀ N, Integrable (fun H => ∏ j, coefficient N (d j) H ^ r j) μ) ∧
    Integrable (fun H => ∏ j, coefficientLimit μ (d j) H ^ r j) μ ∧
    (∫ H, ∏ j, coefficientLimit μ (d j) H ^ r j ∂μ) =
      (∑ N ∈ Finset.range (L + 1), (-1 : ℝ) ^ (N + L) * (L.choose N : ℝ) *
        (N : ℝ) ^ L * (∫ H, ∏ j, coefficient N (d j) H ^ r j ∂μ)) /
          (L.factorial : ℝ) := by
  intro L
  classical
  by_cases hl : l = 0
  · subst l
    simp only [Fin.prod_univ_zero, Fin.sum_univ_zero, L, zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      mul_one, one_mul, pow_zero, Nat.factorial_zero, div_one]
    exact ⟨fun _ => integrable_const 1, integrable_const 1, True.intro⟩
  have hl' : 0 < l := Nat.pos_of_ne_zero hl
  obtain ⟨hIntE, hIntLim, hformula⟩ := proposition2_12 μ hμ l d r hl' hanti hdr hdet
  have hIntCoeff (N : ℕ) : Integrable (fun H => ∏ j, coefficient N (d j) H ^ r j) μ := by
    have h := (hIntE N).const_mul ((-1 : ℝ)^L / (N : ℝ)^L)
    exact h.congr (ae_of_all _ (fun H => (prod_coefficient_eq_factor d r N H).symm))
  have hIntCLim : Integrable (fun H => ∏ j, coefficientLimit μ (d j) H ^ r j) μ := by
    have h := hIntLim.const_mul ((-1 : ℝ)^L / (∏ j, ((d j).factorial : ℝ)^r j))
    exact h.congr (ae_of_all _ (fun H => (prod_coefficientLimit_eq_factor d r H).symm))
  refine ⟨hIntCoeff, hIntCLim, ?_⟩
  have hcoefIntegral (N : ℕ) : (N : ℝ)^L * (∫ H, ∏ j, coefficient N (d j) H ^ r j ∂μ) =
      (-1 : ℝ)^L * (∫ H, ∏ j, elementaryOfCorner N (d j) H ^ r j ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (fun H => pow_mul_prod_coefficient hl' d r hdr N H))
  have hlimIntegral : (∫ H, ∏ j, coefficientLimit μ (d j) H ^ r j ∂μ) =
      ((-1 : ℝ)^L / (∏ j, ((d j).factorial : ℝ)^r j)) *
        (∫ H, ∏ j, symmetricLimit μ (d j) H ^ r j ∂μ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (fun H => prod_coefficientLimit_eq_factor d r H))
  have hA : (∏ j, ((d j).factorial : ℝ)^r j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero (d j)))
  rw [hlimIntegral, hformula]
  have hsum : (∑ N ∈ Finset.range (L + 1), (-1 : ℝ)^(N+L) * (L.choose N : ℝ) *
      (N : ℝ)^L * (∫ H, ∏ j, coefficient N (d j) H ^ r j ∂μ)) =
      (-1 : ℝ)^L * ∑ N ∈ Finset.range (L+1), (-1 : ℝ)^(N+L) * (L.choose N : ℝ) *
        (∫ H, ∏ j, elementaryOfCorner N (d j) H ^ r j ∂μ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro N _
    rw [mul_assoc _ _ (∫ H, ∏ j, coefficient N (d j) H ^ r j ∂μ), hcoefIntegral N]
    ring
  rw [hsum]
  field_simp
  simp only [L]
  ring

/-- Theorem 1.7, with the common coefficient limits and the corrected integer formula. -/
theorem theorem1_7 : Theorem1_7 := by
  intro μ _ hμ m p hp hdet
  obtain ⟨hReal, hMixed⟩ := theorem1_7_real_convergence μ hμ m p hp hdet
  refine ⟨coefficientLimit μ, hReal, hMixed, ?_⟩
  intro l d r hanti hdr hrp
  have hmoment : (∑ j, (r j : ℝ≥0∞)) ≤ ENNReal.ofReal p := by
    rw [← Nat.cast_sum, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hrp
  exact coefficient_integer_moment_formula hμ d r hanti
    (fun j => ⟨(hdr j).1, (hdr j).2.2⟩)
    (fun j => (hdet (d j) (hdr j).1 (hdr j).2.1).mono_exponent hmoment)

end
end ExchangeableArrays
