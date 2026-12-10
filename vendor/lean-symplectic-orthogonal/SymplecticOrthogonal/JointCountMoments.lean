module

public import SymplecticOrthogonal.CountBonferroni
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Joint count probabilities from falling-factorial moments with a uniform exponential bound. -/

open Filter MeasureTheory Set Finset
open scoped Topology Classical ENNReal

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The product of the falling factorials of a finite vector of counts. -/
def mixedCountMoment {m : ℕ} (k n : Fin m → ℕ) : ℝ :=
  ∏ i, ((n i).descFactorial (k i) : ℝ)

private theorem mixedCountMoment_nonneg {m : ℕ} (k n : Fin m → ℕ) :
    0 ≤ mixedCountMoment k n := by
  unfold mixedCountMoment
  positivity

private def countInversionCoeff {m : ℕ} (k j : Fin m → ℕ) : ℝ :=
  ∏ i, (-1 : ℝ) ^ j i / ((k i).factorial * (j i).factorial : ℝ)

private def countInversionTerm {m : ℕ} (k j n : Fin m → ℕ) : ℝ :=
  countInversionCoeff k j * mixedCountMoment (k + j) n

private lemma descFactorial_div_factorials (n k j : ℕ) :
    ((n.descFactorial (k + j) : ℕ) : ℝ) / (k.factorial * j.factorial : ℝ) =
      (n.choose (k + j) : ℝ) * ((k + j).choose k : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
  rw [Nat.add_sub_cancel_left] at h
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have h' : ((k + j).choose k : ℝ) * k.factorial * j.factorial =
      ((k + j).factorial : ℝ) := by exact_mod_cast h
  rw [← h']
  field_simp

private lemma countInversionTerm_factor {m : ℕ} (k j n : Fin m → ℕ) :
    countInversionTerm k j n =
      ∏ i, (-1 : ℝ) ^ j i * (n i).choose (k i + j i) * (k i + j i).choose (k i) := by
  unfold countInversionTerm countInversionCoeff mixedCountMoment
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change (-1 : ℝ) ^ j i / ((k i).factorial * (j i).factorial : ℝ) *
      (n i).descFactorial (k i + j i) = _
  rw [div_mul_eq_mul_div, mul_div_assoc, descFactorial_div_factorials, mul_assoc]

private lemma countInversionTerm_tsum {m : ℕ} (k n : Fin m → ℕ) :
    (∑' j : Fin m → ℕ, countInversionTerm k j n) = if n = k then 1 else 0 := by
  simp_rw [countInversionTerm_factor]
  rw [tsum_eq_sum (s := Fintype.piFinset (fun i => range (n i + 1)))]
  · rw [← Finset.prod_univ_sum _ (fun i j =>
      (-1 : ℝ) ^ j * (n i).choose (k i + j) * (k i + j).choose (k i))]
    have h (i : Fin m) :
        (∑ j ∈ range (n i + 1), (-1 : ℝ) ^ j * (n i).choose (k i + j) *
            (k i + j).choose (k i)) = if n i = k i then 1 else 0 := by
      have he := countIndicator_sub_choose_sum_le (n i) (k i) (n i)
      rw [Nat.choose_eq_zero_of_lt (by omega : n i < k i + (n i + 1)),
        Nat.cast_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at he
      exact he
    simp_rw [h]
    by_cases hn : n = k
    · subst k
      simp
    · rw [ite_eq_right hn]
      obtain ⟨i, hi⟩ : ∃ i, n i ≠ k i := by
        by_contra! h
        exact hn (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  · intro j hj
    have hn : ∃ i, n i < j i := by
      simpa only [Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff, not_forall, not_le]
        using hj
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [Nat.choose_eq_zero_of_lt (by omega : n i < k i + j i), Nat.cast_zero, mul_zero, zero_mul])

private def countMomentMajorant {m : ℕ} (C : ℝ) (k j : Fin m → ℕ) : ℝ :=
  ∏ i, (C ^ k i / (k i).factorial) * (C ^ j i / (j i).factorial)

private theorem summable_piFin_prod (m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (hfs : Summable f) :
    Summable (fun j : Fin m → ℕ => ∏ i, f (j i)) := by
  induction m with
  | zero =>
      exact hasSum_fintype _ |>.summable
  | succ m ih =>
      let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
        Fin.insertNthEquiv (fun _ => ℕ) 0
      apply e.summable_iff.mp
      have he (u : ℕ × (Fin m → ℕ)) :
          (∏ i, f (e u i)) = f u.1 * ∏ i, f (u.2 i) := by
        rw [Fin.prod_univ_succ]
        simp [e]
      change Summable (fun u : ℕ × (Fin m → ℕ) => ∏ i, f (e u i))
      simp_rw [he]
      apply (summable_prod_of_nonneg (f := fun u : ℕ × (Fin m → ℕ) =>
        f u.1 * ∏ i, f (u.2 i)) (fun u => mul_nonneg (hf _) (Finset.prod_nonneg fun _ _ => hf _))).mpr
      constructor
      · exact fun x => ih.mul_left (f x)
      · simp_rw [tsum_mul_left]
        exact hfs.mul_right _

private theorem countMomentMajorant_summable {m : ℕ} (C : ℝ) (hC : 0 ≤ C) (k : Fin m → ℕ) :
    Summable (countMomentMajorant C k) := by
  unfold countMomentMajorant
  simp_rw [Finset.prod_mul_distrib]
  exact (summable_piFin_prod m _ (fun _ => by positivity)
    (Real.summable_pow_div_factorial C)).mul_left _

private theorem norm_countInversionCoeff_mul_pow {m : ℕ} (k j : Fin m → ℕ)
    (C : ℝ) :
    ‖countInversionCoeff k j‖ * C ^ (∑ i, (k + j) i) = countMomentMajorant C k j := by
  unfold countInversionCoeff countMomentMajorant
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [norm_div, norm_pow, Real.norm_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  simp only [neg_neg, one_pow, Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((k i).factorial * (j i).factorial : ℝ)), pow_add]
  ring

private theorem integral_countInversionTerm_norm_le {m : ℕ}
    (μ : Measure (Fin m → ℕ)) (C : ℝ) (k j : Fin m → ℕ)
    (h : (∫ n, mixedCountMoment (k + j) n ∂μ) ≤ C ^ (∑ i, (k + j) i)) :
    (∫ n, ‖countInversionTerm k j n‖ ∂μ) ≤ countMomentMajorant C k j := by
  simp_rw [countInversionTerm, norm_mul, Real.norm_of_nonneg (mixedCountMoment_nonneg _ _)]
  rw [integral_const_mul, ← norm_countInversionCoeff_mul_pow k j C]
  gcongr

private theorem measureReal_singleton_eq_countInversion {m : ℕ}
    (μ : ProbabilityMeasure (Fin m → ℕ)) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ k, Integrable (mixedCountMoment k) μ.toMeasure ∧
      (∫ n, mixedCountMoment k n ∂μ.toMeasure) ≤ C ^ (∑ i, k i))
    (k : Fin m → ℕ) :
    μ.toMeasure.real {k} =
      ∑' j, countInversionCoeff k j * ∫ n, mixedCountMoment (k + j) n ∂μ.toMeasure := by
  have hI (j : Fin m → ℕ) :
      Integrable (countInversionTerm k j) μ.toMeasure := (h (k + j)).1.const_mul _
  have hS : Summable fun j => ∫ n, ‖countInversionTerm k j n‖ ∂μ.toMeasure :=
    (countMomentMajorant_summable C hC k).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun j => integral_countInversionTerm_norm_le μ.toMeasure C k j (h (k + j)).2)
  simp_rw [← integral_const_mul]
  change μ.toMeasure.real {k} = ∑' j, ∫ n, countInversionTerm k j n ∂μ.toMeasure
  rw [integral_tsum_of_summable_integral_norm hI hS]
  simp_rw [countInversionTerm_tsum]
  rw [show (fun n : Fin m → ℕ => if n = k then (1 : ℝ) else 0) =
      ({k} : Set (Fin m → ℕ)).indicator (fun _ => (1 : ℝ)) by
    ext n
    by_cases hn : n = k <;> simp [hn]]
  rw [integral_indicator (MeasurableSet.singleton k)]
  simp only [setIntegral_const, smul_eq_mul, mul_one]

private theorem norm_countInversionCoeff_mul_integral_le {m : ℕ}
    (μ : Measure (Fin m → ℕ)) (C : ℝ) (k j : Fin m → ℕ)
    (h : (∫ n, mixedCountMoment (k + j) n ∂μ) ≤ C ^ (∑ i, (k + j) i)) :
    ‖countInversionCoeff k j * ∫ n, mixedCountMoment (k + j) n ∂μ‖ ≤
      countMomentMajorant C k j := by
  rw [norm_mul, Real.norm_of_nonneg (integral_nonneg (mixedCountMoment_nonneg _)),
    ← norm_countInversionCoeff_mul_pow k j C]
  gcongr

/-- Mixed falling-factorial moments with a common exponential bound determine the limiting
probability of every event on the finite product of count lattices. -/
theorem tendsto_jointCount_measure_of_moments {m : ℕ}
    (μ : ℕ → ProbabilityMeasure (Fin m → ℕ)) (ν : ProbabilityMeasure (Fin m → ℕ))
    (C : ℝ) (hC : 0 ≤ C)
    (hμ : ∀ᶠ N in atTop, ∀ k, Integrable (mixedCountMoment k) (μ N).toMeasure ∧
      (∫ n, mixedCountMoment k n ∂(μ N).toMeasure) ≤ C ^ (∑ i, k i))
    (hν : ∀ k, Integrable (mixedCountMoment k) ν.toMeasure ∧
      (∫ n, mixedCountMoment k n ∂ν.toMeasure) ≤ C ^ (∑ i, k i))
    (hlim : ∀ k, Tendsto (fun N => ∫ n, mixedCountMoment k n ∂(μ N).toMeasure) atTop
      (𝓝 (∫ n, mixedCountMoment k n ∂ν.toMeasure)))
    (A : Set (Fin m → ℕ)) :
    Tendsto (fun N => (μ N).toMeasure.real A) atTop (𝓝 (ν.toMeasure.real A)) := by
  have hsreal (k : Fin m → ℕ) :
      Tendsto (fun N => (μ N).toMeasure.real {k}) atTop (𝓝 (ν.toMeasure.real {k})) := by
    rw [measureReal_singleton_eq_countInversion ν C hC hν]
    refine Tendsto.congr' ?_ (tendsto_tsum_of_dominated_convergence
      (countMomentMajorant_summable C hC k)
      (fun j => (hlim (k + j)).const_mul (countInversionCoeff k j)) ?_)
    · filter_upwards [hμ] with N hN
      exact (measureReal_singleton_eq_countInversion (μ N) C hC hN k).symm
    · filter_upwards [hμ] with N hN j
      exact norm_countInversionCoeff_mul_integral_le (μ N).toMeasure C k j (hN _).2
  have hs (k : Fin m → ℕ) :
      Tendsto (fun N => (μ N).toMeasure {k}) atTop (𝓝 (ν.toMeasure {k})) := by
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp (hsreal k)
    change Tendsto (fun N => ENNReal.ofReal ((μ N).toMeasure.real {k})) atTop
      (𝓝 (ENNReal.ofReal (ν.toMeasure.real {k}))) at ht
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ht
  have hweak : Tendsto μ atTop (𝓝 ν) := by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro G _
    have hsum :
        (∑' x : G, ν.toMeasure ({x.val} : Set (Fin m → ℕ))) = ν.toMeasure G := by
      simpa only [preimage_id] using
        (tsum_measure_preimage_singleton (μ := ν.toMeasure) (f := id) G.to_countable
          (fun x _ => MeasurableSet.singleton x))
    rw [← hsum, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun t => ?_
    have ht : Tendsto (fun N => ∑ x ∈ t, (μ N).toMeasure ({x.val} : Set (Fin m → ℕ)))
        atTop (𝓝 (∑ x ∈ t, ν.toMeasure ({x.val} : Set (Fin m → ℕ)))) :=
      tendsto_finsetSum _ (fun x _ => hs x.val)
    rw [← ht.liminf_eq]
    apply Filter.liminf_le_liminf _ (isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩)
      (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
    exact Eventually.of_forall fun N => by
      rw [← Finset.sum_image (g := fun x : G => x.val)
        (f := fun x => (μ N).toMeasure ({x} : Set (Fin m → ℕ))) Subtype.val_injective.injOn]
      rw [show (∑ x ∈ t.image (fun x : G => x.val), (μ N).toMeasure ({x} : Set (Fin m → ℕ))) =
          (μ N).toMeasure ↑(t.image (fun x : G => x.val)) by
        simpa only [preimage_id] using
          (sum_measure_preimage_singleton (μ := (μ N).toMeasure) (f := id)
            (t.image (fun x : G => x.val)) (fun x _ => MeasurableSet.singleton x))]
      exact measure_mono (by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        exact y.property)
  have hfrontier : frontier A = ∅ :=
    (show IsClopen A from ⟨isClosed_discrete _, isOpen_discrete _⟩).frontier_eq
  exact (ENNReal.continuousAt_toReal (measure_ne_top ν.toMeasure A)).tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak
      (show ν.toMeasure (frontier A) = 0 by rw [hfrontier, measure_empty]))

end SymplecticOrthogonal
