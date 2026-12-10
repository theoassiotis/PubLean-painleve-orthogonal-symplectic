import JointMoments.ConditionalPrincipalVariance
import JointMoments.HuaPickrellFredholmBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Signed marked products, including the zero factors that impose an
exterior void, and their factorial expansion. This is the integral series
behind Bufetov's multiplicative-functional argument. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace JointMoments
noncomputable section

/-- The signed real product for a mark `q`. A mark of `-1` sets the factor
to zero when a point lies in the marked set. -/
def Configuration.realMarkedProduct (C : Configuration) (ε : ℝ) (hε : 0 < ε)
    (q : ℝ → ℝ) : ℝ :=
  ∏ x ∈ C.tail ε hε, (1 + q x)

def Configuration.factorialMarkTerm (C : Configuration) (ε : ℝ) (hε : 0 < ε)
    (q : ℝ → ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))

theorem Configuration.realMarkedProduct_eq_tsum_factorial (C : Configuration)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) :
    C.realMarkedProduct ε hε q = ∑' k, C.factorialMarkTerm ε hε q k := by
  let A := C.tail ε hε
  let g : A → ℝ := fun i => q i.val
  let T : Finset A := Finset.univ
  have ht (k : ℕ) : C.factorialMarkTerm ε hε q k =
      ∑ S ∈ T.powersetCard k, ∏ i ∈ S, g i := by
    rw [Configuration.factorialMarkTerm, C.factorialStatistic_eq_sum_embeddings]
    change (k.factorial : ℝ)⁻¹ * (∑ e : Fin k ↪ A, ∏ i, g (e i)) = _
    rw [sum_embedding_product, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hp : C.realMarkedProduct ε hε q = ∏ i ∈ T, (1 + g i) :=
    (Finset.prod_attach A (fun x => 1 + q x)).symm
  rw [hp, Finset.prod_one_add, Finset.powerset_card_biUnion,
    Finset.sum_biUnion (T.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp_rw [ht]
  symm
  apply tsum_eq_sum
  intro k hk
  have hk' : T.card < k := by simpa using Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)
  rw [Finset.powersetCard_eq_empty.mpr hk', Finset.sum_empty]

private theorem enorm_factorialMarkTerm_le (C : Configuration) (ε : ℝ) (hε : 0 < ε)
    (q : ℝ → ℝ) (k : ℕ) :
    ‖C.factorialMarkTerm ε hε q k‖ₑ ≤ (k.factorial : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (C.factorialStatistic k ε hε (fun z => ∏ i, |q (z i)|)) := by
  have hcast : 0 < (k.factorial : ℝ) := by positivity
  rw [← ofReal_norm, Real.norm_eq_abs, Configuration.factorialMarkTerm, abs_mul,
    abs_of_pos (inv_pos.mpr hcast), ENNReal.ofReal_mul (inv_nonneg.mpr hcast.le),
    ENNReal.ofReal_inv_of_pos hcast, ENNReal.ofReal_natCast]
  apply mul_le_mul' le_rfl (ENNReal.ofReal_mono ?_)
  classical
  let S := (Fintype.piFinset (fun _ : Fin k => C.tail ε hε)).filter Function.Injective
  change |∑ z ∈ S, ∏ i, q (z i)| ≤ ∑ z ∈ S, ∏ i, |q (z i)|
  simpa only [Finset.abs_prod] using
    Finset.abs_sum_le_sum_abs (fun z : Row k => ∏ i, q (z i)) S

/-- The real Fredholm integral coefficient, including the empty tuple. -/
def annularFredholmTerm (K : ℝ × ℝ → ℝ) (q : ℝ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((k + 1).factorial : ℝ)⁻¹ *
    ∫ z : Row (k + 1), (∏ i, q (z i)) * (Matrix.of fun i j => K (z i, z j)).det

private theorem abs_prod_mark_le {q : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |q x| ≤ M)
    {k : ℕ} (z : Row k) : |∏ i, q (z i)| ≤ M ^ k := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Fin k, M := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hM _)
    _ = _ := by simp

set_option maxHeartbeats 800000 in
/-- The signed marked expectation is its real determinant series whenever
the corresponding nonnegative absolute marks have integrable product. -/
theorem IsAnnularDeterminantalLaw.integral_realMarkedProduct {K : ℝ × ℝ → ℝ}
    {ν : Measure Configuration} [IsProbabilityMeasure ν] (hν : IsAnnularDeterminantalLaw K ν)
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ)
    (hM : ∀ x, |q x| ≤ M) (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hfinite : (∫⁻ C : Configuration, C.markedProduct ε hε (fun x => |q x|) ∂ν) < ∞) :
    (∫ C : Configuration, C.realMarkedProduct ε hε q ∂ν) = ∑' k, annularFredholmTerm K q k := by
  let F (k : ℕ) (C : Configuration) := C.factorialMarkTerm ε hε q k
  let G (k : ℕ) (C : Configuration) := (k.factorial : ℝ≥0∞)⁻¹ *
    ENNReal.ofReal (C.factorialStatistic k ε hε (fun z => ∏ i, |q (z i)|))
  have hFm (k : ℕ) : Measurable (F k) := measurable_const.mul
    (Configuration.measurable_factorialStatistic k ε R hε _ (measurable_productTest hq k)
      (support_productTest hsupp k))
  have habs : ∀ x, ¬ (ε < |x| ∧ |x| < R) → |q x| = 0 := fun x hx => by simp [hsupp x hx]
  have hqa : Measurable (fun x => |q x|) := continuous_abs.measurable.comp hq
  have hGm (k : ℕ) : Measurable (G k) := measurable_const.mul
    (Configuration.measurable_factorialStatistic k ε R hε _ (measurable_productTest hqa k)
      (support_productTest habs k)).ennreal_ofReal
  have hFsum : (∑' k, ∫⁻ C, ‖F k C‖ₑ ∂ν) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum (fun k => lintegral_mono fun C => enorm_factorialMarkTerm_le C ε hε q k)).trans_lt ?_
    change (∑' k, ∫⁻ C, G k C ∂ν) < ∞
    rw [← lintegral_tsum (fun k => (hGm k).aemeasurable)]
    simpa only [Configuration.markedProduct_eq_tsum_factorial _ ε hε _ (fun x => abs_nonneg (q x))]
      using hfinite
  simp_rw [Configuration.realMarkedProduct_eq_tsum_factorial]
  change (∫ C, ∑' k, F k C ∂ν) = _
  rw [integral_tsum (fun k => (hFm k).aestronglyMeasurable) hFsum]
  apply tsum_congr
  intro k
  cases k with
  | zero =>
    have h0 (z : Row 0) : Function.Injective z := fun i => Fin.elim0 i
    simp [F, Configuration.factorialMarkTerm, Configuration.factorialStatistic, annularFredholmTerm, h0]
  | succ k =>
    rw [show (∫ C, F (k + 1) C ∂ν) = ((k + 1).factorial : ℝ)⁻¹ *
          (∫ C, C.factorialStatistic (k + 1) ε hε (fun z => ∏ i, q (z i)) ∂ν) from integral_const_mul _ _,
      (hν.signed_test (k + 1) ε R hε _ (by omega) (measurable_productTest hq _)
        ⟨M ^ (k + 1), abs_prod_mark_le hM⟩ (support_productTest hsupp _)).2.2]
    rfl

set_option maxHeartbeats 800000 in
/-- The absolute series is integrable as soon as the diagonal integral of
the absolute mark is below one. This makes sense also for a mark of `-1`
on a window having sufficiently small intensity. -/
theorem IsHuaPickrellPointLaw.lintegral_markedProduct_abs_le {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ)
    (hM : ∀ x, |q x| ≤ M) (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hI : Integrable (fun x : ℝ => |q x| * huaPickrellKernel s x x)) :
    (∫⁻ C : Configuration, C.markedProduct ε hε (fun x => |q x|) ∂μ.toMeasure) ≤
      (1 - ENNReal.ofReal (∫ x : ℝ, |q x| * huaPickrellKernel s x x))⁻¹ := by
  let D : ℝ → ℝ := fun x => |q x| * huaPickrellKernel s x x
  let I : ℝ := ∫ x, D x
  have hD₀ (x : ℝ) : 0 ≤ D x := by
    by_cases hx : x = 0
    · subst x
      simp [D, hsupp 0 (by simp [not_lt.mpr hε.le])]
    · exact mul_nonneg (abs_nonneg _) (huaPickrellKernel_diagonal_nonneg s hs hx)
  have hI₀ : 0 ≤ I := integral_nonneg hD₀
  have hqa : Measurable (fun x => |q x|) := continuous_abs.measurable.comp hq
  have hqabs : ∀ x, ¬ (ε < |x| ∧ |x| < R) → |q x| = 0 := fun x hx => by simp [hsupp x hx]
  let F (k : ℕ) (z : Row k) := ∏ i, |q (z i)|
  let G (k : ℕ) (C : Configuration) := (k.factorial : ℝ≥0∞)⁻¹ *
    ENNReal.ofReal (C.factorialStatistic k ε hε (F k))
  have hGm (k : ℕ) : Measurable (G k) := measurable_const.mul
    (Configuration.measurable_factorialStatistic k ε R hε _ (measurable_productTest hqa k)
      (support_productTest hqabs k)).ennreal_ofReal
  have hb (k : ℕ) : (∫⁻ C, G k C ∂μ.toMeasure) ≤ (ENNReal.ofReal I) ^ k := by
    cases k with
    | zero =>
      have h0 (z : Row 0) : Function.Injective z := fun i => Fin.elim0 i
      simp [G, F, Configuration.factorialStatistic, h0]
    | succ k =>
      have hF₀ (z : Row (k + 1)) : 0 ≤ F (k + 1) z := Finset.prod_nonneg fun _ _ => abs_nonneg _
      have hFbd (z : Row (k + 1)) : F (k + 1) z ≤ M ^ (k + 1) := by
        simpa only [F, Finset.abs_prod] using abs_prod_mark_le hM z
      obtain ⟨hi, hj, he⟩ := hμ (k + 1) ε R hε (F (k + 1)) (by omega)
        (measurable_productTest hqa _) hF₀ ⟨_, hFbd⟩ (support_productTest hqabs _)
      have hstat (C : Configuration) : 0 ≤ C.factorialStatistic (k + 1) ε hε (F (k + 1)) :=
        Finset.sum_nonneg fun z _ => hF₀ z
      let det (z : Row (k + 1)) := (Matrix.of fun i j => huaPickrellKernel s (z i) (z j)).det
      have hpoint (z : Row (k + 1)) : F (k + 1) z * det z ≤
          ((k + 1).factorial : ℝ) * ∏ i, D (z i) := by
        by_cases hz : ∀ i, z i ≠ 0
        · calc
            _ ≤ F (k + 1) z * |det z| := mul_le_mul_of_nonneg_left (le_abs_self _) (hF₀ z)
            _ ≤ F (k + 1) z * (((k + 1).factorial : ℝ) *
                ∏ i, huaPickrellKernel s (z i) (z i)) :=
              mul_le_mul_of_nonneg_left (abs_huaPickrellDeterminant_le_factorial_diagonal s hs z hz) (hF₀ z)
            _ = _ := by simp only [F, D, Finset.prod_mul_distrib]; ring
        · obtain ⟨i, hi⟩ := not_forall.mp hz
          have hz₀ : z i = 0 := not_ne_iff.mp hi
          have hzero : |q (z i)| = 0 := hqabs _ (by simp [hz₀, not_lt.mpr hε.le])
          have hfzero : F (k + 1) z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hzero
          rw [hfzero, zero_mul]
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hD₀ (z i))
      have hprod : Integrable (fun z : Row (k + 1) => ∏ i, D (z i)) := by
        rw [volume_pi]
        exact Integrable.fintype_prod (fun _ => hI)
      have hle := integral_mono hj (hprod.const_mul (((k + 1).factorial : ℝ))) hpoint
      rw [integral_const_mul, integral_fintype_prod_volume_eq_pow, Fintype.card_fin] at hle
      change (∫⁻ C, G (k + 1) C ∂μ.toMeasure) ≤ _
      unfold G
      rw [lintegral_const_mul _ (Configuration.measurable_factorialStatistic (k + 1) ε R hε _
        (measurable_productTest hqa _) (support_productTest hqabs _)).ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hstat), he]
      refine (mul_le_mul' le_rfl (ENNReal.ofReal_mono hle)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hI₀, ← mul_assoc,
        ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero (k + 1)) (by simp), one_mul]
  simp_rw [Configuration.markedProduct_eq_tsum_factorial _ ε hε _ (fun x => abs_nonneg (q x))]
  change (∫⁻ C, ∑' k, G k C ∂μ.toMeasure) ≤ (1 - ENNReal.ofReal I)⁻¹
  rw [lintegral_tsum fun k => (hGm k).aemeasurable]
  exact (ENNReal.tsum_le_tsum hb).trans_eq (ENNReal.tsum_geometric _)

/-- The signed integral Fredholm series for the actual Hua–Pickrell law. -/
theorem IsHuaPickrellPointLaw.integral_realMarkedProduct_of_diagonal_lt_one {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ)
    (hM : ∀ x, |q x| ≤ M) (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hI : Integrable (fun x : ℝ => |q x| * huaPickrellKernel s x x))
    (hsmall : (∫ x : ℝ, |q x| * huaPickrellKernel s x x) < 1) :
    (∫ C : Configuration, C.realMarkedProduct ε hε q ∂μ.toMeasure) =
      ∑' k, annularFredholmTerm (fun z => huaPickrellKernel s z.1 z.2) q k := by
  apply ((isAnnularDeterminantalLaw_huaPickrellKernel_iff s μ).mpr hμ).integral_realMarkedProduct
    ε R hε q hq M hM hsupp
  refine (hμ.lintegral_markedProduct_abs_le hs ε R hε q hq M hM hsupp hI).trans_lt ?_
  rw [ENNReal.inv_lt_top]
  exact tsub_pos_of_lt (by simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hsmall)

end
end JointMoments
