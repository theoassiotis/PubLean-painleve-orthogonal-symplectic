module

public import SymplecticOrthogonal.GroupMoments
public import SymplecticOrthogonal.JacobiDerivativeCoefficients
public import SymplecticOrthogonal.JacobiElementaryMoments
import SymplecticOrthogonal.BesselSupport
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.MetricSpace.Bounded

/-! The hard-edge moment limit of the angular derivative factors in Theorem 1.3. -/

open Filter MeasureTheory Finset InverseWishart
open scoped Topology

public noncomputable section

namespace SymplecticOrthogonal

private def angularCoefficients (m N : ℕ) (i : Fin m) (j : Fin (m + 1)) : ℝ :=
  if 2 * j.val ≤ i.val + 1 then
    jacobiDerivativeCoeff N (i.val + 1) j.val / (N : ℝ) ^ (i.val + 1 - 2 * j.val)
  else 0

private def angularLimitCoefficients (m : ℕ) (i : Fin m) (j : Fin (m + 1)) : ℝ :=
  if 2 * j.val ≤ i.val + 1 then
    ((i.val + 1).factorial : ℝ) / (4 ^ j.val * ((i.val + 1 - 2 * j.val).factorial : ℝ))
  else 0

private theorem tendsto_angularCoefficients (m : ℕ) :
    Tendsto (angularCoefficients m) atTop (𝓝 (angularLimitCoefficients m)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases h : 2 * j.val ≤ i.val + 1
  · simpa only [angularCoefficients, angularLimitCoefficients, ite_eq_left h] using
      tendsto_jacobiDerivativeCoeff (i.val + 1) j.val h
  · simp only [angularCoefficients, angularLimitCoefficients, ite_eq_right h]
    exact tendsto_const_nhds

private theorem sum_angularCoefficients {m k : ℕ} (hk : k ≤ m) (c e : ℕ → ℝ) :
    (∑ j : Fin (m + 1), (if 2 * j.val ≤ k then c j.val else 0) * e j.val) =
      ∑ j ∈ range (k / 2 + 1), c j * e j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (if 2 * j ≤ k then c j else 0) * e j)]
  have he : (range (k / 2 + 1)) ⊆ range (m + 1) := range_mono (by omega)
  rw [← Finset.sum_subset he (fun j _ hj => by
    simp only [mem_range] at hj
    simp [show ¬ 2 * j ≤ k by omega])]
  apply Finset.sum_congr rfl
  intro j hj
  have hp : 2 * j ≤ k := by
    have hh := mem_range.mp hj
    omega
  simp only [ite_eq_left hp]

private def angularLinearValue {m : ℕ}
    (E : Fin m → ℝ) (c : Fin m → Fin (m + 1) → ℝ) (i : Fin m) : ℝ :=
  c i 0 + ∑ j : Fin m, c i j.succ * E j

private theorem angularLinearValue_scaledJacobi {m N : ℕ} (hm : m ≤ N) (i : Fin m)
    (x : Fin N → ℝ) :
    |angularLinearValue (fun j => scaledJacobiElementary (j.val + 1) x) (angularCoefficients m N) i| =
      scaledJacobiAngularDerivative (i.val + 1) x := by
  rw [scaledJacobiAngularDerivative_eq (by omega)]
  congr 1
  unfold angularLinearValue
  have he := sum_angularCoefficients (Nat.succ_le_of_lt i.isLt)
    (fun j => jacobiDerivativeCoeff N (i.val + 1) j / (N : ℝ) ^ (i.val + 1 - 2 * j))
    (fun j => scaledJacobiElementary j x)
  rw [Fin.sum_univ_succ] at he
  simpa only [Fin.val_zero, Fin.val_succ, scaledJacobiElementary_zero, mul_one, angularCoefficients]
    using he

private theorem angularLinearValue_bessel {m : ℕ} (ω : Omega) (i : Fin m) :
    angularLinearValue (fun j => besselElementary (j.val + 1) ω) (angularLimitCoefficients m) i =
      derivativeLimit (i.val + 1) ω := by
  unfold angularLinearValue derivativeLimit
  have he := sum_angularCoefficients (Nat.succ_le_of_lt i.isLt)
    (fun j => ((i.val + 1).factorial : ℝ) / (4 ^ j * ((i.val + 1 - 2 * j).factorial : ℝ)))
    (fun j => besselElementary j ω)
  rw [Fin.sum_univ_succ] at he
  simpa only [Fin.val_zero, Fin.val_succ, besselElementary_zero, mul_one, angularLimitCoefficients]
    using he

private theorem derivativeLimit_nonneg {ω : Omega} (hω : ∀ j, 0 < besselPoint ω j) (k : ℕ) :
    0 ≤ derivativeLimit k ω := by
  unfold derivativeLimit
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (besselElementary_nonneg hω j)

/-- An integer moment order strictly between the total derivative exponent
and the Jacobi endpoint threshold. -/
theorem exists_angularMoment_order {H a : ℝ} (hH : 0 ≤ H) (hHa : H < a) :
    ∃ p : ℕ, 1 ≤ p ∧ H < (p : ℝ) ∧ (p : ℝ) < a + 1 := by
  refine ⟨⌊H⌋₊ + 1, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
  · exact_mod_cast Nat.lt_floor_add_one H
  · push_cast
    exact add_lt_add_left ((Nat.floor_le hH).trans_lt hHa) 1

/-- The symplectic endpoint allows an admissible integer at every nonnegative
zeroth exponent. -/
theorem exists_usp_angularMoment_order {H h₀ : ℝ} (hH : 0 ≤ H) (h₀_nonneg : 0 ≤ h₀) :
    ∃ p : ℕ, 1 ≤ p ∧ H < (p : ℝ) ∧ (p : ℝ) < (h₀ + H + 1 / 2) + 1 :=
  exists_angularMoment_order hH (by linarith)

/-- The orthogonal endpoint permits the same choice when the zeroth exponent
is strictly above one half. -/
theorem exists_so_angularMoment_order {H h₀ : ℝ} (hH : 0 ≤ H) (h₀_pos : 1 / 2 < h₀) :
    ∃ p : ℕ, 1 ≤ p ∧ H < (p : ℝ) ∧ (p : ℝ) < (h₀ + H - 1 / 2) + 1 :=
  exists_angularMoment_order hH (by linarith)

private def clipCoefficient (M x : ℝ) : ℝ := max (-M) (min M x)

private theorem abs_clipCoefficient_le (M : ℝ) (hM : 0 ≤ M) (x : ℝ) :
    |clipCoefficient M x| ≤ M := by
  refine abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hM) (min_le_left _ _)⟩

private theorem clipCoefficient_eq {M x : ℝ} (h : |x| ≤ M) : clipCoefficient M x = x := by
  rw [clipCoefficient, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

private def angularMomentTest {m : ℕ} (h : Fin m → ℝ) (M : ℝ)
    (w : (Fin m → ℝ) × (Fin m → Fin (m + 1) → ℝ)) : ℝ :=
  powerMoment h (fun i => |angularLinearValue w.1 (fun i j => clipCoefficient M (w.2 i j)) i|)

private theorem continuous_angularMomentTest {m : ℕ} {h : Fin m → ℝ}
    (hh : ∀ i, 0 ≤ h i) (M : ℝ) : Continuous (angularMomentTest h M) := by
  unfold angularMomentTest powerMoment
  apply continuous_finsetProd
  intro i _
  apply (Real.continuous_rpow_const (hh i)).comp
  apply Continuous.abs
  unfold angularLinearValue clipCoefficient
  fun_prop

private theorem angularMomentTest_nonneg {m : ℕ} (h : Fin m → ℝ) (M : ℝ)
    (w : (Fin m → ℝ) × (Fin m → Fin (m + 1) → ℝ)) : 0 ≤ angularMomentTest h M w := by
  unfold angularMomentTest powerMoment
  exact Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

private theorem angularMomentTest_growth {m : ℕ} {p : ℝ} {h : Fin m → ℝ} (hh : ∀ i, 0 ≤ h i)
    {M q : ℝ} (hM : 1 ≤ M) (hq : 1 < q) (hp : 1 ≤ p) (hqp : (∑ i, h i) * q ≤ p)
    (w : (Fin m → ℝ) × (Fin m → Fin (m + 1) → ℝ)) :
    angularMomentTest h M w ^ q ≤
      M ^ p * ((m + 1 : ℕ) : ℝ) ^ (p - 1) * (1 + ∑ j, |w.1 j| ^ p) := by
  let B := M * (1 + ∑ j, |w.1 j|)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have h1 : 1 ≤ 1 + ∑ j, |w.1 j| := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hB : 1 ≤ B := by
    unfold B
    simpa only [one_mul] using mul_le_mul hM h1 zero_le_one hM₀
  have hB₀ := zero_le_one.trans hB
  let c (i : Fin m) (j : Fin (m + 1)) := clipCoefficient M (w.2 i j)
  have hlin (i : Fin m) : |angularLinearValue w.1 c i| ≤ B := by
    unfold angularLinearValue
    calc
      _ ≤ |c i 0| + |∑ j, c i j.succ * w.1 j| := abs_add_le _ _
      _ ≤ M + ∑ j, M * |w.1 j| := by
        apply add_le_add (abs_clipCoefficient_le M hM₀ _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_clipCoefficient_le M hM₀ _) (abs_nonneg _)
      _ = B := by rw [← Finset.mul_sum]; unfold B; ring
  have hproduct : angularMomentTest h M w ≤ B ^ (∑ i, h i) := by
    rw [angularMomentTest, powerMoment, Real.rpow_sum_of_nonneg hB₀ (fun i _ => hh i)]
    exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) fun i _ =>
      Real.rpow_le_rpow (abs_nonneg _) (hlin i) (hh i)
  let v : Fin (m + 1) → ℝ := Fin.cons 1 (fun i => |w.1 i|)
  have hsum := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (univ : Finset (Fin (m + 1)))) (f := v)
    hp
    (fun i _ => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [v]
      · exact abs_nonneg _)
  simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ,
    Real.one_rpow] at hsum
  calc
    _ ≤ (B ^ (∑ i, h i)) ^ q :=
      Real.rpow_le_rpow (angularMomentTest_nonneg h M w) hproduct (zero_le_one.trans hq.le)
    _ = B ^ ((∑ i, h i) * q) := (Real.rpow_mul hB₀ _ _).symm
    _ ≤ B ^ p := Real.rpow_le_rpow_of_exponent_le hB hqp
    _ ≤ _ := by
      unfold B
      rw [Real.mul_rpow hM₀ (zero_le_one.trans h1), mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hM₀ _)

/-- The Jacobi hard-edge expectation of the mixed angular derivative factors.
The exponent threshold is the total unweighted derivative exponent. -/
theorem tendsto_jacobiAngularMoment_of_real_order (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {m : ℕ} (h : Fin m → ℝ)
    (hh : ∀ i, 0 ≤ h i)
    (hp : ∃ p : ℝ, 1 ≤ p ∧ (∑ i, h i) < p ∧ p < a + 1) :
    Integrable (derivativeLimitMoment h) ν.toMeasure ∧
    Tendsto (fun N : ℕ => ∫ x, powerMoment h (fun i => scaledJacobiAngularDerivative (i.val + 1) x)
      ∂jacobiLaw N a b) atTop (𝓝 (∫ ω, derivativeLimitMoment h ω ∂ν.toMeasure)) := by
  obtain ⟨p, hp₁, hpH, hpa⟩ := hp
  let H := ∑ i, h i
  let q : ℝ := (p + 1) / (H + 1)
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => hh i
  have hH₁ : 0 < H + 1 := by positivity
  have hq : 1 < q := (lt_div_iff₀ hH₁).mpr (by simpa [H] using add_lt_add_right hpH 1)
  have hqp : H * q ≤ p := by
    have heq : q * (H + 1) = (p : ℝ) + 1 := div_mul_cancel₀ _ hH₁.ne'
    nlinarith only [heq, hq]
  have hc := tendsto_angularCoefficients m
  obtain ⟨M₀, hM₀⟩ := ((Metric.isBounded_range_of_tendsto _ hc).insert
    (angularLimitCoefficients m)).exists_norm_le
  let M : ℝ := max 1 M₀
  have hM : 1 ≤ M := le_max_left _ _
  have hclip (c : Fin m → Fin (m + 1) → ℝ)
      (hc : c ∈ Set.insert (angularLimitCoefficients m) (Set.range (angularCoefficients m))) :
      (fun i j => clipCoefficient M (c i j)) = c := by
    funext i j
    apply clipCoefficient_eq
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (c i) j).trans ((norm_le_pi_norm c i).trans
      ((hM₀ _ hc).trans (le_max_right _ _)))
  obtain ⟨_, hI, ht⟩ := tendsto_integral_jacobiElementary_with_parameter_of_real_growth
    a b ha hb hν hp₁ hpa hc (continuous_angularMomentTest hh M) (angularMomentTest_nonneg h M) hq
      (by positivity) (angularMomentTest_growth hh hM hq hp₁ hqp)
  have hinf : (fun ω => angularMomentTest h M
      ((fun i => besselElementary (i.val + 1) ω), angularLimitCoefficients m))
        =ᵐ[ν.toMeasure] derivativeLimitMoment h := by
    filter_upwards [ae_alphaPlus_pos_of_isBesselLaw (by linarith : -1 < a) hν] with ω hω
    have hpos (j : ℕ) : 0 < besselPoint ω j := div_pos (by norm_num) (hω j)
    unfold angularMomentTest derivativeLimitMoment powerMoment
    rw [hclip _ (Set.mem_insert _ _)]
    apply Finset.prod_congr rfl
    intro i _
    change |angularLinearValue (fun j => besselElementary (j.val + 1) ω)
      (angularLimitCoefficients m) i| ^ h i = derivativeLimit (i.val + 1) ω ^ h i
    rw [angularLinearValue_bessel, abs_of_nonneg (derivativeLimit_nonneg hpos _)]
  refine ⟨hI.congr hinf, ?_⟩
  rw [integral_congr_ae hinf] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop m] with N hN
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change powerMoment h (fun i => |angularLinearValue
    (fun j => scaledJacobiElementary (j.val + 1) x)
    (fun i j => clipCoefficient M (angularCoefficients m N i j)) i|) =
      powerMoment h (fun i => scaledJacobiAngularDerivative (i.val + 1) x)
  rw [hclip _ (Set.mem_insert_of_mem _ (Set.mem_range_self N))]
  congr 1
  funext i
  exact angularLinearValue_scaledJacobi hN i x

/-- The Jacobi hard-edge expectation of the mixed angular derivative factors.
The exponent threshold is the total unweighted derivative exponent. -/
theorem tendsto_jacobiAngularMoment (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {m : ℕ} (h : Fin m → ℝ)
    (hh : ∀ i, 0 ≤ h i)
    (hp : ∃ p : ℕ, 1 ≤ p ∧ (∑ i, h i) < (p : ℝ) ∧ (p : ℝ) < a + 1) :
    Integrable (derivativeLimitMoment h) ν.toMeasure ∧
    Tendsto (fun N : ℕ => ∫ x, powerMoment h (fun i => scaledJacobiAngularDerivative (i.val + 1) x)
      ∂jacobiLaw N a b) atTop (𝓝 (∫ ω, derivativeLimitMoment h ω ∂ν.toMeasure)) := by
  obtain ⟨p, h₁, h₂, h₃⟩ := hp
  exact tendsto_jacobiAngularMoment_of_real_order a b ha hb hν h hh
    ⟨(p : ℝ), by exact_mod_cast h₁, h₂, h₃⟩

end SymplecticOrthogonal
