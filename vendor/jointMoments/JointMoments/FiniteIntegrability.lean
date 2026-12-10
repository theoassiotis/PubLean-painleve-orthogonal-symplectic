module

public import JointMoments.Finite
public import CauchyMoments.PseudoJacobiMellin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Integrability estimates for the finite Hua–Pickrell trace moments. -/

public section
noncomputable section

open MeasureTheory

namespace JointMoments

private theorem abs_rpow_interval_integrable {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun x : ℝ => |x| ^ p) volume (-1) 1 := by
  have hpos : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hpos' : IntervalIntegrable (fun x : ℝ => |x| ^ p) volume 0 1 := by
    apply hpos.congr
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    simp only [abs_of_nonneg hx.1.le]
  have hneg : IntervalIntegrable (fun x : ℝ => (-x) ^ p) volume (-1) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa using hpos.symm
  have hneg' : IntervalIntegrable (fun x : ℝ => |x| ^ p) volume (-1) 0 := by
    apply hneg.congr
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    simp only [abs_of_nonpos hx.2]
  exact hneg'.trans hpos'

private theorem integrableOn_abs_rpow_Icc {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun x : ℝ => |x| ^ p) (Set.Icc (-1) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact abs_rpow_interval_integrable hp

private theorem measurable_abs_rpow (p : ℝ) : Measurable (fun x : ℝ => |x| ^ p) := by
  have hcont : ContinuousOn (fun x : ℝ => |x| ^ p) ({(0 : ℝ)}ᶜ) := by
    apply ContinuousOn.rpow_const (s := ({(0 : ℝ)}ᶜ))
    · exact continuous_abs.continuousOn
    · intro x hx
      left
      apply abs_ne_zero.mpr
      intro hzero
      apply hx
      change x = 0
      exact hzero
  exact measurable_of_continuousOn_compl_singleton 0 hcont

private theorem integrable_shifted_abs_rpow_indicator {p c : ℝ} (hp : -1 < p) :
    Integrable (fun x : ℝ => (Set.Icc (-1) 1).indicator (fun u : ℝ => |u| ^ p) (x + c)) := by
  have hIcc : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun u : ℝ => |u| ^ p)) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_abs_rpow_Icc hp
  have hpres : MeasurePreserving (fun x : ℝ => x + c) volume volume := by
    exact ⟨(Homeomorph.addRight c).continuous.measurable, MeasureTheory.map_add_right_eq_self volume c⟩
  exact (hpres.integrable_comp hIcc.aestronglyMeasurable).mpr hIcc

private theorem cauchy_shift_norm_le_majorant (A p c x : ℝ)
    (hA : 1 / 2 < A) (hp0 : p < 0) :
    ‖CauchyMoments.cauchyWeight A x * |x + c| ^ p‖ ≤
      CauchyMoments.cauchyWeight A x +
        (Set.Icc (-1) 1).indicator (fun u : ℝ => |u| ^ p) (x + c) := by
  let w := CauchyMoments.cauchyWeight A x
  let v := (Set.Icc (-1) 1).indicator (fun u : ℝ => |u| ^ p) (x + c)
  have hwpos : 0 ≤ w := (CauchyMoments.cauchyWeight_pos A x).le
  have hbase : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hwle : w ≤ 1 := by
    dsimp [w]
    unfold CauchyMoments.cauchyWeight
    apply Real.rpow_le_one_of_one_le_of_nonpos hbase
    linarith
  have hpow_nonneg : 0 ≤ |x + c| ^ p := Real.rpow_nonneg (abs_nonneg _) p
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwpos hpow_nonneg)]
  by_cases hsmall : |x + c| ≤ 1
  · have hmem : x + c ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hsmall
      exact hsmall
    have hv : v = |x + c| ^ p := by
      dsimp [v]
      rw [Set.indicator_of_mem hmem]
    change w * |x + c| ^ p ≤ w + v
    dsimp [w]
    rw [hv]
    nlinarith [mul_le_of_le_one_left hpow_nonneg hwle]
  · have hlarge : 1 < |x + c| := lt_of_not_ge hsmall
    have hp_le : |x + c| ^ p ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hlarge) (le_of_lt hp0)
    have hvpos : 0 ≤ v := by
      dsimp [v]
      exact Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) p) _
    dsimp [w]
    nlinarith [mul_le_mul_of_nonneg_left hp_le hwpos]

private theorem integrable_cauchyWeight_mul_abs_shift_rpow
    (A p c : ℝ) (hA : 1 / 2 < A) (hp : -1 < p) (hp0 : p < 0) :
    Integrable (fun x : ℝ => CauchyMoments.cauchyWeight A x * |x + c| ^ p) := by
  let w : ℝ → ℝ := fun x => CauchyMoments.cauchyWeight A x
  let v : ℝ → ℝ := fun x => (Set.Icc (-1) 1).indicator (fun u : ℝ => |u| ^ p) (x + c)
  have hw : Integrable w := by
    exact CauchyMoments.integrable_cauchyWeight A hA
  have hv : Integrable v := integrable_shifted_abs_rpow_indicator hp
  have hm : Integrable (fun x : ℝ => w x + v x) := hw.add hv
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => CauchyMoments.cauchyWeight A x * |x + c| ^ p) volume := by
    have hwc : Continuous w := by
      dsimp [w]
      unfold CauchyMoments.cauchyWeight
      apply Continuous.rpow_const
      · fun_prop
      · intro x
        left
        positivity
    have hpow : Measurable (fun x : ℝ => |x + c| ^ p) := by
      have hcont : ContinuousOn (fun x : ℝ => |x + c| ^ p) ({-c}ᶜ) := by
        apply ContinuousOn.rpow_const (s := ({-c}ᶜ))
        · exact (continuous_abs.comp (continuous_id.add_const c)).continuousOn
        · intro y hy
          left
          apply abs_ne_zero.mpr
          intro hzero
          apply hy
          change y = -c
          linarith
      exact measurable_of_continuousOn_compl_singleton (-c) hcont
    exact (hwc.measurable.mul hpow).aestronglyMeasurable
  apply hm.mono' hmeas
  filter_upwards [] with x
  have hwpos : 0 ≤ w x := by
    dsimp [w]
    exact (CauchyMoments.cauchyWeight_pos A x).le
  have hbase : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hwle : w x ≤ 1 := by
    dsimp [w]
    unfold CauchyMoments.cauchyWeight
    apply Real.rpow_le_one_of_one_le_of_nonpos hbase
    linarith
  have hpow_nonneg : 0 ≤ |x + c| ^ p := Real.rpow_nonneg (abs_nonneg _) p
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwpos hpow_nonneg)]
  by_cases hsmall : |x + c| ≤ 1
  · have hmem : x + c ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hsmall
      exact hsmall
    have hvval : v x = |x + c| ^ p := by
      dsimp [v]
      rw [Set.indicator_of_mem hmem]
    change w x * |x + c| ^ p ≤ w x + v x
    rw [hvval]
    nlinarith [mul_le_of_le_one_left hpow_nonneg hwle]
  · have hlarge : 1 < |x + c| := lt_of_not_ge hsmall
    have hp_le : |x + c| ^ p ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hlarge) (le_of_lt hp0)
    change w x * |x + c| ^ p ≤ w x + v x
    have hvpos : 0 ≤ v x := by
      dsimp [v]
      by_cases hx : x + c ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        positivity
      · rw [Set.indicator_of_notMem hx]
    nlinarith [mul_le_mul_of_nonneg_left hp_le hwpos]

private theorem integrable_pearson_scalar_envelope (A p : ℝ)
    (hp : 0 ≤ p) (hcap : p < 2 * A - 1) :
    Integrable (fun x : ℝ => CauchyMoments.cauchyWeight A x * (1 + |x|) ^ p) := by
  let B := A - p / 2
  have hB : 1 / 2 < B := by dsimp [B]; linarith
  have hbase (x : ℝ) : 1 + |x| ≤ 2 * Real.sqrt (1 + x ^ 2) := by
    have hs : 0 ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_nonneg _
    have hs2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    have hx : |x| ^ 2 ≤ 1 + x ^ 2 := by rw [sq_abs]; nlinarith
    have hx' : |x| ≤ Real.sqrt (1 + x ^ 2) := by nlinarith
    have h1 : 1 ≤ Real.sqrt (1 + x ^ 2) := by nlinarith
    nlinarith
  have hbound (x : ℝ) : CauchyMoments.cauchyWeight A x * (1 + |x|) ^ p ≤
      2 ^ p * CauchyMoments.cauchyWeight B x := by
    unfold CauchyMoments.cauchyWeight
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + |x|) (hbase x) hp
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + x ^ 2) (1 / 2 : ℝ) p] at hpow
    have hpow' : (1 + |x|) ^ p ≤ 2 ^ p * (1 + x ^ 2) ^ (p / 2) := by
      convert hpow using 1
      ring_nf
    calc
      _ ≤ (1 + x ^ 2) ^ (-A) * (2 ^ p * (1 + x ^ 2) ^ (p / 2)) :=
        mul_le_mul_of_nonneg_left hpow' (by positivity)
      _ = 2 ^ p * (1 + x ^ 2) ^ (-A + p / 2) := by
        rw [Real.rpow_add (by positivity)]; ring
      _ = 2 ^ p * (1 + x ^ 2) ^ (-B) := by congr 2; dsimp [B]; ring
  have hi := (CauchyMoments.integrable_cauchyWeight B hB).const_mul (2 ^ p)
  have hc : Continuous (fun x : ℝ => CauchyMoments.cauchyWeight A x) := by
    unfold CauchyMoments.cauchyWeight
    apply Continuous.rpow_const
    · fun_prop
    · intro x
      left
      positivity
  have hm : AEStronglyMeasurable (fun x : ℝ =>
      CauchyMoments.cauchyWeight A x * (1 + |x|) ^ p) volume := by
    exact (hc.mul ((continuous_const.add continuous_abs).rpow_const (fun _ => Or.inr hp))).aestronglyMeasurable
  apply hi.mono' hm
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (CauchyMoments.cauchyWeight_pos _ _).le
    (by positivity))]
  exact hbound x

private theorem integral_norm_cauchy_shift_le
    (A p c : ℝ) (hA : 1 / 2 < A) (hp : -1 < p) (hp0 : p < 0) :
    (∫ x : ℝ, ‖CauchyMoments.cauchyWeight A x * |x + c| ^ p‖) ≤
      (∫ x : ℝ, CauchyMoments.cauchyWeight A x) +
        ∫ x : ℝ, (Set.Icc (-1) 1).indicator (fun u : ℝ => |u| ^ p) x := by
  let w : ℝ → ℝ := fun x => CauchyMoments.cauchyWeight A x
  let v : ℝ → ℝ := fun x => (Set.Icc (-1) 1).indicator (fun u : ℝ => |u| ^ p) (x + c)
  have hw : Integrable w := CauchyMoments.integrable_cauchyWeight A hA
  have hv : Integrable v := integrable_shifted_abs_rpow_indicator hp
  have hf : Integrable (fun x : ℝ => CauchyMoments.cauchyWeight A x * |x + c| ^ p) :=
    integrable_cauchyWeight_mul_abs_shift_rpow A p c hA hp hp0
  have hmajor : ∀ x, ‖CauchyMoments.cauchyWeight A x * |x + c| ^ p‖ ≤ w x + v x := by
    intro x
    change ‖CauchyMoments.cauchyWeight A x * |x + c| ^ p‖ ≤
      CauchyMoments.cauchyWeight A x +
        (Set.Icc (-1) 1).indicator (fun u : ℝ => |u| ^ p) (x + c)
    exact cauchy_shift_norm_le_majorant A p c x hA hp0
  have hintegral := integral_mono hf.norm (hw.add hv) (fun x => hmajor x)
  have hpres : MeasurePreserving (fun x : ℝ => x + c) volume volume := by
    exact ⟨(Homeomorph.addRight c).continuous.measurable, MeasureTheory.map_add_right_eq_self volume c⟩
  have hEmb : MeasurableEmbedding (fun x : ℝ => x + c) :=
    (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have hvchange : (∫ x : ℝ, v x) =
      ∫ x : ℝ, (Set.Icc (-1) 1).indicator (fun u : ℝ => |u| ^ p) x := by
    change (∫ x : ℝ, (Set.Icc (-1) 1).indicator (fun u : ℝ => |u| ^ p) (x + c)) = _
    exact hpres.integral_comp hEmb _
  calc
    _ ≤ ∫ x : ℝ, w x + v x := hintegral
    _ = (∫ x : ℝ, w x) + (∫ x : ℝ, v x) := integral_add hw hv
    _ = _ := by rw [hvchange]

private theorem integrable_pivot_product
    (n : ℕ) (A p : ℝ) (hA : 1 / 2 < A) (hp : -1 < p) (hp0 : p < 0) :
    Integrable
      (fun z : ℝ × Row n =>
        (∏ j : Fin n, CauchyMoments.cauchyWeight A (z.2 j)) *
          (CauchyMoments.cauchyWeight A z.1 * |z.1 + traceSum z.2| ^ p))
      (volume.prod volume) := by
  let q : Row n → ℝ := fun y => ∏ j : Fin n, CauchyMoments.cauchyWeight A (y j)
  let w : ℝ → ℝ := fun x => CauchyMoments.cauchyWeight A x
  let sing : ℝ → ℝ := fun x => |x| ^ p
  let K : ℝ := (∫ x : ℝ, w x) +
    ∫ x : ℝ, (Set.Icc (-1) 1).indicator (fun u : ℝ => |u| ^ p) x
  let F : ℝ × Row n → ℝ := fun z => q z.2 * (w z.1 * sing (z.1 + traceSum z.2))
  have hw : Integrable w := CauchyMoments.integrable_cauchyWeight A hA
  have hsing : Measurable sing := measurable_abs_rpow p
  have htrace : Continuous (traceSum (N := n)) := by
    unfold traceSum
    fun_prop
  have hq : Continuous q := by
    dsimp [q]
    apply continuous_finsetProd
    intro i hi
    unfold CauchyMoments.cauchyWeight
    apply Continuous.rpow_const
    · fun_prop
    · intro y
      left
      positivity
  have hwc : Continuous w := by
    dsimp [w]
    unfold CauchyMoments.cauchyWeight
    apply Continuous.rpow_const
    · fun_prop
    · intro y
      left
      positivity
  have hFmeas : Measurable F := by
    dsimp [F, sing]
    exact hq.measurable.comp measurable_snd |>.mul
      (hwc.measurable.comp measurable_fst |>.mul
        (hsing.comp (measurable_fst.add (htrace.measurable.comp measurable_snd))))
  have hF : AEStronglyMeasurable F (volume.prod volume) := hFmeas.aestronglyMeasurable
  have hqInt : Integrable q := by
    have hi : Integrable (fun y : Row n =>
        ∏ j : Fin n, CauchyMoments.cauchyWeight A (y j)) (Measure.pi fun _ : Fin n => volume) :=
      Integrable.fintype_prod (fun _ => CauchyMoments.integrable_cauchyWeight A hA)
    simpa only [MeasureTheory.volume_pi] using hi
  have hqNonneg (y : Row n) : 0 ≤ q y := by
    dsimp [q]
    apply Finset.prod_nonneg
    intro i hi
    exact (CauchyMoments.cauchyWeight_pos A (y i)).le
  have hKnonneg : 0 ≤ K := by
    dsimp [K]
    apply add_nonneg
    · exact integral_nonneg (fun x => (CauchyMoments.cauchyWeight_pos A x).le)
    · apply integral_nonneg
      intro x
      exact Set.indicator_nonneg (fun u hu => Real.rpow_nonneg (abs_nonneg _) p) x
  have houterAesm : AEStronglyMeasurable
      (fun y : Row n => ∫ x : ℝ, ‖F (x, y)‖) volume := by
    exact (hF.norm.prod_swap).integral_prod_right'
  have houterBound (y : Row n) :
      (∫ x : ℝ, ‖F (x, y)‖) ≤ q y * K := by
    have hscalar := integral_norm_cauchy_shift_le A p (traceSum y) hA hp hp0
    calc
      (∫ x : ℝ, ‖F (x, y)‖) = q y *
          (∫ x : ℝ, ‖w x * |x + traceSum y| ^ p‖) := by
        simp [F, w, sing, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hqNonneg y), integral_const_mul]
      _ ≤ q y * K := by
        apply mul_le_mul_of_nonneg_left _ (hqNonneg y)
        simpa [K, w] using hscalar
  have houterInt : Integrable (fun y : Row n => ∫ x : ℝ, ‖F (x, y)‖) volume := by
    have hdom : Integrable (fun y : Row n => q y * K) volume := by
      have hh := hqInt.const_mul K
      simpa [mul_comm] using hh
    apply hdom.mono' houterAesm
    filter_upwards [] with y
    have hleft : 0 ≤ ∫ x : ℝ, ‖F (x, y)‖ := integral_nonneg (fun _ => norm_nonneg _)
    have hright : 0 ≤ q y * K := mul_nonneg (hqNonneg y) hKnonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hleft]
    exact houterBound y
  apply (integrable_prod_iff' hF).2
  constructor
  · filter_upwards [] with y
    have hs := integrable_cauchyWeight_mul_abs_shift_rpow A p (traceSum y) hA hp hp0
    have hconst := hs.const_mul (q y)
    simpa [F, w, sing, mul_comm, mul_left_comm, mul_assoc] using hconst
  · exact houterInt

private theorem prod_pair_factor (N : ℕ) (A : Fin N → ℝ) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (A i * A j)) =
      ∏ i : Fin N, A i ^ (N - 1) := by
  simp_rw [Finset.prod_mul_distrib]
  have hIoi (i : Fin N) : Finset.Ioi i = Finset.univ.filter (fun j : Fin N => i < j) := by
    ext j
    simp
  have hIio (i : Fin N) : Finset.Iio i = Finset.univ.filter (fun j : Fin N => j < i) := by
    ext j
    simp
  have hleft : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, A i) =
      ∏ i : Fin N, A i ^ (N - 1 - i.val) := by
    simp [Finset.prod_const, Fin.card_Ioi]
  have hright : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, A j) =
      ∏ j : Fin N, A j ^ j.val := by
    rw [Finset.prod_congr rfl (fun i hi => Finset.prod_congr (hIoi i) fun j hj => rfl)]
    calc
      _ = ∏ i : Fin N, ∏ j : Fin N, (if i < j then A j else 1) := by
        simp [Finset.prod_filter]
      _ = ∏ j : Fin N, ∏ i : Fin N, (if i < j then A j else 1) := Finset.prod_comm
      _ = ∏ j : Fin N, A j ^ j.val := by
        apply Finset.prod_congr rfl
        intro j hj
        calc
          _ = ∏ i ∈ Finset.univ with i < j, A j := by rw [← Finset.prod_filter]
          _ = ∏ i ∈ Finset.Iio j, A j := by rw [← hIio j]
          _ = _ := by simp [Finset.prod_const, Fin.card_Iio]
  rw [hleft, hright]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← pow_add]
  congr 1
  omega

private theorem vandermonde_sq_le_product (N : ℕ) (x : Row N) :
    CauchyMoments.eigenvalueVandermonde x ^ 2 ≤
      ∏ i : Fin N, (1 + x i ^ 2) ^ (N - 1) := by
  have hpair (i j : Fin N) : (x j - x i) ^ 2 ≤ (1 + x i ^ 2) * (1 + x j ^ 2) := by
    nlinarith [sq_nonneg (1 + x i * x j)]
  have hprod : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) ≤
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((1 + x i ^ 2) * (1 + x j ^ 2)) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      apply Finset.prod_nonneg
      intro j hj
      positivity
    · intro i hi
      apply Finset.prod_le_prod₀
      · intro j hj
        positivity
      · intro j hj
        exact hpair i j
  have hv : CauchyMoments.eigenvalueVandermonde x ^ 2 =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2 := by
    simp [CauchyMoments.eigenvalueVandermonde, Finset.prod_pow]
  rw [hv]
  calc
    _ ≤ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((1 + x i ^ 2) * (1 + x j ^ 2)) := hprod
    _ = ∏ i : Fin N, (1 + x i ^ 2) ^ (N - 1) := by
      exact prod_pair_factor N (fun i => 1 + x i ^ 2)

private theorem sum_abs_le_prod_one_add_abs {N : ℕ} (x : Row N) :
    (∑ i : Fin N, |x i|) ≤ ∏ i : Fin N, (1 + |x i|) := by
  classical
  let s : Finset (Fin N) := Finset.univ
  have h (t : Finset (Fin N)) :
      (∑ i ∈ t, |x i|) ≤ ∏ i ∈ t, (1 + |x i|) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hp : 1 ≤ ∏ i ∈ t, (1 + |x i|) := by
        apply Finset.one_le_prod₀
        intro i hi
        change 1 ≤ 1 + |x i|
        linarith [abs_nonneg (x i)]
      have hmul : 0 ≤ |x a| * ((∏ i ∈ t, (1 + |x i|)) - 1) :=
        mul_nonneg (abs_nonneg _) (by linarith)
      nlinarith
  simpa [s] using h s

private theorem rpow_prod_nonneg {N : ℕ} (p : ℝ) (x : Row N) :
    (∏ i : Fin N, (1 + |x i|)) ^ p = ∏ i : Fin N, (1 + |x i|) ^ p := by
  classical
  have h (t : Finset (Fin N)) (ht : ∀ i ∈ t, 0 ≤ 1 + |x i|) :
      (∏ i ∈ t, (1 + |x i|)) ^ p = ∏ i ∈ t, (1 + |x i|) ^ p := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow (ht a (Finset.mem_insert_self ..))
        (Finset.prod_nonneg (fun i hi => (by positivity : 0 ≤ 1 + |x i|)))]
      exact congrArg (fun z : ℝ => (1 + |x a|) ^ p * z) (ih (by
        intro i hi
        exact ht i (Finset.mem_insert_of_mem hi)))
  exact h Finset.univ (by intro i hi; positivity)

private theorem huaPickrellWeight_le_cauchyWeight_prod
    (N : ℕ) (s : ℝ) (hN : 0 < N) (x : Row N) :
    huaPickrellWeight s x ≤ ∏ i : Fin N, CauchyMoments.cauchyWeight (1 + s) (x i) := by
  have hcancel (x : Row N) :
      (∏ i : Fin N, (1 + x i ^ 2) ^ (N - 1)) *
        (∏ i : Fin N, CauchyMoments.cauchyWeight ((N : ℝ) + s) (x i)) =
          ∏ i : Fin N, CauchyMoments.cauchyWeight (1 + s) (x i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      norm_num
    change ((1 + x i ^ 2) ^ (N - 1) * (1 + x i ^ 2) ^ (-((N : ℝ) + s))) =
      (1 + x i ^ 2) ^ (-(1 + s))
    rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
    congr 1
    rw [hcast]
    ring
  have hweight : 0 ≤ ∏ i : Fin N, CauchyMoments.cauchyWeight ((N : ℝ) + s) (x i) := by
    apply Finset.prod_nonneg
    intro i hi
    exact (CauchyMoments.cauchyWeight_pos _ _).le
  have hsource : ∏ i : Fin N, CauchyMoments.cauchyWeight ((N : ℝ) + s) (x i) =
      ∏ i : Fin N, (1 + x i ^ 2) ^ (-(N : ℝ) - s) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [CauchyMoments.cauchyWeight]
    congr 1
    ring
  unfold huaPickrellWeight
  calc
    _ ≤ (∏ i : Fin N, (1 + x i ^ 2) ^ (N - 1)) *
        (∏ i : Fin N, CauchyMoments.cauchyWeight ((N : ℝ) + s) (x i)) := by
      rw [hsource]
      apply mul_le_mul_of_nonneg_right (vandermonde_sq_le_product N x)
      exact Finset.prod_nonneg (fun i hi => by positivity)
    _ = _ := hcancel x

private theorem integrable_huaPickrellWeight_mul_abs_trace_rpow_neg_succ
    (n : ℕ) (s p : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (hp : -1 < p) (hp0 : p < 0) :
    Integrable (fun x : Row (n + 1) => huaPickrellWeight s x * |traceSum x| ^ p) volume := by
  let e : Row (n + 1) ≃ᵐ (ℝ × Row n) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let q : Row n → ℝ := fun y => ∏ j : Fin n, CauchyMoments.cauchyWeight (1 + s) (y j)
  let w : ℝ → ℝ := fun t => CauchyMoments.cauchyWeight (1 + s) t
  let f : Row (n + 1) → ℝ := fun x => huaPickrellWeight s x * |traceSum x| ^ p
  have hA : 1 / 2 < 1 + s := by linarith
  have hmeasure : MeasurePreserving e volume (volume.prod volume) := by
    have h := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    simpa only [e, Measure.volume_eq_prod] using h
  have hPivot := integrable_pivot_product n (1 + s) p hA hp hp0
  have hweight_cont : Continuous (fun x : Row (n + 1) => huaPickrellWeight s x) := by
    unfold huaPickrellWeight
    apply Continuous.mul
    · unfold CauchyMoments.eigenvalueVandermonde
      fun_prop
    · apply continuous_finsetProd
      intro i hi
      apply Continuous.rpow_const
      · fun_prop
      · intro x
        left
        positivity
  have htrace_cont : Continuous (traceSum (N := n + 1)) := by
    unfold traceSum
    fun_prop
  have hmeas : Measurable f := by
    dsimp [f]
    exact hweight_cont.measurable.mul
      ((measurable_abs_rpow p).comp htrace_cont.measurable)
  have hcomp_meas : AEStronglyMeasurable (fun z => f (e.symm z)) (volume.prod volume) :=
    (hmeas.comp e.symm.measurable).aestronglyMeasurable
  have hcomp : Integrable (fun z : ℝ × Row n => f (e.symm z)) (volume.prod volume) := by
    apply hPivot.mono' hcomp_meas
    filter_upwards [] with z
    have htrace : traceSum (e.symm z) = z.1 + traceSum z.2 := by
      simp [traceSum, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ]
    have hprod : (∏ i : Fin (n + 1), CauchyMoments.cauchyWeight (1 + s) ((e.symm z) i)) =
        w z.1 * q z.2 := by
      simp_rw [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.insertNth_zero]
      rfl
    have hweight := huaPickrellWeight_le_cauchyWeight_prod (n + 1) s (Nat.succ_pos n) (e.symm z)
    have hpow : 0 ≤ |traceSum (e.symm z)| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    have hweightpos : 0 ≤ huaPickrellWeight s (e.symm z) := by
      unfold huaPickrellWeight
      positivity
    have hmul := mul_le_mul_of_nonneg_right hweight hpow
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hweightpos hpow)]
    change huaPickrellWeight s (e.symm z) * |traceSum (e.symm z)| ^ p ≤
      q z.2 * (w z.1 * |z.1 + traceSum z.2| ^ p)
    calc
      _ ≤ (∏ i : Fin (n + 1), CauchyMoments.cauchyWeight (1 + s) ((e.symm z) i)) *
          |traceSum (e.symm z)| ^ p := hmul
      _ = q z.2 * (w z.1 * |z.1 + traceSum z.2| ^ p) := by
        rw [htrace, hprod]
        ring
  exact (hmeasure.symm.integrable_comp hmeas.aestronglyMeasurable).mp hcomp

theorem integrable_huaPickrellWeight_mul_abs_trace_rpow_nonneg
    (N : ℕ) (s p : ℝ) (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s)
    (hp : 0 ≤ p) (hsp : p < 2 * s + 1) :
    Integrable (fun x : Row N => huaPickrellWeight s x * |traceSum x| ^ p) volume := by
  have hA : 1 / 2 < 1 + s := by linarith
  have hcap : p < 2 * (1 + s) - 1 := by linarith
  have hscalar := integrable_pearson_scalar_envelope (1 + s) p hp hcap
  have hmajor : Integrable (fun x : Row N =>
      ∏ i : Fin N, (CauchyMoments.cauchyWeight (1 + s) (x i) * (1 + |x i|) ^ p)) volume := by
    have hi : Integrable (fun x : Row N =>
        ∏ i : Fin N, (CauchyMoments.cauchyWeight (1 + s) (x i) * (1 + |x i|) ^ p))
        (Measure.pi (fun _ : Fin N => volume)) :=
      Integrable.fintype_prod (fun _ => hscalar)
    simpa only [MeasureTheory.volume_pi] using hi
  have hcancel (x : Row N) :
      (∏ i : Fin N, (1 + x i ^ 2) ^ (N - 1)) *
        (∏ i : Fin N, CauchyMoments.cauchyWeight ((N : ℝ) + s) (x i)) =
          ∏ i : Fin N, CauchyMoments.cauchyWeight (1 + s) (x i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      norm_num
    change ((1 + x i ^ 2) ^ (N - 1) * (1 + x i ^ 2) ^ (-((N : ℝ) + s))) =
      (1 + x i ^ 2) ^ (-(1 + s))
    rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
    congr 1
    rw [hcast]
    ring
  have htrace (x : Row N) : |traceSum x| ≤ ∏ i : Fin N, (1 + |x i|) := by
    rw [traceSum]
    exact (Finset.abs_sum_le_sum_abs (fun i : Fin N => x i) Finset.univ).trans
      (sum_abs_le_prod_one_add_abs x)
  have htraceP (x : Row N) : |traceSum x| ^ p ≤
      ∏ i : Fin N, (1 + |x i|) ^ p := by
    calc
      |traceSum x| ^ p ≤ (∏ i : Fin N, (1 + |x i|)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (htrace x) hp
      _ = _ := rpow_prod_nonneg p x
  have hbound (x : Row N) : ‖huaPickrellWeight s x * |traceSum x| ^ p‖ ≤
      ∏ i : Fin N, (CauchyMoments.cauchyWeight (1 + s) (x i) * (1 + |x i|) ^ p) := by
    have hweight : 0 ≤ huaPickrellWeight s x := by
      unfold huaPickrellWeight
      positivity
    have hpow : 0 ≤ |traceSum x| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hweight hpow)]
    have hweight' : huaPickrellWeight s x ≤
        ∏ i : Fin N, CauchyMoments.cauchyWeight (1 + s) (x i) := by
      unfold huaPickrellWeight
      have hsource : ∏ i : Fin N, CauchyMoments.cauchyWeight ((N : ℝ) + s) (x i) =
          ∏ i : Fin N, (1 + x i ^ 2) ^ (-(N : ℝ) - s) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [CauchyMoments.cauchyWeight]
        congr 1
        ring
      calc
        _ ≤ (∏ i : Fin N, (1 + x i ^ 2) ^ (N - 1)) *
            (∏ i : Fin N, CauchyMoments.cauchyWeight ((N : ℝ) + s) (x i)) := by
          rw [hsource]
          apply mul_le_mul_of_nonneg_right (vandermonde_sq_le_product N x)
          apply Finset.prod_nonneg
          intro i hi
          positivity
        _ = _ := hcancel x
    calc
      _ ≤ (∏ i : Fin N, CauchyMoments.cauchyWeight (1 + s) (x i)) *
          |traceSum x| ^ p := mul_le_mul_of_nonneg_right hweight' hpow
      _ ≤ (∏ i : Fin N, CauchyMoments.cauchyWeight (1 + s) (x i)) *
          (∏ i : Fin N, (1 + |x i|) ^ p) :=
            mul_le_mul_of_nonneg_left (htraceP x) (by
              apply Finset.prod_nonneg
              intro i hi
              exact CauchyMoments.cauchyWeight_pos _ _ |>.le)
      _ = _ := by rw [← Finset.prod_mul_distrib]
  have hcontWeight : Continuous (fun x : Row N => huaPickrellWeight s x) := by
    unfold huaPickrellWeight
    apply Continuous.mul
    · unfold CauchyMoments.eigenvalueVandermonde
      fun_prop
    · apply continuous_finsetProd
      intro i hi
      apply Continuous.rpow_const
      · fun_prop
      · intro x
        left
        positivity
  have hcontTrace : Continuous (fun x : Row N => traceSum x) := by
    unfold traceSum
    fun_prop
  have hcont : Continuous (fun x : Row N => huaPickrellWeight s x * |traceSum x| ^ p) := by
    exact hcontWeight.mul ((continuous_abs.comp hcontTrace).rpow_const (fun _ => Or.inr hp))
  apply hmajor.mono' hcont.aestronglyMeasurable
  filter_upwards [] with x
  exact hbound x

theorem integrable_huaPickrellWeight_mul_abs_trace_rpow
    (N : ℕ) (s p : ℝ) (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s)
    (hp : -1 < p) (hsp : p < 2 * s + 1) :
    Integrable (fun x : Row N => huaPickrellWeight s x * |traceSum x| ^ p) volume := by
  by_cases hp0 : p < 0
  · cases N with
    | zero => omega
    | succ n =>
        exact integrable_huaPickrellWeight_mul_abs_trace_rpow_neg_succ n s p hs hp hp0
  · have hp' : 0 ≤ p := le_of_not_gt hp0
    exact integrable_huaPickrellWeight_mul_abs_trace_rpow_nonneg N s p hN hs hp'
      (by linarith)

theorem integrableOn_huaPickrellWeight_mul_abs_trace_rpow
    (N : ℕ) (s p : ℝ) (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s)
    (hp : -1 < p) (hsp : p < 2 * s + 1) :
    IntegrableOn (fun x : Row N => huaPickrellWeight s x * |traceSum x| ^ p)
      (descendingChamber N) :=
  (integrable_huaPickrellWeight_mul_abs_trace_rpow N s p hN hs hp hsp).integrableOn

theorem integrableOn_huaPickrellWeight_mul_abs_trace_rpow_nonneg
    (N : ℕ) (s p : ℝ) (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s)
    (hp : 0 ≤ p) (hsp : p < 2 * s + 1) :
    IntegrableOn (fun x : Row N => huaPickrellWeight s x * |traceSum x| ^ p)
      (descendingChamber N) :=
  (integrable_huaPickrellWeight_mul_abs_trace_rpow_nonneg N s p hN hs hp hsp).integrableOn

end JointMoments
end
