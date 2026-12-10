import ISDE.HuaPickrellBesselInfiniteTrace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The large-point intensity estimate used in Lemma 2.13 and (19) of
arXiv:2005.13961v2. The diagonal Wronskian at reciprocal argument is
from the pinned ISDE proof. The small-argument Bessel bounds are from
`CauchyMoments.BesselZeroBound` at the pinned Cauchy revision. -/

open CauchyMoments Filter MeasureTheory Set
open scoped ENNReal

namespace JointMoments

noncomputable section

private theorem adjacentBesselEnergy_upper_at_small_argument (a : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → t ≤ 1 → adjacentBesselEnergy a t ≤ C * t ^ (2 * a + 1) := by
  obtain ⟨A, hA, hJ⟩ := exists_realBesselJ_bound_zero a
  obtain ⟨B, hB, hL⟩ := exists_realBesselJ_bound_zero (a + 1)
  refine ⟨A ^ 2 + B ^ 2 + |2 * a + 1| * A * B, by positivity, fun t ht ht₁ => ?_⟩
  let j := realBesselJ a t
  let l := realBesselJ (a + 1) t
  have hlpow : t ^ (a + 1) ≤ t ^ a := by
    rw [Real.rpow_add ht, Real.rpow_one]
    exact mul_le_of_le_one_right (by positivity) ht₁
  have hj : |j| ≤ A * t ^ a := hJ t ht ht₁
  have hl : |l| ≤ B * t ^ (a + 1) := hL t ht ht₁
  have hl' : |l| ≤ B * t ^ a := hl.trans (mul_le_mul_of_nonneg_left hlpow hB.le)
  have hsqj : j ^ 2 ≤ (A * t ^ a) ^ 2 := by
    rw [← sq_abs j]
    exact pow_le_pow_left₀ (abs_nonneg j) hj _
  have hsql : l ^ 2 ≤ (B * t ^ a) ^ 2 := by
    rw [← sq_abs l]
    exact pow_le_pow_left₀ (abs_nonneg l) hl' _
  have hsquare (K : ℝ) : t * (K * t ^ a) ^ 2 = K ^ 2 * t ^ (2 * a + 1) := by
    rw [mul_pow, ← Real.rpow_two (t ^ a), ← Real.rpow_mul ht.le,
      show 2 * a + 1 = a * 2 + 1 by ring, Real.rpow_add ht, Real.rpow_one]
    ring
  have hfirst : t * (j ^ 2 + l ^ 2) ≤ (A ^ 2 + B ^ 2) * t ^ (2 * a + 1) := by
    calc
      _ ≤ t * ((A * t ^ a) ^ 2 + (B * t ^ a) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hsqj hsql) ht.le
      _ = _ := by rw [mul_add, hsquare, hsquare, add_mul]
  have hsecond : -((2 * a + 1) * j * l) ≤
      |2 * a + 1| * A * B * t ^ (2 * a + 1) := by
    calc
      _ ≤ |(2 * a + 1) * j * l| := neg_le_abs _
      _ = |2 * a + 1| * (|j| * |l|) := by simp only [abs_mul, mul_assoc]
      _ ≤ |2 * a + 1| * ((A * t ^ a) * (B * t ^ (a + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hj hl (abs_nonneg l) (by positivity)) (abs_nonneg _)
      _ = |2 * a + 1| * A * B * (t ^ a * t ^ (a + 1)) := by ring
      _ = _ := by
        rw [← Real.rpow_add ht, show a + (a + 1) = 2 * a + 1 by ring]
  change t * (j ^ 2 + l ^ 2) - (2 * a + 1) * j * l ≤ _
  rw [sub_eq_add_neg]
  calc
    _ ≤ (A ^ 2 + B ^ 2) * t ^ (2 * a + 1) +
        |2 * a + 1| * A * B * t ^ (2 * a + 1) := add_le_add hfirst hsecond
    _ = _ := by ring

/-- At large absolute positions the diagonal of Qiu's kernel is bounded by
a constant times `|x| ^ (-2*s-2)`, over the full real parameter range. -/
theorem exists_huaPickrellBesselKernel_diagonal_tail_le (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ |x| →
      ISDE.huaPickrellBesselKernel s x x ≤ C * |x| ^ (-2 * s - 2) := by
  obtain ⟨C, hC, hbound⟩ := adjacentBesselEnergy_upper_at_small_argument (s - 1 / 2)
  refine ⟨C / 2, by positivity, fun x hx => ?_⟩
  have hx₀ : 0 < |x| := zero_lt_one.trans_le hx
  have hsym : ISDE.huaPickrellBesselKernel s x x = ISDE.huaPickrellBesselKernel s |x| |x| := by
    rcases le_or_gt x 0 with hx' | hx'
    · rw [abs_of_nonpos hx', ISDE.huaPickrellBesselKernel_neg_neg]
    · rw [abs_of_pos hx']
  rw [hsym, ISDE.huaPickrellBesselKernel_diagonal_eq_adjacentBesselEnergy s |x| (by linarith) hx₀]
  have hpow : (|x|⁻¹) ^ (2 * (s - 1 / 2) + 1) = |x| ^ (-2 * s) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hx₀.le,
      show (-1 : ℝ) * (2 * (s - 1 / 2) + 1) = -2 * s by ring]
  calc
    _ ≤ (C * (|x|⁻¹) ^ (2 * (s - 1 / 2) + 1)) / (2 * |x| ^ 2) :=
      div_le_div_of_nonneg_right (hbound _ (inv_pos.mpr hx₀) (inv_le_one_of_one_le₀ hx)) (by positivity)
    _ = (C / 2) * (|x| ^ (-2 * s) * |x| ^ (-(2 : ℝ))) := by
      rw [hpow, Real.rpow_neg hx₀.le, Real.rpow_two]
      ring
    _ = _ := by rw [← Real.rpow_add hx₀, sub_eq_add_neg]

/-- The large-point correlation integral used in (19). -/
theorem lintegral_absRpow_huaPickrellBesselKernel_tail_lt_top (s p : ℝ)
    (hs : -(1 / 2 : ℝ) < s) (hps : p < 2 * s + 1) :
    (∫⁻ x in {x : ℝ | 1 < |x|},
      ENNReal.ofReal (|x| ^ p * ISDE.huaPickrellBesselKernel s x x)) < ∞ := by
  obtain ⟨C, hC, hle⟩ := exists_huaPickrellBesselKernel_diagonal_tail_le s hs
  let q := p - 2 * s - 2
  have hq : q < -1 := by dsimp [q]; linarith
  have hpos : IntegrableOn (fun x : ℝ => |x| ^ q) (Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt hq zero_lt_one).congr_fun _ measurableSet_Ioi
    intro x hx
    change x ^ q = |x| ^ q
    rw [abs_of_pos (zero_lt_one.trans (mem_Ioi.mp hx))]
  have hflip : (fun x : ℝ => -x) ⁻¹' Ioi 1 = Iio (-1) := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_Iio]
    constructor <;> intro hx <;> linarith
  have hneg : IntegrableOn (fun x : ℝ => |x| ^ q) (Iio (-1)) := by
    have hn := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 hpos
    simpa only [Function.comp_def, abs_neg, hflip] using hn
  have htail : {x : ℝ | 1 < |x|} = Iio (-1) ∪ Ioi 1 := by
    ext x
    simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Iio, mem_Ioi]
    constructor <;> intro h
    · rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rcases h with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hi : IntegrableOn (fun x : ℝ => C * |x| ^ q) {x : ℝ | 1 < |x|} := by
    rw [htail]
    exact (hneg.union hpos).const_mul C
  have hmeas : MeasurableSet {x : ℝ | 1 < |x|} := by
    rw [htail]
    exact measurableSet_Iio.union measurableSet_Ioi
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun x => ENNReal.ofReal (C * |x| ^ q)) ?_) ?_
  · filter_upwards [ae_restrict_mem hmeas] with x hx
    have hx' : 1 < |x| := hx
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ |x| ^ p * (C * |x| ^ (-2 * s - 2)) :=
        mul_le_mul_of_nonneg_left (hle x hx'.le) (Real.rpow_nonneg (abs_nonneg x) _)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add (zero_lt_one.trans hx')]
        congr 2
        unfold q
        ring
  · rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg x) _))]
    exact ENNReal.ofReal_lt_top

end

end JointMoments
