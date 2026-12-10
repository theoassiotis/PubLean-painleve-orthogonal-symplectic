module

public import SineBetaBKT.Statements
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Averaging the interval count of a monotone phase against the independent
periodic terminal angle. The deterministic computation uses all integer
crossings and keeps the same half-open endpoint convention throughout. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set MeasureTheory
open scoped ENNReal Function

namespace SineBetaBKT.PhasePalmCount

/-- The number of translates of an angle in the half-open phase interval. -/
def angleCount (L u v θ : ℝ) : ℝ≥0∞ :=
  ∑' k : ℤ, (Ioc u v).indicator (fun _ => (1 : ℝ≥0∞)) (θ+(k:ℝ)*L)

theorem measurable_angleCount_of_endpoints {Ω : Type*} [MeasurableSpace Ω]
    {u v θ : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) (hθ : Measurable θ) (L : ℝ) :
    Measurable (fun w => angleCount L (u w) (v w) (θ w)) := by
  unfold angleCount
  apply Measurable.tsum
  intro k
  let y := fun w => θ w+(k:ℝ)*L
  have hy : Measurable y := hθ.add_const _
  have hset : MeasurableSet {w | u w < y w ∧ y w ≤ v w} :=
    (measurableSet_lt hu hy).inter (measurableSet_le hy hv)
  exact measurable_const.indicator hset

theorem angleCount_eq_ncard {L : ℝ} (hL : 0 < L) (u v θ : ℝ) :
    angleCount L u v θ = ({k : ℤ | θ+(k:ℝ)*L ∈ Ioc u v}.ncard : ℝ≥0∞) := by
  let s := {k : ℤ | θ+(k:ℝ)*L ∈ Ioc u v}
  have hs : s = Ioc ⌊(u-θ)/L⌋ ⌊(v-θ)/L⌋ := by
    ext k
    change (u < θ+(k:ℝ)*L ∧ θ+(k:ℝ)*L ≤ v) ↔
      ⌊(u-θ)/L⌋ < k ∧ k ≤ ⌊(v-θ)/L⌋
    rw [Int.floor_lt, Int.le_floor, div_lt_iff₀ hL, le_div_iff₀ hL]
    constructor
    · intro h
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · intro h
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hf : s.Finite := hs ▸ Set.finite_Ioc _ _
  change angleCount L u v θ = (s.ncard : ℝ≥0∞)
  have he : angleCount L u v θ = ∑' _ : s, (1:ℝ≥0∞) := by
    exact (tsum_subtype s (fun _ => (1:ℝ≥0∞))).symm
  rw [he, ENNReal.tsum_set_one, ← hf.cast_ncard_eq]
  simp

/-- For a continuous strictly increasing terminal phase on a spectral
interval, its actual level-crossing count is the angle lattice count. -/
theorem count_eq_angleCount {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ)
    {x y : ℝ} (hxy : x ≤ y) (hg : ContinuousOn g (Icc x y))
    (hmon : StrictMonoOn g (Icc x y)) (θ : ℝ) {c : Configuration}
    (hc : c.val = {r | ∃ k : ℤ, θ+(k:ℝ)*L = g r}) :
    ((c.val ∩ Ioc x y).ncard : ℝ≥0∞) = angleCount L (g x) (g y) θ := by
  let z (k : ℤ) := θ+(k:ℝ)*L
  let A := {k : ℤ | z k ∈ Ioc (g x) (g y)}
  let B := range z ∩ Ioc (g x) (g y)
  have hz : Function.Injective z := by
    intro i j hij
    have he : (i:ℝ) = (j:ℝ) := by
      apply (mul_right_cancel₀ hL.ne')
      exact add_left_cancel hij
    exact_mod_cast he
  have hAB : BijOn z A B := by
    refine ⟨fun k hk => ⟨mem_range_self k,hk⟩, hz.injOn, ?_⟩
    rintro r ⟨⟨k,hk⟩, hr⟩
    refine ⟨k, ?_, hk⟩
    change z k ∈ Ioc (g x) (g y)
    rwa [hk]
  have hCg : BijOn g (c.val ∩ Ioc x y) B := by
    have himage := hg.image_Ioc_of_strictMonoOn hxy hmon
    refine ⟨?_, hmon.injOn.mono (fun _ hr => Ioc_subset_Icc_self hr.2), ?_⟩
    · intro r hr
      refine ⟨?_, ?_⟩
      · have hr' : r ∈ {r | ∃ k : ℤ, θ+(k:ℝ)*L = g r} := hc ▸ hr.1
        exact hr'
      · rw [← himage]
        exact mem_image_of_mem g hr.2
    · intro a ha
      have ha' : a ∈ g '' Ioc x y := himage ▸ ha.2
      obtain ⟨r,hr,rfl⟩ := ha'
      refine ⟨r,⟨?_,hr⟩,rfl⟩
      rw [hc]
      exact ha.1
  rw [angleCount_eq_ncard hL, hCg.ncard_eq, ← hAB.ncard_eq]

private def periodCell (L : ℝ) (k : ℤ) : Set ℝ := Ico ((k:ℝ)*L) (((k:ℝ)+1)*L)

private theorem iUnion_periodCell {L : ℝ} (hL : 0 < L) : (⋃ k : ℤ, periodCell L k) = univ := by
  apply eq_univ_of_forall
  intro r
  refine mem_iUnion.2 ⟨⌊r/L⌋, ?_⟩
  exact ⟨(le_div_iff₀ hL).mp (Int.floor_le _), (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)⟩

private theorem disjoint_periodCell {L : ℝ} (hL : 0 < L) :
    Pairwise (Disjoint on periodCell L) := by
  intro i j hij
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)).symm
  apply Set.disjoint_left.2
  intro r hi hj
  have hij' : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr h)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hij' hL.le).trans hj.1)) hi.2

/-- Unfolding the periodic terminal angle turns the mean count into one
set integral over the unwrapped phase interval. -/
theorem lintegral_angleCount {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hp : Function.Periodic f L) (u v : ℝ) :
    (∫⁻ θ in Ico (0:ℝ) L, f θ * angleCount L u v θ) = ∫⁻ r in Ioc u v, f r := by
  let H (r : ℝ) := (Ioc u v).indicator f r
  have hH : Measurable H := hf.indicator measurableSet_Ioc
  have hrep (θ : ℝ) :
      f θ*angleCount L u v θ = ∑' k : ℤ, H (θ+(k:ℝ)*L) := by
    rw [angleCount, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro k
    by_cases hk : θ+(k:ℝ)*L ∈ Ioc u v
    · simp only [H, indicator_of_mem hk, mul_one]
      exact ((hp.int_mul k) θ).symm
    · simp only [H, indicator_of_notMem hk, mul_zero]
  simp only [hrep]
  rw [lintegral_tsum (β := ℤ) (f := fun k θ => H (θ+(k:ℝ)*L))
    (fun k => (hH.comp (measurable_id.add_const ((k:ℝ)*L))).aemeasurable)]
  have hpiece (k : ℤ) :
      (∫⁻ θ in Ico (0:ℝ) L, H (θ+(k:ℝ)*L)) = ∫⁻ r in periodCell L k, H r := by
    let T := fun r : ℝ => r+(k:ℝ)*L
    have hpre : T ⁻¹' periodCell L k = Ico (0:ℝ) L := by
      ext r
      change (((k:ℝ)*L ≤ r+(k:ℝ)*L) ∧ r+(k:ℝ)*L < ((k:ℝ)+1)*L) ↔ 0 ≤ r ∧ r < L
      constructor <;> (rintro ⟨h₁,h₂⟩; constructor <;> linarith)
    rw [← hpre]
    exact (measurePreserving_add_right (volume : Measure ℝ) ((k:ℝ)*L)).setLIntegral_comp_preimage
      measurableSet_Ico hH
  simp only [hpiece]
  rw [← lintegral_iUnion (μ := (volume : Measure ℝ)) (s := periodCell L)
      (fun _ => measurableSet_Ico) (disjoint_periodCell hL) H,
    iUnion_periodCell hL, Measure.restrict_univ]
  exact lintegral_indicator measurableSet_Ioc f

end SineBetaBKT.PhasePalmCount
