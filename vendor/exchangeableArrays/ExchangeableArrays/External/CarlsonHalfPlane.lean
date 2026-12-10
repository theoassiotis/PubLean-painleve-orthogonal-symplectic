module

public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The bounded right-half-plane uniqueness principle for the even-integer continuation in Section 4. The argument of `CircJacMoments.CarlsonHalfPlane` is expressed here in a separate namespace with Mathlib imports. 





-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Topology BigOperators

namespace ExchangeableArrays.External

private def rightOpen : Set ℂ := {z | 0 < z.re}
private def rightClosed : Set ℂ := {z | 0 ≤ z.re}

private theorem isOpen_rightOpen : IsOpen rightOpen :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem closure_rightOpen : closure rightOpen = rightClosed :=
  Complex.closure_setOfPred_lt_re 0

/-- The real-centered half-plane Blaschke factor. -/
private def halfPlaneFactor (a : ℝ) (z : ℂ) : ℂ := (z - (a : ℂ)) / (z + (a : ℂ))

/-- Division by the Blaschke factor, with the value at the zero filled by
the derivative. -/
private def removeHalfPlaneZero (f : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  (z + (a : ℂ)) * dslope f (a : ℂ) z

private theorem halfPlaneFactor_denom_ne {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 ≤ z.re) :
    z + (a : ℂ) ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hh
  linarith

private theorem factor_removeHalfPlaneZero {f : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hf : f a = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    f z = removeHalfPlaneZero f a z * halfPlaneFactor a z := by
  have h := sub_smul_dslope_of_zero hf z
  rw [smul_eq_mul] at h
  rw [← h]
  unfold removeHalfPlaneZero halfPlaneFactor
  field_simp [halfPlaneFactor_denom_ne ha hz]

private theorem differentiableOn_removeHalfPlaneZero {f : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hf : DifferentiableOn ℂ f rightOpen) :
    DifferentiableOn ℂ (removeHalfPlaneZero f a) rightOpen := by
  have hmem : (a : ℂ) ∈ rightOpen := by simpa only [rightOpen, mem_ofPred_eq, Complex.ofReal_re]
  exact (differentiableOn_id.add_const _).mul
    ((Complex.differentiableOn_dslope (isOpen_rightOpen.mem_nhds hmem)).mpr hf)

private theorem continuousOn_removeHalfPlaneZero {f : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hd : DifferentiableOn ℂ f rightOpen) (hf : ContinuousOn f rightClosed) :
    ContinuousOn (removeHalfPlaneZero f a) rightClosed := by
  have hmem : (a : ℂ) ∈ rightOpen := by simpa only [rightOpen, mem_ofPred_eq, Complex.ofReal_re]
  have hnhds : rightOpen ∈ 𝓝 (a : ℂ) := isOpen_rightOpen.mem_nhds hmem
  have hc : rightClosed ∈ 𝓝 (a : ℂ) := mem_of_superset hnhds fun w hw =>
    show 0 ≤ w.re from (show 0 < w.re from hw).le
  exact (continuousOn_id.add_const _).mul
    ((continuousOn_dslope hc).mpr ⟨hf, hd.differentiableAt hnhds⟩)

private theorem norm_removeHalfPlaneZero {f : ℂ → ℂ} {a : ℝ} (hf : f a = 0)
    {z : ℂ} (hz : z ≠ (a : ℂ)) :
    ‖removeHalfPlaneZero f a z‖ = ‖f z‖ * (‖z + (a : ℂ)‖ / ‖z - (a : ℂ)‖) := by
  simp only [removeHalfPlaneZero, dslope_of_ne _ hz, slope_def_module, hf, sub_zero,
    smul_eq_mul, norm_mul, norm_inv, div_eq_mul_inv]
  ring

private theorem norm_add_real_eq_norm_sub_real_on_axis {z : ℂ} (hz : z.re = 0) (a : ℝ) :
    ‖z + (a : ℂ)‖ = ‖z - (a : ℂ)‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hz, zero_add,
    zero_sub, add_zero, sub_zero, neg_mul_neg]

private theorem norm_removeHalfPlaneZero_le_axis {f : ℂ → ℂ} {a M : ℝ} (ha : 0 < a)
    (hf : f a = 0) (hM : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M) {z : ℂ} (hz : z.re = 0) :
    ‖removeHalfPlaneZero f a z‖ ≤ M := by
  have hza : z ≠ (a : ℂ) := by
    intro h
    rw [h, Complex.ofReal_re] at hz
    linarith
  rw [norm_removeHalfPlaneZero hf hza, norm_add_real_eq_norm_sub_real_on_axis hz,
    div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza)), mul_one]
  exact hM z (le_of_eq hz.symm)

private theorem norm_removeHalfPlaneZero_le_far {f : ℂ → ℂ} {a M q : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hM0 : 0 ≤ M) (hf : f a = 0)
    (hM : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M) {z : ℂ}
    (hz : 0 ≤ z.re) (hfar : a + 2 * a / q ≤ ‖z‖) :
    ‖removeHalfPlaneZero f a z‖ ≤ (1 + q) * M := by
  have hdist : 2 * a / q ≤ ‖z - (a : ℂ)‖ := by
    have h := norm_sub_norm_le z (a : ℂ)
    rw [Complex.norm_of_nonneg ha.le] at h
    linarith
  have hdist0 : 0 < ‖z - (a : ℂ)‖ := (div_pos (by positivity) hq).trans_le hdist
  have hza : z ≠ (a : ℂ) := sub_ne_zero.mp (norm_ne_zero_iff.mp hdist0.ne')
  have hTriangle : ‖z + (a : ℂ)‖ ≤ ‖z - (a : ℂ)‖ + 2 * a := by
    have h := norm_add_le (z - (a : ℂ)) (↑(2 * a) : ℂ)
    rw [show z - (a : ℂ) + (↑(2 * a) : ℂ) = z + (a : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)] at h
    exact h
  have hratio : ‖z + (a : ℂ)‖ / ‖z - (a : ℂ)‖ ≤ 1 + q := by
    apply (div_le_iff₀ hdist0).mpr
    have h := (div_le_iff₀ hq).mp hdist
    nlinarith only [hTriangle, h]
  rw [norm_removeHalfPlaneZero hf hza, mul_comm (1 + q) M]
  exact mul_le_mul (hM z hz) hratio (by positivity) hM0

private theorem norm_removeHalfPlaneZero_le {f : ℂ → ℂ} {a M : ℝ} (ha : 0 < a)
    (hd : DifferentiableOn ℂ f rightOpen) (hc : ContinuousOn f rightClosed)
    (hf : f a = 0) (hM : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M) :
    ∀ z : ℂ, 0 ≤ z.re → ‖removeHalfPlaneZero f a z‖ ≤ M := by
  intro z hz
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (by simp))
  rcases eq_or_lt_of_le hz with hz0 | hz'
  · exact norm_removeHalfPlaneZero_le_axis ha hf hM hz0.symm
  let g := removeHalfPlaneZero f a
  suffices h : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), ‖g z‖ ≤ (1 + q) * M by
    have ht : Tendsto (fun q : ℝ => (1 + q) * M) (𝓝[>] (0 : ℝ)) (𝓝 M) := by
      have hT := ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).const_add 1).mul_const M
      simpa only [id_eq, add_zero, one_mul] using hT.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    exact ge_of_tendsto ht h
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : 0 < q := hq
  let R : ℝ := max (‖z‖ + 1) (a + 2 * a / q)
  let U : Set ℂ := rightOpen ∩ ball 0 R
  have hU : IsOpen U := isOpen_rightOpen.inter isOpen_ball
  have hC : closure U ⊆ rightClosed := by
    rw [← closure_rightOpen]
    exact closure_mono inter_subset_left
  have hDU : DiffContOnCl ℂ g U :=
    ⟨(differentiableOn_removeHalfPlaneZero ha hd).mono inter_subset_left,
      (continuousOn_removeHalfPlaneZero ha hd hc).mono hC⟩
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (inter_subset_right : U ⊆ ball 0 R)) hDU ?_
    (subset_closure (show z ∈ U from ⟨hz', mem_ball_zero_iff.mpr (by dsimp [R]; linarith [le_max_left (‖z‖ + 1) (a + 2 * a / q)])⟩))
  intro w hw
  have hwc : 0 ≤ w.re := hC hw.1
  rcases eq_or_lt_of_le hwc with hw0 | hw'
  · exact (norm_removeHalfPlaneZero_le_axis ha hf hM hw0.symm).trans (by nlinarith only [mul_nonneg hq'.le hM0])
  · have hwR : R ≤ ‖w‖ := by
      by_contra! h
      have hI : w ∈ interior U := by
        rw [hU.interior_eq]
        exact ⟨hw', mem_ball_zero_iff.mpr h⟩
      exact hw.2 hI
    exact norm_removeHalfPlaneZero_le_far ha hq' hM0 hf hM hwc
      ((le_max_right (‖z‖ + 1) (a + 2 * a / q)).trans hwR)

private def evenZero (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1)

private theorem evenZero_pos (n : ℕ) : 0 < evenZero n := by
  unfold evenZero
  positivity

private theorem evenZero_least (n : ℕ) : 2 ≤ evenZero n := by
  unfold evenZero
  linarith only [Nat.cast_nonneg (α := ℝ) n]

private theorem evenZero_cast (n : ℕ) : (evenZero n : ℂ) = 2 * ((n : ℂ) + 1) := by
  unfold evenZero
  push_cast
  rfl

private theorem halfPlaneFactor_ne_zero {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (hxa : x ≠ a) : halfPlaneFactor a (x : ℂ) ≠ 0 := by
  unfold halfPlaneFactor
  apply div_ne_zero _ (halfPlaneFactor_denom_ne ha (by rwa [Complex.ofReal_re]))
  rw [← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hxa)

private theorem norm_halfPlaneFactor_le {x : ℝ} (hx : 1 ≤ x) (hx' : x < 2) (j : ℕ) :
    ‖halfPlaneFactor (evenZero j) (x : ℂ)‖ ≤ (evenZero j - 1) / (evenZero j + 1) := by
  let a := evenZero j
  have ha : 0 < a := evenZero_pos j
  have hax : x < a := hx'.trans_le (evenZero_least j)
  have hsum : 0 < x + a := by linarith
  have hsum' : 0 < a + 1 := by linarith
  change ‖halfPlaneFactor a (x : ℂ)‖ ≤ _
  rw [halfPlaneFactor, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_neg (sub_neg.mpr hax), abs_of_pos hsum,
    neg_sub]
  apply (div_le_div_iff₀ hsum hsum').mpr
  change (a - x) * (a + 1) ≤ (a - 1) * (x + a)
  nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hx)]

private theorem prod_evenZero_ratios (n : ℕ) :
    (∏ j ∈ Finset.range n, (evenZero j - 1) / (evenZero j + 1)) =
      1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, evenZero, Nat.cast_succ]
    have h₁ : 0 < (2 : ℝ) * n + 1 := by positivity
    have h₂ : 0 < (2 : ℝ) * ((n : ℝ) + 1) + 1 := by positivity
    field_simp
    ring

/-- Bounded Carlson uniqueness on the right half-plane. The values at positive
even integers determine a bounded holomorphic function that is continuous up
to the imaginary axis. -/
theorem carlsonHalfPlane_eq_zero {f : ℂ → ℂ} {M : ℝ}
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.re})
    (hM : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M)
    (hZ : ∀ n : ℕ, f (2 * ((n : ℂ) + 1)) = 0) :
    ∀ z : ℂ, 0 ≤ z.re → f z = 0 := by
  let G : ℕ → ℂ → ℂ := Nat.rec f (fun n g => removeHalfPlaneZero g (evenZero n))
  have hG0 : G 0 = f := rfl
  have hGs (n : ℕ) : G (n + 1) = removeHalfPlaneZero (G n) (evenZero n) := rfl
  have hG (n : ℕ) : DifferentiableOn ℂ (G n) rightOpen ∧ ContinuousOn (G n) rightClosed ∧
      (∀ z : ℂ, 0 ≤ z.re → ‖G n z‖ ≤ M) ∧ (∀ k : ℕ, n ≤ k → G n (evenZero k : ℂ) = 0) := by
    induction n with
    | zero => exact ⟨hd, hc, hM, fun k _ => by rw [hG0, evenZero_cast, hZ]⟩
    | succ n ih =>
      obtain ⟨hdn, hcn, hMn, hZn⟩ := ih
      have ha := evenZero_pos n
      rw [hGs]
      refine ⟨differentiableOn_removeHalfPlaneZero ha hdn,
        continuousOn_removeHalfPlaneZero ha hdn hcn,
        norm_removeHalfPlaneZero_le ha hdn hcn (hZn n le_rfl) hMn, ?_⟩
      intro k hk
      have hnk : n < k := hk
      have hne : evenZero k ≠ evenZero n := by
        have hcast : (n : ℝ) < k := by exact_mod_cast hnk
        unfold evenZero
        intro h
        linarith
      have he := factor_removeHalfPlaneZero ha (hZn n le_rfl) (z := (evenZero k : ℂ))
        (by simpa only [Complex.ofReal_re] using (evenZero_pos k).le)
      rw [hZn k hnk.le, eq_comm, mul_eq_zero] at he
      exact he.resolve_right (halfPlaneFactor_ne_zero ha (evenZero_pos k).le hne)
  have hFact (n : ℕ) (z : ℂ) (hz : 0 ≤ z.re) :
      f z = G n z * ∏ j ∈ Finset.range n, halfPlaneFactor (evenZero j) z := by
    induction n with
    | zero => simp only [hG0, Finset.prod_range_zero, mul_one]
    | succ n ih =>
      have hE := factor_removeHalfPlaneZero (evenZero_pos n) ((hG n).2.2.2 n le_rfl) hz
      rw [ih, hE, hGs, Finset.prod_range_succ]
      ring
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (by simp))
  have hreal (x : ℝ) (hx : 1 ≤ x) (hx' : x < 2) : f (x : ℂ) = 0 := by
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hxC : 0 ≤ (x : ℂ).re := by simpa only [Complex.ofReal_re]
    have hBounds (n : ℕ) : ‖f (x : ℂ)‖ ≤ M * (1 / (2 * (n : ℝ) + 1)) := by
      rw [hFact n _ hxC, norm_mul, Complex.norm_prod, ← prod_evenZero_ratios]
      exact mul_le_mul ((hG n).2.2.1 _ hxC)
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => norm_halfPlaneFactor_le hx hx' j)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM0
    have hDiv : Tendsto (fun n : ℕ => ((2 : ℝ) * n + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
    have hlim : Tendsto (fun n : ℕ => M * (1 / (2 * (n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [one_div, mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hDiv).const_mul M
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim (Eventually.of_forall hBounds))
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), f w = 0 := by
    rw [frequently_iff_seq_forall]
    let x (n : ℕ) : ℝ := 1 + ((2 : ℝ) + n)⁻¹
    have h₁ (n : ℕ) : 1 < x n := by
      dsimp [x]
      exact lt_add_of_pos_right _ (by positivity)
    have h₂ (n : ℕ) : x n < 2 := by
      have h : (1 : ℝ) < 2 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have := inv_lt_one_of_one_lt₀ h
      dsimp [x]
      linarith
    refine ⟨fun n => (x n : ℂ), ?_, fun n => hreal _ (h₁ n).le (h₂ n)⟩
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have ht : Tendsto (fun n : ℕ => 2 + (n : ℝ)) atTop atTop :=
        tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
      have ht' : Tendsto x atTop (𝓝 1) := by
        simpa only [x, Function.comp_def, add_zero] using (tendsto_inv_atTop_zero.comp ht).const_add (1 : ℝ)
      simpa only [Complex.ofReal_one] using tendsto_ofReal_iff.mpr ht'
    · exact Eventually.of_forall fun n => by
        have hne : (x n : ℂ) ≠ 1 := by
          intro h
          have he := congrArg Complex.re h
          simp only [Complex.ofReal_re, Complex.one_re] at he
          exact (ne_of_gt (h₁ n)) he
        exact hne
  have hInt : EqOn f (fun _ : ℂ => (0 : ℂ)) rightOpen :=
    (hd.analyticOnNhd isOpen_rightOpen).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (convex_halfSpace_re_gt 0).isPreconnected
      (by simp) hfreq
  have hCl : EqOn f (fun _ : ℂ => (0 : ℂ)) rightClosed :=
    hInt.of_subset_closure hc continuousOn_const
      (fun w hw => show 0 ≤ w.re from (show 0 < w.re from hw).le)
      (by rw [closure_rightOpen])
  exact hCl

private theorem norm_one_add_le_twice {z : ℂ} (hz : 0 ≤ z.re) :
    1 + ‖z‖ ≤ 2 * ‖(1 : ℂ) + z‖ := by
  have hOne : 1 ≤ ‖(1 : ℂ) + z‖ := by
    calc
      1 ≤ |((1 : ℂ) + z).re| := by
        rw [Complex.add_re, Complex.one_re, abs_of_nonneg (by linarith)]
        linarith
      _ ≤ _ := Complex.abs_re_le_norm _
  have hNorm : ‖z‖ ≤ ‖(1 : ℂ) + z‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, zero_add]
    nlinarith only [hz]
  linarith

/-- Carlson uniqueness with the polynomial and real-direction exponential
growth admitted by the Section 4 continuation. -/
theorem carlsonHalfPlane_eq_zero_of_growth {f : ℂ → ℂ} {C A : ℝ} {m : ℕ}
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.re})
    (hM : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * (1 + ‖z‖) ^ m * Real.exp (A * z.re))
    (hZ : ∀ n : ℕ, f (2 * ((n : ℂ) + 1)) = 0) :
    ∀ z : ℂ, 0 ≤ z.re → f z = 0 := by
  let g (z : ℂ) : ℂ := f z * Complex.exp (-(A : ℂ) * z) / ((1 : ℂ) + z) ^ m
  have hDen (z : ℂ) (hz : 0 ≤ z.re) : ((1 : ℂ) + z) ^ m ≠ 0 := by
    apply pow_ne_zero
    simpa only [Complex.ofReal_one, add_comm] using
      halfPlaneFactor_denom_ne (a := (1 : ℝ)) one_pos hz
  have hExp : Differentiable ℂ (fun w : ℂ => Complex.exp (-(A : ℂ) * w)) :=
    (differentiable_id.const_mul _).cexp
  have hPow : Differentiable ℂ (fun w : ℂ => ((1 : ℂ) + w) ^ m) :=
    (differentiable_id.const_add _).pow _
  have hDg : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} := by
    intro z hz
    exact ((hd z hz).mul (hExp z).differentiableWithinAt).div (hPow z).differentiableWithinAt
      (hDen z (show 0 < z.re from hz).le)
  have hCg : ContinuousOn g {z : ℂ | 0 ≤ z.re} :=
    (hc.mul hExp.continuous.continuousOn).div hPow.continuous.continuousOn hDen
  have hC : 0 ≤ C := by
    simpa using (norm_nonneg (f 0)).trans (hM 0 (by simp))
  have hMg (z : ℂ) (hz : 0 ≤ z.re) : ‖g z‖ ≤ C * (2 : ℝ) ^ m := by
    have hPos : 0 < ‖(1 : ℂ) + z‖ ^ m := by
      simpa only [norm_pow] using norm_pos_iff.mpr (hDen z hz)
    have hRat : (1 + ‖z‖) ^ m / ‖(1 : ℂ) + z‖ ^ m ≤ (2 : ℝ) ^ m := by
      apply (div_le_iff₀ hPos).mpr
      simpa only [mul_pow] using
        pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖z‖) (norm_one_add_le_twice hz) m
    have hExpNorm : ‖Complex.exp (-(A : ℂ) * z)‖ = Real.exp (-(A * z.re)) := by
      rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    have hExpCancel : Real.exp (A * z.re) * Real.exp (-(A * z.re)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [g]
    rw [norm_div, norm_mul, norm_pow, hExpNorm]
    calc
      _ ≤ (C * (1 + ‖z‖) ^ m * Real.exp (A * z.re)) * Real.exp (-(A * z.re)) /
          ‖(1 : ℂ) + z‖ ^ m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM z hz) (Real.exp_pos _).le) hPos.le
      _ = C * ((1 + ‖z‖) ^ m / ‖(1 : ℂ) + z‖ ^ m) := by
        rw [mul_assoc (C * (1 + ‖z‖) ^ m), hExpCancel, mul_one, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hRat hC
  have hZg (n : ℕ) : g (2 * ((n : ℂ) + 1)) = 0 := by simp [g, hZ n]
  intro z hz
  have hg : g z = 0 := carlsonHalfPlane_eq_zero hDg hCg hMg hZg z hz
  have hmul : f z * Complex.exp (-(A : ℂ) * z) = 0 := by
    have h := (div_eq_iff (hDen z hz)).mp hg
    simpa only [zero_mul] using h
  exact (mul_eq_zero.mp hmul).resolve_right (Complex.exp_ne_zero _)

end ExchangeableArrays.External

end
