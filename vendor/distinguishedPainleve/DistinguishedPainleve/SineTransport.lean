import DistinguishedPainleve.Sine
import DistinguishedPainleve.Section2Cauchy
import InverseWishart.ReciprocalChamber
import ISDE.HuaPickrellZeroSineKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The reciprocal transport in the proof of Corollary 1.8, equations
(30)–(31) of arXiv:2009.04760v3. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace DistinguishedPainleve

noncomputable section

theorem sineKernelReciprocalGauge : SineKernelReciprocalGauge := by
  intro x y hx hy
  have hsign (a : ℝ) (ha : a ≠ 0) : Real.sign a = a / |a| := by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]
      field_simp
    · rw [Real.sign_of_pos h, abs_of_pos h, div_self ha]
  rw [JointMoments.huaPickrellKernel_eq_isde, hsign _ hx, hsign _ hy]
  by_cases hxy : x = y
  · subst y
    rw [ISDE.huaPickrellBesselKernel_zero_diagonal (inv_ne_zero hx), sineKernel, ite_eq_left rfl]
    field_simp [Real.pi_ne_zero, hx, abs_ne_zero.mpr hx]
  · have hi : x⁻¹ ≠ y⁻¹ := fun h => hxy (inv_injective h)
    rw [ISDE.huaPickrellBesselKernel_zero_offDiagonal (inv_ne_zero hx) (inv_ne_zero hy) hi,
      sineKernel, ite_eq_right hxy, inv_inv, inv_inv,
      show y - x = -(x - y) by ring, Real.sin_neg]
    field_simp [hx, hy, Real.pi_ne_zero, abs_ne_zero.mpr hx, abs_ne_zero.mpr hy,
      sub_ne_zero.mpr hxy, sub_ne_zero.mpr hi]
    ring

private def rowInv {k : ℕ} (x : JointMoments.Row k) : JointMoments.Row k := fun i => (x i)⁻¹

private theorem rowInv_involutive (k : ℕ) : Function.Involutive (@rowInv k) := by
  intro x
  funext i
  exact inv_inv (x i)

private theorem rowInv_rowInv {k : ℕ} (x : JointMoments.Row k) : rowInv (rowInv x) = x :=
  rowInv_involutive k x

private theorem measurable_rowInv (k : ℕ) : Measurable (@rowInv k) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).inv

private def sineDet {k : ℕ} (x : JointMoments.Row k) : ℝ :=
  (Matrix.of fun i j => sineKernel (x i) (x j)).det

private def huaPickrellDetZero {k : ℕ} (x : JointMoments.Row k) : ℝ :=
  (Matrix.of fun i j => JointMoments.huaPickrellKernel 0 (x i) (x j)).det

private def reciprocalJacobian {k : ℕ} (x : JointMoments.Row k) : ℝ := ∏ i, ((x i) ^ 2)⁻¹

private theorem det_diagonal_conjugation {k : ℕ} (d : Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix.of fun i j => d i * A i j * d j).det = (∏ i, d i) ^ 2 * A.det := by
  have h : (Matrix.of fun i j => d i * A i j * d j) = Matrix.diagonal d * A * Matrix.diagonal d := by
    ext i j
    simp
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  ring

private theorem reciprocalJacobian_mul_huaPickrellDetZero {k : ℕ} (x : JointMoments.Row k)
    (hx : ∀ i, x i ≠ 0) : reciprocalJacobian x * huaPickrellDetZero (rowInv x) = sineDet x := by
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    JointMoments.huaPickrellKernel 0 ((x i)⁻¹) ((x j)⁻¹)
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => sineKernel (x i) (x j)
  let d (i : Fin k) := |x i|⁻¹
  let s (i : Fin k) := Real.sign (x i)
  have hM : (Matrix.of fun i j => d i * A i j * d j) = (Matrix.of fun i j => s i * B i j * s j) := by
    ext i j
    change |x i|⁻¹ * JointMoments.huaPickrellKernel 0 ((x i)⁻¹) ((x j)⁻¹) * |x j|⁻¹ = _
    calc
      _ = JointMoments.huaPickrellKernel 0 ((x i)⁻¹) ((x j)⁻¹) / (|x i| * |x j|) := by
        rw [div_eq_mul_inv, mul_inv]
        ring
      _ = _ := sineKernelReciprocalGauge (x i) (x j) (hx i) (hx j)
  have hD := congrArg Matrix.det hM
  simp only [det_diagonal_conjugation] at hD
  have hJ : (∏ i, d i) ^ 2 = reciprocalJacobian x := by
    rw [reciprocalJacobian, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    change (|x i|⁻¹) ^ 2 = _
    rw [inv_pow, sq_abs]
  have hs : (∏ i, s i) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    have hi (i : Fin k) : s i ^ 2 = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero (x i) (hx i) with h | h <;> norm_num [s, h]
    simp only [hi, Finset.prod_const_one]
  rw [hJ, hs, one_mul] at hD
  exact hD

private def puncturedRows (k : ℕ) : Set (JointMoments.Row k) := {x | ∀ i, x i ≠ 0}

private theorem measurableSet_puncturedRows (k : ℕ) : MeasurableSet (puncturedRows k) := by
  have he : puncturedRows k = ⋂ i : Fin k, {x : JointMoments.Row k | x i ≠ 0} := by
    ext x
    simp [puncturedRows]
  rw [he]
  exact MeasurableSet.iInter fun i => ((measurable_pi_apply i) (measurableSet_singleton 0)).compl

private theorem ae_mem_puncturedRows (k : ℕ) :
    ∀ᵐ x ∂(volume : Measure (JointMoments.Row k)), x ∈ puncturedRows k := by
  change ∀ᵐ x ∂(volume : Measure (Fin k → ℝ)), ∀ i, x i ≠ 0
  rw [volume_pi, ae_all_iff]
  exact fun i => Measure.ae_eval_ne (fun _ : Fin k => (volume : Measure ℝ)) i 0

private theorem integral_rowInv {k : ℕ} (g : JointMoments.Row k → ℝ) :
    (Integrable g ↔ Integrable (fun x => reciprocalJacobian x * g (rowInv x))) ∧
    (∫ x, g x) = ∫ x, reciprocalJacobian x * g (rowInv x) := by
  have hInv : (fun x : JointMoments.Row k => fun i => 1 / x i) = rowInv := by
    funext x i
    exact one_div (x i)
  have hInvApply (x : JointMoments.Row k) : (fun i => 1 / x i) = rowInv x := congrFun hInv x
  have hImage : rowInv '' puncturedRows k = puncturedRows k := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact fun i => inv_ne_zero (hy i)
    · intro hx
      exact ⟨rowInv x, fun i => inv_ne_zero (hx i), rowInv_involutive k x⟩
  have hMeasure : (volume : Measure (JointMoments.Row k)).restrict (puncturedRows k) = volume := by
    calc
      _ = (volume : Measure (JointMoments.Row k)).restrict univ :=
        Measure.restrict_congr_set <| (ae_mem_puncturedRows k).mono fun _ hx => by simp [hx]
      _ = _ := Measure.restrict_univ
  have h := InverseWishart.integral_reciprocalOrthant_aux (c := 1) one_pos
    (measurableSet_puncturedRows k) (fun _ hx => hx)
    (by rw [hInv]; exact (rowInv_involutive k).injective.injOn) g
  dsimp only at h
  simpa only [hInv, hInvApply, hImage, IntegrableOn, hMeasure, reciprocalJacobian, one_pow, one_mul] using h

private theorem reciprocal_factorial_integral {k : ℕ} (f : JointMoments.Row k → ℝ) :
    (Integrable (fun x => f (rowInv x) * huaPickrellDetZero x) ↔
      Integrable (fun x => f x * sineDet x)) ∧
    (∫ x, f (rowInv x) * huaPickrellDetZero x) = ∫ x, f x * sineDet x := by
  have h := integral_rowInv (fun x => f (rowInv x) * huaPickrellDetZero x)
  have heq : (fun x => reciprocalJacobian x * (f (rowInv (rowInv x)) * huaPickrellDetZero (rowInv x)))
      =ᵐ[volume] (fun x => f x * sineDet x) := by
    filter_upwards [ae_mem_puncturedRows k] with x hx
    simp only [rowInv_involutive k x]
    rw [mul_left_comm, reciprocalJacobian_mul_huaPickrellDetZero x hx]
  exact ⟨h.1.trans (integrable_congr heq), h.2.trans (integral_congr_ae heq)⟩

theorem IsSinePointLaw.isHuaPickrellPointLaw {μ : ProbabilityMeasure JointMoments.Configuration}
    (hμ : IsSinePointLaw μ) : JointMoments.IsHuaPickrellPointLaw 0 μ := by
  intro k ε R hε f hk hf hf₀ hfB hfS
  let g : JointMoments.Row k → ℝ := fun x => f (rowInv x)
  have hgS (x : JointMoments.Row k) (hx : ¬ ∀ i, |x i| < ε⁻¹) : g x = 0 := by
    apply hfS
    intro hx'
    apply hx
    intro i
    have hi : ε < |(rowInv x) i| := (hx' i).1
    have hxi : x i ≠ 0 := by
      intro hz
      simp [rowInv, hz, hε.not_gt] at hi
    simpa only [rowInv, abs_inv] using
      (lt_inv_comm₀ hε (abs_pos.mpr hxi)).1 (by simpa only [rowInv, abs_inv] using hi)
  obtain ⟨hstat, hdensity, hInt⟩ := hμ k ε⁻¹ (inv_pos.mpr hε) g hk (hf.comp (measurable_rowInv k))
    (fun x => hf₀ _) (by obtain ⟨B, hB⟩ := hfB; exact ⟨B, fun x => hB _⟩) hgS
  have hStatistic (C : JointMoments.Configuration) :
      sineFactorialStatistic C k ε⁻¹ (inv_pos.mpr hε) g = C.factorialStatistic k ε hε f := by
    simp only [sineFactorialStatistic, inv_inv, g]
    change C.factorialStatistic k ε hε (fun x => f (rowInv (rowInv x))) = C.factorialStatistic k ε hε f
    simp only [rowInv_rowInv]
  simp only [hStatistic] at hstat hInt
  have hT := reciprocal_factorial_integral g
  simp only [g, rowInv_rowInv] at hT
  exact ⟨hstat, hT.1.mpr hdensity, hInt.trans hT.2.symm⟩

private theorem sineKernel_eq_sinc (x y : ℝ) : sineKernel x y = Real.sinc (x - y) / Real.pi := by
  by_cases h : x = y
  · subst y
    simp [sineKernel]
  · rw [sineKernel, ite_eq_right h, Real.sinc_of_ne_zero (sub_ne_zero.mpr h), div_div,
      mul_comm (x - y)]

private theorem continuous_sineDet (k : ℕ) : Continuous (@sineDet k) := by
  unfold sineDet
  simp only [sineKernel_eq_sinc]
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j =>
    (Real.continuous_sinc.comp ((continuous_apply i).sub (continuous_apply j))).div_const _

private theorem integrable_sineDensity {k : ℕ} {R : ℝ} {f : JointMoments.Row k → ℝ}
    (hf : Measurable f) (hf₀ : ∀ z, 0 ≤ f z) (hfB : ∃ M : ℝ, ∀ z, f z ≤ M)
    (hfS : ∀ z, (¬ ∀ i, |z i| < R) → f z = 0) :
    Integrable (fun z => f z * sineDet z) := by
  let K : Set (JointMoments.Row k) := univ.pi (fun _ : Fin k => Icc (-R) R)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M, hM⟩ := hfB
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_sineDet k).continuousOn
  have hInt : IntegrableOn (fun z => f z * sineDet z) K := by
    refine Measure.integrableOn_of_bounded (M := M * B) hK.measure_lt_top.ne
      (hf.mul (continuous_sineDet k).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [norm_mul, Real.norm_of_nonneg (hf₀ z)]
    exact mul_le_mul (hM z) (hB z hz) (norm_nonneg _) ((hf₀ z).trans (hM z))
  refine (hInt.integrable_indicator hK.measurableSet).congr (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ K
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz]
    change 0 = f z * sineDet z
    rw [hfS z (fun hall => hz (fun i _ => abs_le.mp (hall i).le)), zero_mul]

private def annularRows (k : ℕ) (ε R : ℝ) : Set (JointMoments.Row k) :=
  {x | ∀ i, ε < |x i| ∧ |x i| < R}

private theorem measurableSet_annularRows (k : ℕ) (ε R : ℝ) : MeasurableSet (annularRows k ε R) := by
  have he : annularRows k ε R = univ.pi (fun _ : Fin k => {x : ℝ | ε < |x| ∧ |x| < R}) := by
    ext x
    simp [annularRows]
  rw [he]
  exact MeasurableSet.univ_pi fun _ => ((isOpen_lt continuous_const continuous_abs).inter
    (isOpen_lt continuous_abs continuous_const)).measurableSet

private theorem eventually_abs_lt_nat_add_one (x : ℝ) : ∀ᶠ n : ℕ in atTop, |x| < (n : ℝ) + 1 := by
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |x|).mono fun n hn => by linarith

theorem isSinePointLaw_of_isHuaPickrellPointLaw_zero {μ : ProbabilityMeasure JointMoments.Configuration}
    (hμ : JointMoments.IsHuaPickrellPointLaw 0 μ) : IsSinePointLaw μ := by
  classical
  intro k R hR f hk hf hf₀ hfB hfS
  let ε := R⁻¹
  have hε : 0 < ε := inv_pos.mpr hR
  let g : JointMoments.Row k → ℝ := fun x => f (rowInv x)
  let gAnn (n : ℕ) : JointMoments.Row k → ℝ := (annularRows k ε ((n : ℝ) + 1)).indicator g
  let statAnn (n : ℕ) (C : JointMoments.Configuration) := C.factorialStatistic k ε hε (gAnn n)
  let stat (C : JointMoments.Configuration) := C.factorialStatistic k ε hε g
  let densAnn (n : ℕ) (x : JointMoments.Row k) := gAnn n (rowInv x) * sineDet x
  let dens (x : JointMoments.Row k) := f x * sineDet x
  have hgMeas (n : ℕ) : Measurable (gAnn n) :=
    (hf.comp (measurable_rowInv k)).indicator (measurableSet_annularRows k ε ((n : ℝ) + 1))
  have hgNonneg (n : ℕ) (x : JointMoments.Row k) : 0 ≤ gAnn n x :=
    Set.indicator_nonneg (fun x _ => hf₀ (rowInv x)) x
  have hgLe (n : ℕ) (x : JointMoments.Row k) : gAnn n x ≤ g x := by
    by_cases hx : x ∈ annularRows k ε ((n : ℝ) + 1)
    · exact (indicator_of_mem hx _).le
    · rw [show gAnn n x = 0 from indicator_of_notMem hx _]
      exact hf₀ (rowInv x)
  have hgBound (n : ℕ) : ∃ M : ℝ, ∀ x, gAnn n x ≤ M := by
    obtain ⟨M, hM⟩ := hfB
    exact ⟨M, fun x => (hgLe n x).trans (hM _)⟩
  have hgSupp (n : ℕ) (x : JointMoments.Row k) (hx : ¬ ∀ i, ε < |x i| ∧ |x i| < (n : ℝ) + 1) :
      gAnn n x = 0 := indicator_of_notMem (show x ∉ annularRows k ε ((n : ℝ) + 1) from hx) _
  have hStatMeas (n : ℕ) : Measurable (statAnn n) :=
    JointMoments.Configuration.measurable_factorialStatistic k ε ((n : ℝ) + 1) hε _
      (hgMeas n) (hgSupp n)
  have hStatNonneg (n : ℕ) (C : JointMoments.Configuration) : 0 ≤ statAnn n C :=
    Finset.sum_nonneg fun x _ => hgNonneg n x
  have hStatNonnegFinal (C : JointMoments.Configuration) : 0 ≤ stat C :=
    Finset.sum_nonneg fun x _ => hf₀ (rowInv x)
  have hStatLe (n : ℕ) (C : JointMoments.Configuration) : statAnn n C ≤ stat C :=
    Finset.sum_le_sum fun x _ => hgLe n x
  have hStatMono : Monotone statAnn := by
    intro n m hnm C
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ annularRows k ε ((n : ℝ) + 1)
    · have hx' : x ∈ annularRows k ε ((m : ℝ) + 1) := fun i =>
        ⟨(hx i).1, (hx i).2.trans_le (by exact_mod_cast Nat.succ_le_succ hnm)⟩
      change Set.indicator _ g x ≤ Set.indicator _ g x
      rw [indicator_of_mem hx, indicator_of_mem hx']
    · rw [show gAnn n x = 0 from indicator_of_notMem hx _]
      exact hgNonneg m x
  have hStatEventually (C : JointMoments.Configuration) : ∀ᶠ n in atTop, statAnn n C = stat C := by
    have htail : ∀ᶠ n : ℕ in atTop, ∀ x ∈ C.tail ε hε, |x| < (n : ℝ) + 1 :=
      (eventually_all_finset (C.tail ε hε)).2 fun x _ => eventually_abs_lt_nat_add_one x
    filter_upwards [htail] with n hn
    refine Finset.sum_congr rfl fun z hz => ?_
    have hMem (i : Fin k) : z i ∈ C.tail ε hε :=
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hz).1 i
    have hg : z ∈ annularRows k ε ((n : ℝ) + 1) := fun i =>
      ⟨((Set.Finite.mem_toFinset (C.finite_tail ε hε)).1 (hMem i)).2, hn _ (hMem i)⟩
    exact indicator_of_mem hg _
  have hStatLimit (C : JointMoments.Configuration) : Tendsto (fun n => statAnn n C) atTop (𝓝 (stat C)) := by
    have hEq : (fun n => statAnn n C) =ᶠ[atTop] (fun _ => stat C) := hStatEventually C
    exact tendsto_const_nhds.congr' hEq.symm
  have hIntegralAnn (n : ℕ) : Integrable (statAnn n) μ.toMeasure ∧ Integrable (densAnn n) ∧
      (∫ C, statAnn n C ∂μ.toMeasure) = ∫ x, densAnn n x := by
    obtain ⟨h₁, h₂, h₃⟩ := hμ k ε ((n : ℝ) + 1) hε (gAnn n) hk (hgMeas n) (hgNonneg n)
      (hgBound n) (hgSupp n)
    have hT := reciprocal_factorial_integral (fun x => gAnn n (rowInv x))
    simp only [rowInv_rowInv] at hT
    exact ⟨h₁, hT.1.mp h₂, h₃.trans hT.2⟩
  have hDensInt : Integrable dens := integrable_sineDensity hf hf₀ hfB hfS
  have hDensLe (n : ℕ) (x : JointMoments.Row k) : ‖densAnn n x‖ ≤ ‖dens x‖ := by
    by_cases hx : rowInv x ∈ annularRows k ε ((n : ℝ) + 1)
    · have h : gAnn n (rowInv x) = f x := by
        rw [show gAnn n (rowInv x) = g (rowInv x) from indicator_of_mem hx _]
        change f (rowInv (rowInv x)) = f x
        rw [rowInv_rowInv]
      simp only [densAnn, dens, h, le_rfl]
    · have h : gAnn n (rowInv x) = 0 := indicator_of_notMem hx _
      simp only [densAnn, h, zero_mul, norm_zero, norm_nonneg]
  have hDensLimit : ∀ᵐ x ∂(volume : Measure (JointMoments.Row k)),
      Tendsto (fun n => densAnn n x) atTop (𝓝 (dens x)) := by
    filter_upwards [ae_mem_puncturedRows k] with x hx
    have hLarge : ∀ᶠ n : ℕ in atTop, ∀ i : Fin k, |(rowInv x) i| < (n : ℝ) + 1 :=
      eventually_all.2 fun i => eventually_abs_lt_nat_add_one ((rowInv x) i)
    apply tendsto_const_nhds.congr'
    filter_upwards [hLarge] with n hn
    by_cases hs : ∀ i, |x i| < R
    · have h : rowInv x ∈ annularRows k ε ((n : ℝ) + 1) := fun i =>
        ⟨by simpa only [rowInv, abs_inv] using (inv_lt_inv₀ hR (abs_pos.mpr (hx i))).2 (hs i), hn i⟩
      have h' : gAnn n (rowInv x) = g (rowInv x) := indicator_of_mem h _
      simp only [dens, densAnn, h', g, rowInv_rowInv]
    · have he : g (rowInv x) = 0 := by simp only [g, rowInv_rowInv, hfS x hs]
      have he' : gAnn n (rowInv x) = 0 := by
        change (annularRows k ε ((n : ℝ) + 1)).indicator g (rowInv x) = 0
        simp [Set.indicator, he]
      simp only [dens, densAnn, hfS x hs, he', zero_mul]
  have hLIntBound (n : ℕ) : (∫⁻ C, ENNReal.ofReal (statAnn n C) ∂μ.toMeasure) ≤
      ENNReal.ofReal (∫ x, ‖dens x‖) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hIntegralAnn n).1 (ae_of_all _ (hStatNonneg n)),
      (hIntegralAnn n).2.2]
    refine ENNReal.ofReal_le_ofReal (integral_mono (hIntegralAnn n).2.1 hDensInt.norm fun x => ?_)
    exact (by simpa only [Real.norm_eq_abs] using le_abs_self (densAnn n x) :
      densAnn n x ≤ ‖densAnn n x‖).trans (hDensLe n x)
  have hSup (C : JointMoments.Configuration) : ENNReal.ofReal (stat C) =
      ⨆ n, ENNReal.ofReal (statAnn n C) := by
    apply le_antisymm
    · obtain ⟨n, hn⟩ := (hStatEventually C).exists
      rw [← hn]
      exact le_iSup (fun n => ENNReal.ofReal (statAnn n C)) n
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (hStatLe n C)
  have hStatInt : Integrable stat μ.toMeasure := by
    have hMeas : AEStronglyMeasurable stat μ.toMeasure :=
      aestronglyMeasurable_of_tendsto_ae _ (fun n => (hStatMeas n).aestronglyMeasurable)
        (ae_of_all _ hStatLimit)
    refine ⟨hMeas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hStatNonnegFinal)).2 ?_⟩
    calc
      _ = ∫⁻ C, ⨆ n, ENNReal.ofReal (statAnn n C) ∂μ.toMeasure := lintegral_congr_ae (ae_of_all _ hSup)
      _ = ⨆ n, ∫⁻ C, ENNReal.ofReal (statAnn n C) ∂μ.toMeasure :=
        lintegral_iSup (fun n => (hStatMeas n).ennreal_ofReal)
          (fun n m hnm C => ENNReal.ofReal_le_ofReal (hStatMono hnm C))
      _ ≤ ENNReal.ofReal (∫ x, ‖dens x‖) := iSup_le hLIntBound
      _ < ∞ := ENNReal.ofReal_lt_top
  have hLeft : Tendsto (fun n => ∫ C, statAnn n C ∂μ.toMeasure) atTop (𝓝 (∫ C, stat C ∂μ.toMeasure)) :=
    tendsto_integral_of_dominated_convergence stat (fun n => (hStatMeas n).aestronglyMeasurable)
      hStatInt (fun n => ae_of_all _ fun C => by
        rw [Real.norm_of_nonneg (hStatNonneg n C)]
        exact hStatLe n C) (ae_of_all _ hStatLimit)
  have hRight : Tendsto (fun n => ∫ x, densAnn n x) atTop (𝓝 (∫ x, dens x)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖dens x‖)
      (fun n => (hIntegralAnn n).2.1.aestronglyMeasurable) hDensInt.norm
      (fun n => ae_of_all _ (hDensLe n)) hDensLimit
  exact ⟨hStatInt, hDensInt,
    tendsto_nhds_unique hLeft (hRight.congr (fun n => (hIntegralAnn n).2.2.symm))⟩

private def reciprocalEmbedding : ℝ ↪ ℝ := ⟨fun x => x⁻¹, inv_injective⟩

/-- The points of the sine configuration with absolute value strictly below
`R`, expressed on the prescribed reciprocal carrier. -/
def sinePointsInWindow (C : JointMoments.Configuration) (R : ℝ) (hR : 0 < R) : Finset ℝ :=
  (C.tail R⁻¹ (inv_pos.mpr hR)).map reciprocalEmbedding

theorem mem_sinePointsInWindow (C : JointMoments.Configuration) {R y : ℝ} (hR : 0 < R) :
    y ∈ sinePointsInWindow C R hR ↔ y ∈ (fun x : ℝ => x⁻¹) '' C.points ∧ |y| < R := by
  classical
  have hCut {x : ℝ} (hx : x ∈ C.points) : |x⁻¹| < R ↔ R⁻¹ < |x| := by
    have hx₀ : x ≠ 0 := fun h => C.zero_not_mem (h ▸ hx)
    rw [abs_inv, ← inv_lt_inv₀ (abs_pos.mpr hx₀) (inv_pos.mpr hR), inv_inv] at *
  change y ∈ (C.tail R⁻¹ (inv_pos.mpr hR)).map reciprocalEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := (Set.Finite.mem_toFinset (C.finite_tail R⁻¹ (inv_pos.mpr hR))).1 hx
    exact ⟨⟨x, hx'.1, rfl⟩, (hCut hx'.1).2 hx'.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, (Set.Finite.mem_toFinset (C.finite_tail R⁻¹ (inv_pos.mpr hR))).2
      ⟨hx, (hCut hx).1 hy⟩, rfl⟩

/-- The finite inverse-point sum in (31) is exactly the Hua–Pickrell cutoff
sum, with the strict cutoff and the prescribed sequence of radii. -/
theorem sum_sinePointsInWindow_inv_eq_cutoffSum (C : JointMoments.Configuration) (m : ℕ) :
    (∑ y ∈ sinePointsInWindow C (((m : ℝ) + 1) ^ 2) (by positivity), y⁻¹) = C.cutoffSum m := by
  unfold sinePointsInWindow JointMoments.Configuration.cutoffSum
  rw [Finset.sum_map]
  simp only [reciprocalEmbedding, Function.Embedding.coeFn_mk, inv_inv, one_div]

/-- Corollary 1.8. The reciprocal carrier and the cutoff are the ones used
by the Hua–Pickrell configuration at zero. -/
theorem corollary1_8 : Corollary1_8 := by
  obtain ⟨hLaw, hUnique, hCutoff⟩ := xLaw_configuration_spec 0 zeroParameter_admissible
  refine ⟨⟨JointMoments.huaPickrellConfiguration 0 zeroParameter_admissible,
    isSinePointLaw_of_isHuaPickrellPointLaw_zero hLaw,
    fun μ hμ => hUnique μ hμ.isHuaPickrellPointLaw⟩, ?_⟩
  intro μ hμ
  rw [hUnique μ hμ.isHuaPickrellPointLaw]
  exact ⟨hCutoff, xLaw_zero_hasDensity⟩

end

end DistinguishedPainleve
