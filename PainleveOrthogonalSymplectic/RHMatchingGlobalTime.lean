module

public import PainleveOrthogonalSymplectic.RHMatchingGlobalOriginTime
public import PainleveOrthogonalSymplectic.RHMatchingTimeOperator
public import PainleveOrthogonalSymplectic.RHMatchingAngular
import all PainleveOrthogonalSymplectic.RHMatchingBounds
import all PainleveOrthogonalSymplectic.RHMatchingTimeOperator
import all PainleveOrthogonalSymplectic.RHMatchingCircle
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Global positive-time estimates for the actual matching-circle symbol. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology Matrix Matrix.Norms.Operator ContDiff

open private iteratedDeriv_cexp_real iteratedDeriv_matrix_basis iteratedDeriv_linear_apply
  contDiffAt_cexp_real contDiffAt_rhMatchingCore rhConjugator rhConjugator_apply
  from PainleveOrthogonalSymplectic.RHMatchingBounds
open private iteratedDeriv_rhEntry from PainleveOrthogonalSymplectic.RHMatchingTimeOperator
open private norm_rhEntry_le measurable_relativeCircleJump from PainleveOrthogonalSymplectic.RHMatchingCircle

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private theorem norm_iteratedDeriv_cexp_real_le_on_Icc {c : ℂ} {x x₀ x₁ : ℝ} {k : ℕ} {R : ℝ}
    (hR : 0 < R) (hx₀ : 0 < x₀) (hc : ‖c‖ ≤ R⁻¹) (hx : x ∈ Icc x₀ x₁) :
    ‖iteratedDeriv k (fun y : ℝ => Complex.exp (c * (y : ℂ))) x‖ ≤
      (R⁻¹) ^ k * Real.exp (R⁻¹ * max x₁ 0) := by
  have hX : 0 < x := hx₀.trans_le hx.1
  have hw : ‖c * (x : ℂ)‖ ≤ R⁻¹ * max x₁ 0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
    exact (mul_le_mul_of_nonneg_right hc hX.le).trans ((mul_le_mul_of_nonneg_left
      (hx.2.trans (le_max_left _ _)) (inv_nonneg.mpr hR.le)))
  rw [iteratedDeriv_cexp_real, norm_mul, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc _)
    ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hw)) (norm_nonneg _) (by positivity)

private theorem exists_norm_iteratedDeriv_originCauchy_mul_cexp_le_on_Icc (a : ℝ)
    {R x₀ x₁ : ℝ} (hR : 0 < R) (hx₀ : 0 < x₀) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ c : ℂ, ‖c‖ ≤ R⁻¹ → ∀ x ∈ Icc x₀ x₁,
        ‖iteratedDeriv k (fun y : ℝ => rhOriginCauchy a y ξ * Complex.exp (c * (y : ℂ))) x‖ ≤ C := by
  choose C hC hBounds using
    fun j => exists_norm_iteratedDeriv_rhOriginCauchy_le_on_circle_Icc a j hR hx₀ (x₁ := x₁)
  let K (j : ℕ) : ℝ := (k.choose j : ℝ) * C j * ((R⁻¹) ^ (k - j) * Real.exp (R⁻¹ * max x₁ 0))
  let S := ∑ j ∈ Finset.range (k + 1), K j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => by have hcj := (hC j).le; unfold K; positivity
  refine ⟨S + 1, by positivity, ?_⟩
  intro ξ hξ hslit c hc x hx
  have hf : ContDiffAt ℝ k (fun y => rhOriginCauchy a y ξ) x :=
    ((contDiffOn_rhOriginCauchy_time a hslit).contDiffAt (Ioi_mem_nhds (hx₀.trans_le hx.1))).of_le (by simp)
  rw [iteratedDeriv_fun_mul hf (contDiffAt_cexp_real c k x)]
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1),
        ‖(k.choose j : ℂ) * iteratedDeriv j (fun y : ℝ => rhOriginCauchy a y ξ) x *
          iteratedDeriv (k - j) (fun y : ℝ => Complex.exp (c * (y : ℂ))) x‖ := norm_sum_le _ _
    _ ≤ S := by
      apply Finset.sum_le_sum
      intro j _
      have hF := hBounds j ξ hξ hslit x hx
      have hCj := (hC j).le
      have hE := norm_iteratedDeriv_cexp_real_le_on_Icc (k := k - j) hR hx₀ hc hx
      simp only [norm_mul, Complex.norm_natCast]
      unfold K
      gcongr
    _ ≤ S + 1 := le_add_of_nonneg_right zero_le_one

private theorem exists_norm_iteratedDeriv_rhMatchingCore_le_on_Icc {a R x₀ x₁ : ℝ}
    (ha : -1 < a) (hR : 0 < R) (hx₀ : 0 < x₀) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ c : ℂ, ‖c‖ ≤ R⁻¹ → ∀ x ∈ Icc x₀ x₁,
        ‖iteratedDeriv k (fun y : ℝ => rhMatchingCore (rhOriginCauchy a 0 ξ)
          (rhOriginCauchy a y ξ) (c * (y : ℂ))) x‖ ≤ C := by
  obtain ⟨C, hC, hB⟩ := exists_norm_iteratedDeriv_originCauchy_mul_cexp_le_on_Icc a hR hx₀ k
    (x₁ := x₁)
  obtain ⟨C₀, hC₀, hZero⟩ := exists_norm_rhOriginCauchy_zero_le_on_circle ha hR
  let D := R⁻¹ ^ k * Real.exp (R⁻¹ * max x₁ 0)
  let E₁ : RHMatrix := Matrix.single 0 0 1
  let E₂ : RHMatrix := Matrix.single 0 1 1
  let E₃ : RHMatrix := Matrix.single 1 1 1
  let K := 1 + D * ‖E₁‖ + (C + C₀ * D) * ‖E₂‖ + D * ‖E₃‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro ξ hξ hslit c hc x hx
  let f (y : ℝ) := rhOriginCauchy a y ξ
  let p (y : ℝ) := Complex.exp (c * (y : ℂ))
  let m (y : ℝ) := Complex.exp ((-c) * (y : ℂ))
  let q (y : ℝ) := f y * m y - f 0 * p y
  have hf : ContDiffAt ℝ k f x :=
    ((contDiffOn_rhOriginCauchy_time a hslit).contDiffAt (Ioi_mem_nhds (hx₀.trans_le hx.1))).of_le (by simp)
  have hp : ContDiffAt ℝ k p x := contDiffAt_cexp_real c k x
  have hm : ContDiffAt ℝ k m x := contDiffAt_cexp_real (-c) k x
  have hq : ContDiffAt ℝ k q x := (hf.mul hm).sub ((contDiffAt_const (c := f 0)).mul hp)
  have hc' : ‖-c‖ ≤ R⁻¹ := by rwa [norm_neg]
  have hdp : ‖iteratedDeriv k p x‖ ≤ D := norm_iteratedDeriv_cexp_real_le_on_Icc hR hx₀ hc hx
  have hdm : ‖iteratedDeriv k m x‖ ≤ D := norm_iteratedDeriv_cexp_real_le_on_Icc hR hx₀ hc' hx
  have hdq : ‖iteratedDeriv k q x‖ ≤ C + C₀ * D := by
    change ‖iteratedDeriv k (fun y => f y * m y - f 0 * p y) x‖ ≤ _
    rw [iteratedDeriv_fun_sub (hf.mul hm) ((contDiffAt_const (c := f 0)).mul hp),
      iteratedDeriv_const_mul (f 0) hp]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have hb := hB ξ hξ hslit (-c) hc' x hx
    exact add_le_add hb (mul_le_mul (hZero ξ hξ hslit) hdp (norm_nonneg _) hC₀.le)
  have he : (fun y : ℝ => rhMatchingCore (f 0) (f y) (c * (y : ℂ))) =
      fun y => p y • E₁ + q y • E₂ + m y • E₃ := by
    funext y
    simp only [rhMatchingCore_eq_basis, p, q, m, E₁, E₂, E₃, neg_mul]
  change ‖iteratedDeriv k (fun y : ℝ => rhMatchingCore (f 0) (f y) (c * (y : ℂ))) x‖ ≤ _
  rw [he, iteratedDeriv_fun_add ((hp.smul_const E₁).add (hq.smul_const E₂))
    (hm.smul_const E₃), iteratedDeriv_fun_add (hp.smul_const E₁) (hq.smul_const E₂),
    iteratedDeriv_matrix_basis hp, iteratedDeriv_matrix_basis hq, iteratedDeriv_matrix_basis hm]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  simp only [norm_smul]
  have hA := mul_le_mul_of_nonneg_right (hdp) (norm_nonneg E₁)
  have hB := mul_le_mul_of_nonneg_right hdq (norm_nonneg E₂)
  have hC' := mul_le_mul_of_nonneg_right (hdm) (norm_nonneg E₃)
  dsimp only [K]
  linarith

/-- All matrix time jets of the relative matching factor are bounded on
every compact positive time interval and fixed slit matching circle. -/
theorem exists_norm_iteratedDeriv_rhLocalTheta_matchingJump_le_on_Icc {a R x₀ x₁ : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hx₀ : 0 < x₀) (hA : ContinuousOn A (Metric.sphere 0 R)) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ x ∈ Icc x₀ x₁,
        ‖iteratedDeriv k (fun y : ℝ =>
          rhQuotient (rhLocalTheta A a y ξ) (rhLocalTheta A a 0 ξ)) x‖ ≤ C := by
  have hAdjc : ContinuousOn (fun ξ => (A ξ).adjugate) (Metric.sphere 0 R) :=
    continuous_id.matrix_adjugate.comp_continuousOn hA
  have hcompact : IsCompact (Metric.sphere (0 : ℂ) R) := isCompact_sphere _ _
  obtain ⟨M, hM⟩ := (hcompact.image_of_continuousOn hA).isBounded.exists_norm_le
  obtain ⟨M', hM'⟩ := (hcompact.image_of_continuousOn hAdjc).isBounded.exists_norm_le
  obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_rhMatchingCore_le_on_Icc ha hR hx₀ k (x₁ := x₁)
  refine ⟨max M 1 * C * max M' 1, by positivity, ?_⟩
  intro ξ hξ hslit x hx
  let B (y : ℝ) := rhMatchingCore (rhOriginCauchy a 0 ξ) (rhOriginCauchy a y ξ) (ξ⁻¹ * (y : ℂ))
  have hf : ContDiffAt ℝ k (fun y : ℝ => rhOriginCauchy a y ξ) x :=
    ((contDiffOn_rhOriginCauchy_time a hslit).contDiffAt (Ioi_mem_nhds (hx₀.trans_le hx.1))).of_le (by simp)
  have hB : ContDiffAt ℝ k B x := contDiffAt_rhMatchingCore hf _ _
  have hEq : (fun y : ℝ => rhQuotient (rhLocalTheta A a y ξ) (rhLocalTheta A a 0 ξ)) =
      rhConjugator (A ξ) ∘ B := by
    funext y
    rw [rhLocalTheta_jump_eq_conj a y (Complex.slitPlane_ne_zero hslit), Function.comp_apply,
      rhConjugator_apply]
    simp only [B, div_eq_mul_inv, mul_comm (↑y : ℂ) ξ⁻¹]
  have hnorm : ‖ξ‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hξ
  have hc : ‖ξ⁻¹‖ ≤ R⁻¹ := by rw [norm_inv, hnorm]
  have hAZ : ‖A ξ‖ ≤ max M 1 := (hM _ ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  have hAD : ‖(A ξ).adjugate‖ ≤ max M' 1 := (hM' _ ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  have hNorm : ‖iteratedDeriv k (rhConjugator (A ξ) ∘ B) x‖ =
      ‖A ξ * iteratedDeriv k B x * (A ξ).adjugate‖ :=
    congrArg (fun V : RHMatrix => ‖V‖) ((iteratedDeriv_linear_apply (rhConjugator (A ξ)) hB).trans
      (rhConjugator_apply _ _))
  rw [hEq, hNorm]
  calc
    _ ≤ ‖A ξ‖ * ‖iteratedDeriv k B x‖ * ‖(A ξ).adjugate‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ max M 1 * C * max M' 1 := by
      have hC' := hBound ξ hξ hslit ξ⁻¹ hc x hx
      gcongr


variable {T : ℝ}

/-- The actual angular representatives have uniform time-jet bounds on
every compact positive interval. The cutoff representative is constant at
the excluded point. -/
theorem exists_norm_iteratedDeriv_relativeCircleJump_entry_le_on_Icc {a R x₀ x₁ : ℝ}
    {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hx₀ : 0 < x₀)
    (hA : ContinuousOn A (Metric.sphere 0 R)) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ t : AddCircle T, ∀ i j : Fin 2, ∀ x ∈ Icc x₀ x₁,
      ‖iteratedDeriv k (fun y => relativeCircleJump A a y R t i j) x‖ ≤ C := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_rhLocalTheta_matchingJump_le_on_Icc
    ha hR hx₀ hA k (x₁ := x₁)
  refine ⟨C + 1, by positivity, fun t i j x hx => ?_⟩
  let z := circleRadialPoint R t
  by_cases hz : z ∈ Metric.ball 0 1 ∩ Complex.slitPlane
  · let Q : ℝ → RHMatrix := fun y => rhQuotient (rhLocalTheta A a y z) (rhLocalTheta A a 0 z)
    have he : (fun y => relativeCircleJump A a y R t i j) =
        fun y => (Q y - 1) i j := by
      funext y
      simp only [relativeCircleJump, z, ite_eq_left hz, Q]
    have hEqQ : Q = rhConjugator (A z) ∘ (fun y : ℝ =>
        rhMatchingCore (rhOriginCauchy a 0 z) (rhOriginCauchy a y z) (z⁻¹ * (y : ℂ))) := by
      funext y
      dsimp only [Q, Function.comp_apply]
      rw [rhLocalTheta_jump_eq_conj a y (Complex.slitPlane_ne_zero hz.2), rhConjugator_apply]
      simp only [div_eq_mul_inv, mul_comm (↑y : ℂ) z⁻¹]
    have hx' : 0 < x := hx₀.trans_le hx.1
    have hF : ContDiffAt ℝ k (fun y => rhOriginCauchy a y z) x :=
      ((contDiffOn_rhOriginCauchy_time a hz.2).contDiffAt (Ioi_mem_nhds hx')).of_le (by simp)
    have hQ : ContDiffAt ℝ k Q x := by
      rw [hEqQ]
      exact (rhConjugator (A z)).contDiff.contDiffAt.comp x (contDiffAt_rhMatchingCore hF _ _)
    have hSub : ContDiffAt ℝ k (fun y => Q y - 1) x := hQ.sub contDiffAt_const
    have hs : z ∈ Metric.sphere (0 : ℂ) R := by
      simp only [Metric.mem_sphere, dist_zero_right, z, norm_circleRadialPoint, abs_of_pos hR]
    have hOne : ‖iteratedDeriv k (fun _ : ℝ => (1 : RHMatrix)) x‖ ≤ 1 := by
      by_cases hk : k = 0 <;> simp [iteratedDeriv_const, hk]
    rw [he, iteratedDeriv_rhEntry hSub, iteratedDeriv_fun_sub hQ contDiffAt_const]
    exact (norm_rhEntry_le _ i j).trans ((norm_sub_le _ _).trans
      (add_le_add (hBound z hs hz.2 x hx) hOne))
  · have he : (fun y => relativeCircleJump A a y R t i j) = fun _ => (0 : ℂ) := by
      funext y
      simp only [relativeCircleJump, z, ite_eq_right hz, Matrix.zero_apply]
    rw [he, iteratedDeriv_const]
    simp only [ite_self, norm_zero]
    positivity

variable [Fact (0 < T)]

/-- The angular perturbation is Lipschitz in time uniformly on every
compact positive interval. -/
theorem exists_norm_relativeCircleJump_sub_le_on_Icc {a R x₀ x₁ : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hx₀ : 0 < x₀)
    (hA : ContinuousOn A (Metric.sphere 0 R)) :
    ∃ C > (0 : ℝ), ∀ t : AddCircle T, ∀ i j : Fin 2, ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc x₀ x₁,
      ‖relativeCircleJump A a y R t i j - relativeCircleJump A a x R t i j‖ ≤ C * |y - x| := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_relativeCircleJump_entry_le_on_Icc
    (T := T) ha hR hx₀ hA 1 (x₁ := x₁)
  refine ⟨C, hC, fun t i j x hx y hy => ?_⟩
  have hD (z : ℝ) (hz : z ∈ Icc x₀ x₁) :
      DifferentiableAt ℝ (fun u => relativeCircleJump A a u R t i j) z :=
    (contDiffAt_relativeCircleJump_time_entry A a R t i j (hx₀.trans_le hz.1)).differentiableAt (by simp)
  have hB (z : ℝ) (hz : z ∈ Icc x₀ x₁) :
      ‖deriv (fun u => relativeCircleJump A a u R t i j) z‖ ≤ C := by
    simpa only [iteratedDeriv_one] using hBound t i j z hz
  simpa only [Real.norm_eq_abs] using
    (convex_Icc x₀ x₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hD z hz).hasDerivAt.hasDerivWithinAt) hB hx hy

private theorem continuousOn_matrixCircleLInf_of_relativeCircleJump_add {a R : ℝ} {A : ℂ → RHMatrix}
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {g : Fin 2 → Fin 2 → AddCircle T → ℂ}
    (ha : -1 < a) (hR : 0 < R) (hA : ContinuousOn A (Metric.sphere 0 R))
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => relativeCircleJump A a x R t i j + g i j t) :
    ContinuousOn Δ (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  let W := Icc (x / 2) (x + 1)
  have hW : W ∈ 𝓝 x := Icc_mem_nhds (half_lt_self hx') (lt_add_one x)
  have hxW : x ∈ W := mem_of_mem_nhds hW
  obtain ⟨C, hC, hB⟩ := exists_norm_relativeCircleJump_sub_le_on_Icc (T := T)
    ha hR (half_pos hx') hA (x₁ := x + 1)
  have hLip : LipschitzOnWith ⟨C, hC.le⟩ Δ W := by
    apply (lipschitzOnWith_iff_dist_le_mul).mpr
    intro y hy z hz
    rw [dist_eq_norm, Real.dist_eq]
    change ‖Δ y - Δ z‖ ≤ C * |y - z|
    refine norm_matrixCircleLInf_le_of_ae_bound (mul_nonneg hC.le (abs_nonneg _)) fun i j => ?_
    filter_upwards [Lp.coeFn_sub (Δ y i j) (Δ z i j),
      hRep y ((half_pos hx').trans_le hy.1) i j,
      hRep z ((half_pos hx').trans_le hz.1) i j] with t hSub hy' hz'
    change ‖(Δ y i j - Δ z i j) t‖ ≤ C * |y - z|
    rw [hSub, Pi.sub_apply, hy', hz', add_sub_add_right_eq_sub]
    exact hB t i j z hz y hy
  exact ((hLip.continuousOn x hxW).continuousAt hW).continuousWithinAt

/-- Any family representing the actual continuous full matching jump in
matrix L∞ is continuous at every positive time. -/
theorem continuousOn_matrixCircleLInf_actualMatchingSymbol {a R : ℝ} {A : ℂ → RHMatrix}
    {J : ℝ → MatrixCircleLInf (Fin 2) T}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hRep : ∀ x > 0, ∀ i j, (J x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => rhMatchingExtension A a x (circleRadialPoint R t) i j) :
    ContinuousOn J (Ioi 0) := by
  have hS : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro ξ hξ
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hξ]
  apply continuousOn_matrixCircleLInf_of_relativeCircleJump_add (g := fun i j _ => (1 : RHMatrix) i j)
    ha hR (hA.continuousOn.mono hS)
  intro x hx i j
  filter_upwards [hRep x hx i j,
    relativeCircleJump_ae_eq_rhMatchingExtension_entry (T := T) ha hx.le hR hR₁ hA i j] with t hJ hRel
  rw [hJ, hRel, Matrix.sub_apply, sub_add_cancel]

/-- Any family representing the actual matching defect `J-1` in matrix L∞
is continuous at every positive time. -/
theorem continuousOn_matrixCircleLInf_actualMatchingDefect {a R : ℝ} {A : ℂ → RHMatrix}
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j) :
    ContinuousOn Δ (Ioi 0) := by
  have hS : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro ξ hξ
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hξ]
  apply continuousOn_matrixCircleLInf_of_relativeCircleJump_add (g := fun _ _ _ => 0)
    ha hR (hA.continuousOn.mono hS)
  intro x hx i j
  simpa only [add_zero] using (hRep x hx i j).trans
    (relativeCircleJump_ae_eq_rhMatchingExtension_entry (T := T) ha hx.le hR hR₁ hA i j).symm

private theorem contDiffAt_iteratedDeriv_relativeCircleJump
    (A : ℂ → RHMatrix) (a R : ℝ) (t : AddCircle T) (i j : Fin 2) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (iteratedDeriv k (fun y => relativeCircleJump A a y R t i j)) x := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using contDiffAt_relativeCircleJump_time_entry A a R t i j hx
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

private theorem aestronglyMeasurable_iteratedDeriv_relativeCircleJump
    {a R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) (i j : Fin 2) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    AEStronglyMeasurable (fun t : AddCircle T =>
      iteratedDeriv k (fun y => relativeCircleJump A a y R t i j) x) AddCircle.haarAddCircle := by
  induction k generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero]
    have hE : Continuous (fun V : RHMatrix => V i j) := by fun_prop
    exact (hE.measurable.comp (measurable_relativeCircleJump (T := T) (R := R) ha hx.le hA)).aestronglyMeasurable
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    let h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
    have ht : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hp⟩
    let F (t : AddCircle T) : ℝ → ℂ :=
      iteratedDeriv k (fun y => relativeCircleJump A a y R t i j)
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => (h n)⁻¹ • (F t (x + h n) - F t x))
    · intro n
      exact ((ih (add_pos hx (hp n))).sub (ih hx)).const_smul ((h n)⁻¹)
    · apply ae_of_all
      intro t
      have hf := ((contDiffAt_iteratedDeriv_relativeCircleJump A a R t i j k hx).differentiableAt
        (by simp)).hasDerivAt
      simpa only [Function.comp_def, F] using hf.tendsto_slope_zero_right.comp ht

private theorem memLp_iteratedDeriv_relativeCircleJump
    {a R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) (i j : Fin 2) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    MemLp (fun t : AddCircle T => iteratedDeriv k (fun y => relativeCircleJump A a y R t i j) x)
      ∞ AddCircle.haarAddCircle := by
  have hS : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro ξ hξ
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hξ]
  obtain ⟨C, _, hBound⟩ := exists_norm_iteratedDeriv_relativeCircleJump_entry_le_on_Icc
    (T := T) ha hR hx (hA.continuousOn.mono hS) k (x₁ := x)
  exact MemLp.of_bound (aestronglyMeasurable_iteratedDeriv_relativeCircleJump ha hA i j k hx) C
    (ae_of_all _ fun t => hBound t i j x ⟨le_rfl, le_rfl⟩)

private def relativeCircleJumpJetLInf {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (k : ℕ) (x : ℝ) : MatrixCircleLInf (Fin 2) T :=
  if hx : 0 < x then fun i j => (memLp_iteratedDeriv_relativeCircleJump ha hR hR₁ hA i j k hx).toLp _
  else 0

private theorem coeFn_relativeCircleJumpJetLInf {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (k : ℕ) {x : ℝ} (hx : 0 < x) (i j : Fin 2) :
    (relativeCircleJumpJetLInf (T := T) ha hR hR₁ hA k x i j : AddCircle T → ℂ)
      =ᵐ[AddCircle.haarAddCircle]
        fun t => iteratedDeriv k (fun y => relativeCircleJump A a y R t i j) x := by
  simpa only [relativeCircleJumpJetLInf, dite_eq_left hx] using
    (memLp_iteratedDeriv_relativeCircleJump (T := T) ha hR hR₁ hA i j k hx).coeFn_toLp

private theorem hasDerivAt_relativeCircleJumpJetLInf {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (relativeCircleJumpJetLInf (T := T) ha hR hR₁ hA k)
      (relativeCircleJumpJetLInf (T := T) ha hR hR₁ hA (k + 1) x) x := by
  let lo := x / 2
  let hi := x + 1
  have hlo : 0 < lo := half_pos hx
  have hwin : Icc lo hi ∈ 𝓝 x := Icc_mem_nhds (half_lt_self hx) (lt_add_one x)
  have hxw : x ∈ Icc lo hi := mem_of_mem_nhds hwin
  have hS : Metric.sphere (0 : ℂ) R ⊆ Metric.ball 0 1 := by
    intro ξ hξ
    rwa [Metric.mem_ball, Metric.mem_sphere.mp hξ]
  obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_relativeCircleJump_entry_le_on_Icc
    (T := T) ha hR hlo (hA.continuousOn.mono hS) (k + 2) (x₁ := hi)
  apply hasDerivAt_matrixCircleLInf_of_uniform_quadratic hC.le
  filter_upwards [hwin] with y hy
  intro i j
  filter_upwards [coeFn_relativeCircleJumpJetLInf (T := T) ha hR hR₁ hA k (hlo.trans_le hy.1) i j,
    coeFn_relativeCircleJumpJetLInf (T := T) ha hR hR₁ hA k hx i j,
    coeFn_relativeCircleJumpJetLInf (T := T) ha hR hR₁ hA (k + 1) hx i j] with t hy' hx' hd'
  rw [hy', hx', hd']
  let f : ℝ → ℂ := fun z => relativeCircleJump A a z R t i j
  have hTaylor := norm_timeTaylor_remainder_le_sq (f := iteratedDeriv k f) (convex_Icc lo hi)
    hxw hy hC.le (fun z hz => contDiffAt_iteratedDeriv_relativeCircleJump A a R t i j k
      (hlo.trans_le hz.1)) ?_
  · simpa only [iteratedDeriv_succ] using hTaylor
  · intro z hz
    have h := hBound t i j z hz
    simpa only [f, show k + 2 = (k + 1) + 1 by omega, show (2 : ℕ) = 1 + 1 by rfl,
      iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using h

private theorem contDiffOn_relativeCircleJumpJetLInf_zero {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) :
    ContDiffOn ℝ ∞ (relativeCircleJumpJetLInf (T := T) ha hR hR₁ hA 0) (Ioi 0) := by
  let F (k : ℕ) := relativeCircleJumpJetLInf (T := T) ha hR hR₁ hA k
  have hAt (k : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (F k) (F (k + 1) x) x :=
    hasDerivAt_relativeCircleJumpJetLInf ha hR hR₁ hA k hx
  have hEq : ∀ k : ℕ, EqOn (iteratedDeriv k (F 0)) (F k) (Ioi 0) := by
    intro k
    induction k with
    | zero =>
      rw [iteratedDeriv_zero]
      intro x hx
      rfl
    | succ k ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hEq' : iteratedDeriv k (F 0) =ᶠ[𝓝 x] F k := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ih hy
      rw [hEq'.deriv_eq]
      exact (hAt k hx).deriv
  apply contDiffOn_of_differentiableOn_deriv
  intro k _
  apply DifferentiableOn.congr (fun x hx => (hAt k hx).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hx]
  exact hEq k hx

/-- Every matrix L∞ family representing the actual matching defect is smooth
at all positive times. The iterated scalar representatives and uniform
quadratic remainders produce genuine derivatives in the L∞ norm. -/
theorem contDiffOn_matrixCircleLInf_actualMatchingDefect {a R : ℝ} {A : ℂ → RHMatrix}
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j) :
    ContDiffOn ℝ ∞ Δ (Ioi 0) := by
  apply (contDiffOn_relativeCircleJumpJetLInf_zero (T := T) ha hR hR₁ hA).congr
  intro x hx
  funext i j
  apply Lp.ext
  have hx' : 0 < x := hx
  exact (hRep x hx' i j).trans
    ((relativeCircleJump_ae_eq_rhMatchingExtension_entry (T := T) ha hx'.le hR hR₁ hA i j).symm.trans
      (by simpa only [iteratedDeriv_zero] using
        (coeFn_relativeCircleJumpJetLInf (T := T) ha hR hR₁ hA 0 hx' i j).symm))

/-- The actual continuous full jump is smooth in matrix L∞ at all positive times. -/
theorem contDiffOn_matrixCircleLInf_actualMatchingSymbol {a R : ℝ} {A : ℂ → RHMatrix}
    {J : ℝ → MatrixCircleLInf (Fin 2) T}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1))
    (hRep : ∀ x > 0, ∀ i j, (J x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => rhMatchingExtension A a x (circleRadialPoint R t) i j) :
    ContDiffOn ℝ ∞ J (Ioi 0) := by
  let I : MatrixCircleLInf (Fin 2) T := fun i j =>
    ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := T)) ℂ
      (ContinuousMap.const (AddCircle T) ((1 : RHMatrix) i j))
  have hI (i j : Fin 2) : (I i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun _ => (1 : RHMatrix) i j :=
    ContinuousMap.coeFn_toLp _ _ (p := ∞) (𝕜 := ℂ)
  let Δ (x : ℝ) := J x - I
  have hD : ContDiffOn ℝ ∞ Δ (Ioi 0) := by
    apply contDiffOn_matrixCircleLInf_actualMatchingDefect ha hR hR₁ hA
    intro x hx i j
    filter_upwards [Lp.coeFn_sub (J x i j) (I i j), hRep x hx i j, hI i j] with t hSub hJ hI'
    exact (by simpa only [Δ, Pi.sub_apply, Matrix.sub_apply, hJ, hI'] using hSub)
  simpa only [Δ, sub_add_cancel] using hD.add (contDiffOn_const (c := I))

end PainleveOrthogonalSymplectic
