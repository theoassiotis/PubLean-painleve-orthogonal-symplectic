module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.Ultrafilter

/-! A normal-family existence argument for the half-plane in Lemma 4.1. -/

@[expose] public section

set_option autoImplicit false

open Filter Metric Set
open scoped Topology

namespace SineBetaBKT

/-- Compact-local norm bounds for a holomorphic family imply a common Lipschitz bound
near each point. This is the local estimate used in the normal-family argument. -/
theorem holomorphic_family_local_lipschitz
    {F : ℕ → ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hF : ∀ n, DifferentiableOn ℂ (F n) Ω)
    (hbound : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
      ∃ M : ℝ, ∀ n z, z ∈ K → ‖F n z‖ ≤ M)
    {x : ℂ} (hx : x ∈ Ω) :
    ∃ r > 0, ∃ L ≥ 0, ball x r ⊆ Ω ∧
      ∀ n y, y ∈ ball x r → ‖F n y - F n x‖ ≤ L * ‖y - x‖ := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  let r : ℝ := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hKΩ : closedBall x (3 * r) ⊆ Ω := by
    intro z hz
    apply hεΩ
    rw [mem_ball]
    have hdist := mem_closedBall.mp hz
    dsimp [r] at hdist
    linarith
  obtain ⟨M, hM⟩ := hbound (closedBall x (3 * r)) (isCompact_closedBall ..) hKΩ
  have hxK : x ∈ closedBall x (3 * r) := mem_closedBall_self (by positivity)
  have hM0 : 0 ≤ M := (norm_nonneg (F 0 x)).trans (hM 0 x hxK)
  have hballK : ball x r ⊆ closedBall x (3 * r) := by
    intro y hy
    rw [mem_closedBall]
    have := mem_ball.mp hy
    linarith
  have hderiv : ∀ n y, y ∈ ball x r → ‖deriv (F n) y‖ ≤ (2 * M) / r := by
    intro n y hy
    have hdiscK : ball y r ⊆ closedBall x (3 * r) := by
      intro z hz
      rw [mem_closedBall]
      have hy' := mem_ball.mp hy
      have hz' := mem_ball.mp hz
      have ht := dist_triangle z y x
      linarith
    apply Complex.norm_deriv_le_div_of_mapsTo_ball
      ((hF n).mono (hdiscK.trans hKΩ)) _ hr
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    calc
      ‖F n z - F n y‖ ≤ ‖F n z‖ + ‖F n y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM n z (hdiscK hz)) (hM n y (hballK hy))
      _ = 2 * M := by ring
  refine ⟨r, hr, (2 * M) / r, div_nonneg (by positivity) hr.le,
    hballK.trans hKΩ, ?_⟩
  intro n y hy
  exact (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hF n).differentiableAt (hΩ.mem_nhds (hKΩ (hballK hz))))
    (hderiv n) (mem_ball_self hr) hy

/-- Every pointwise bounded sequence has a limit along the same free ultrafilter.
The compactness is used separately at each point, so no diagonal subsequence is needed. -/
theorem exists_ultrafilter_pointwise_limit
    {F : ℕ → ℂ → ℂ} {Ω : Set ℂ}
    (hbound : ∀ z ∈ Ω, ∃ M : ℝ, ∀ n, ‖F n z‖ ≤ M) :
    ∃ A : ℂ → ℂ, ∀ z ∈ Ω,
      Tendsto (fun n => F n z) (↑(Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ) (𝓝 (A z)) := by
  classical
  have hlim : ∀ z : ℂ, ∃ v : ℂ, z ∈ Ω →
      Tendsto (fun n => F n z) (↑(Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ) (𝓝 v) := by
    intro z
    by_cases hz : z ∈ Ω
    · obtain ⟨M, hM⟩ := hbound z hz
      let u : Ultrafilter ℕ := Ultrafilter.of atTop
      let v : Ultrafilter ℂ := u.map (fun n => F n z)
      have hv : (v : Filter ℂ) ≤ 𝓟 (closedBall (0 : ℂ) M) := by
        apply le_principal_iff.mpr
        change ∀ᶠ n in (u : Filter ℕ), F n z ∈ closedBall (0 : ℂ) M
        exact Eventually.of_forall (fun n => by simpa only [mem_closedBall, dist_zero_right] using hM n)
      obtain ⟨w, _, hw⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds v hv
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun hz' => False.elim (hz hz')⟩
  choose A hA using hlim
  exact ⟨A, hA⟩

/-- Pointwise convergence and a common local Lipschitz modulus imply local uniform
convergence. This formulation works along any nontrivial filter. -/
theorem tendstoLocallyUniformlyOn_of_pointwise_of_local_lipschitz
    {F : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {Ω : Set ℂ} {l : Filter ℕ} [l.NeBot]
    (hpoint : ∀ z ∈ Ω, Tendsto (fun n => F n z) l (𝓝 (A z)))
    (hlocal : ∀ x ∈ Ω, ∃ r > 0, ∃ L ≥ 0, ball x r ⊆ Ω ∧
      ∀ n y, y ∈ ball x r → ‖F n y - F n x‖ ≤ L * ‖y - x‖) :
    TendstoLocallyUniformlyOn F A l Ω := by
  intro u hu x hx
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨r, hr, L, hL, hballΩ, hlip⟩ := hlocal x hx
  have hAlip : ∀ y, y ∈ ball x r → ‖A y - A x‖ ≤ L * ‖y - x‖ := by
    intro y hy
    exact le_of_tendsto (((hpoint y (hballΩ hy)).sub (hpoint x hx)).norm)
      (Eventually.of_forall (fun n => hlip n y hy))
  let δ : ℝ := min r (ε / (3 * (L + 1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcx : Tendsto (fun n => ‖F n x - A x‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hpoint x hx).sub (tendsto_const_nhds (x := A x))).norm
  have hxclose : ∀ᶠ n in l, ‖F n x - A x‖ < ε / 3 :=
    hcx.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))
  refine ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ), ?_⟩
  filter_upwards [hxclose] with n hn
  intro y hy
  have hxy : ‖y - x‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hy
  have hyr : y ∈ ball x r := by
    rw [mem_ball, dist_eq_norm]
    exact hxy.trans_le (min_le_left _ _)
  have hsmall : L * ‖y - x‖ < ε / 3 := by
    have hdist := hxy.trans_le (min_le_right r (ε / (3 * (L + 1))))
    have hmul := (lt_div_iff₀ (by positivity : 0 < 3 * (L + 1))).mp hdist
    nlinarith [norm_nonneg (y - x)]
  apply hεu
  have ht1 := dist_triangle (A y) (A x) (F n y)
  have ht2 := dist_triangle (A x) (F n x) (F n y)
  simp only [dist_eq_norm] at ht1 ht2 ⊢
  rw [norm_sub_rev (A x) (F n x), norm_sub_rev (F n x) (F n y)] at ht2
  have hAy := hAlip y hyr
  have hFy := hlip n y hyr
  nlinarith

/-- A locally bounded holomorphic sequence on an open plane domain has a holomorphic
locally uniform ultrafilter limit. Every pointwise norm bound shared by the sequence survives. -/
theorem exists_holomorphic_ultrafilter_limit
    {F : ℕ → ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hF : ∀ n, DifferentiableOn ℂ (F n) Ω)
    (hbound : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
      ∃ M : ℝ, ∀ n z, z ∈ K → ‖F n z‖ ≤ M) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A Ω ∧
      TendstoLocallyUniformlyOn F A (↑(Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ) Ω ∧
      (∀ z ∈ Ω, Tendsto (fun n => F n z)
        (↑(Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ) (𝓝 (A z))) ∧
      ∀ B : ℂ → ℝ, (∀ n z, z ∈ Ω → ‖F n z‖ ≤ B z) →
        ∀ z, z ∈ Ω → ‖A z‖ ≤ B z := by
  have hpointbound : ∀ z ∈ Ω, ∃ M : ℝ, ∀ n, ‖F n z‖ ≤ M := by
    intro z hz
    obtain ⟨M, hM⟩ := hbound {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    exact ⟨M, fun n => hM n z (mem_singleton z)⟩
  obtain ⟨A, hpoint⟩ := exists_ultrafilter_pointwise_limit hpointbound
  have hlocal := fun x hx => holomorphic_family_local_lipschitz hΩ hF hbound (x := x) hx
  have huniform := tendstoLocallyUniformlyOn_of_pointwise_of_local_lipschitz hpoint hlocal
  have hA : AnalyticOnNhd ℂ A Ω :=
    (huniform.differentiableOn (Eventually.of_forall hF) hΩ).analyticOnNhd hΩ
  refine ⟨A, hA, huniform, hpoint, ?_⟩
  intro B hB z hz
  exact le_of_tendsto (hpoint z hz).norm (Eventually.of_forall (fun n => hB n z hz))

/-- The normal-family step of Lemma 4.1: compact-local bounds and real-axis convergence
produce a holomorphic half-plane extension of the real limit, with all common pointwise bounds. -/
theorem halfPlane_vitali_extension
    {F : ℕ → ℂ → ℂ} {U : ℝ → ℂ}
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) {a : ℂ | 1 < a.re})
    (hbound : ∀ K : Set ℂ, IsCompact K → K ⊆ {a : ℂ | 1 < a.re} →
      ∃ M : ℝ, ∀ n z, z ∈ K → ‖F n z‖ ≤ M)
    (hreal : ∀ a : ℝ, 1 < a → Tendsto (fun n => F n (a : ℂ)) atTop (𝓝 (U a))) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A {a : ℂ | 1 < a.re} ∧
      (∀ a : ℝ, 1 < a → A (a : ℂ) = U a) ∧
      ∀ B : ℂ → ℝ, (∀ n z, 1 < z.re → ‖F n z‖ ≤ B z) →
        ∀ z, 1 < z.re → ‖A z‖ ≤ B z := by
  have hΩ : IsOpen {a : ℂ | 1 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨A, hA, _, hpoint, hpreserve⟩ := exists_holomorphic_ultrafilter_limit hΩ
    (fun n => (hF n).differentiableOn) hbound
  refine ⟨A, hA, ?_, hpreserve⟩
  intro a ha
  have haC : (a : ℂ) ∈ {z : ℂ | 1 < z.re} := by simpa only [mem_ofPred_eq, Complex.ofReal_re] using ha
  have hU := (hreal a ha).mono_left (Ultrafilter.of_le (atTop : Filter ℕ))
  exact tendsto_nhds_unique (hpoint (a : ℂ) haC) hU

/-- The same extension statement with complex differentiability as the holomorphy hypothesis. -/
theorem halfPlane_vitali_extension_of_differentiableOn
    {F : ℕ → ℂ → ℂ} {U : ℝ → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) {a : ℂ | 1 < a.re})
    (hbound : ∀ K : Set ℂ, IsCompact K → K ⊆ {a : ℂ | 1 < a.re} →
      ∃ M : ℝ, ∀ n z, z ∈ K → ‖F n z‖ ≤ M)
    (hreal : ∀ a : ℝ, 1 < a → Tendsto (fun n => F n (a : ℂ)) atTop (𝓝 (U a))) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A {a : ℂ | 1 < a.re} ∧
      (∀ a : ℝ, 1 < a → A (a : ℂ) = U a) ∧
      ∀ B : ℂ → ℝ, (∀ n z, 1 < z.re → ‖F n z‖ ≤ B z) →
        ∀ z, 1 < z.re → ‖A z‖ ≤ B z := by
  exact halfPlane_vitali_extension
    (fun n => (hF n).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) hbound hreal

end SineBetaBKT
