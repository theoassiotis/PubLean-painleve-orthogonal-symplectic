module

public import PainleveOrthogonalSymplectic.LaplaceLogJets
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The differentiation under the endpoint average in (174). A compact
positive neighborhood of the time parameter leaves an integrable power
`y^a` after multiplying by the chain-rule weight. -/

open Filter MeasureTheory Set
open scoped Topology

namespace PainleveOrthogonalSymplectic

@[expose] public noncomputable section

/-- The order-`k` weighted jet of the average along the segment from zero to time `x`. -/
def averagedJet (g : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, y ^ k * iteratedDeriv k g (x * y)

private def rhoAverageEnvelope (a y : ℝ) : ℝ := 1 + y ^ a * (1 + |Real.log y|)

private theorem intervalIntegrable_rhoAverageEnvelope {a : ℝ} (ha : -1 < a) :
    IntervalIntegrable (rhoAverageEnvelope a) volume 0 1 := by
  have h : rhoAverageEnvelope a = fun y => 1 + (y ^ a + y ^ a * |Real.log y|) := by
    funext y
    simp only [rhoAverageEnvelope, mul_add, mul_one]
  rw [h]
  exact
    ((intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1).add
      ((intervalIntegral.intervalIntegrable_rpow' ha).add
        (intervalIntegrable_rpow_mul_abs_log ha zero_le_one le_rfl)))

private theorem weighted_rho_bound_on_parameter_interval (a : ℝ) (k : ℕ) {l δ : ℝ}
    (hl : 0 < l) :
    ∃ D > (0 : ℝ), ∀ u ∈ Icc l δ, ∀ y ∈ Ioc (0 : ℝ) 1,
      y ^ k * rho a (k + 1) (u * y) ≤ D * rhoAverageEnvelope a y := by
  classical
  let e : ℝ := a + 1 - ((k + 1 : ℕ) : ℝ)
  let B (u : ℝ) := u ^ e * (1 + |Real.log u|)
  have hCont : ContinuousOn B (Icc l δ) := by
    intro u hu
    have hpos := hl.trans_le hu.1
    exact (((continuousAt_id.rpow_const (Or.inl hpos.ne')).mul
      (continuousAt_const.add (Real.continuousAt_log hpos.ne').abs))).continuousWithinAt
  obtain ⟨A, hA⟩ := (isCompact_Icc.image_of_continuousOn hCont).isBounded.exists_norm_le
  refine ⟨max 1 A, zero_lt_one.trans_le (le_max_left _ _), fun u hu y hy => ?_⟩
  have hD : B u ≤ max 1 A :=
    (le_abs_self (B u)).trans ((hA _ ⟨u, hu, rfl⟩).trans (le_max_right _ _))
  have hu₀ := hl.trans_le hu.1
  have hL : (if isNonnegativeInteger a then |Real.log (u * y)| else 1) ≤
      (1 + |Real.log u|) * (1 + |Real.log y|) := by
    have hprod := mul_nonneg (abs_nonneg (Real.log u)) (abs_nonneg (Real.log y))
    split_ifs
    · rw [Real.log_mul hu₀.ne' hy.1.ne']
      exact (abs_add_le _ _).trans (by nlinarith)
    · nlinarith [abs_nonneg (Real.log u), abs_nonneg (Real.log y)]
  have hPow : y ^ k * (u * y) ^ e = u ^ e * y ^ a := by
    rw [Real.mul_rpow hu₀.le hy.1.le, ← Real.rpow_natCast y k]
    calc
      _ = u ^ e * (y ^ e * y ^ (k : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hy.1, show e + (k : ℝ) = a by dsimp [e]; push_cast; ring]
  have huE := Real.rpow_nonneg hu₀.le e
  have hyA := Real.rpow_nonneg hy.1.le a
  calc
    _ = y ^ k + (u ^ e * y ^ a) *
        (if isNonnegativeInteger a then |Real.log (u * y)| else 1) := by
      unfold rho
      change y ^ k * (1 + (u * y) ^ e * _) = _
      rw [mul_add, mul_one, ← mul_assoc, hPow]
    _ ≤ 1 + (u ^ e * y ^ a) * ((1 + |Real.log u|) * (1 + |Real.log y|)) :=
      add_le_add (pow_le_one₀ hy.1.le hy.2) (mul_le_mul_of_nonneg_left hL (mul_nonneg huE hyA))
    _ = 1 + B u * (y ^ a * (1 + |Real.log y|)) := by unfold B; ring
    _ ≤ max 1 A + max 1 A * (y ^ a * (1 + |Real.log y|)) :=
      add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right hD (by positivity))
    _ = _ := by unfold rhoAverageEnvelope; ring

private theorem smooth_iteratedDeriv {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Ioi 0)) (k : ℕ) :
    ContDiffOn ℝ ⊤ (iteratedDeriv k g) (Ioi 0) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

/-- One differentiation under the average in (174), with actual neighboring
derivative estimates. The order-`k+1` bound is dominated uniformly for time
in a compact positive neighborhood of `x`. -/
theorem hasDerivAt_averagedJet {a δ C₀ C₁ x : ℝ} {g : ℝ → ℝ} {k : ℕ}
    (ha : -1 < a) (hg : ContDiffOn ℝ ⊤ g (Ioi 0)) (hx : x ∈ Ioo 0 δ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h₀ : ∀ s ∈ Ioc 0 δ, |iteratedDeriv k g s| ≤ C₀ * rho a (k + 1) s)
    (h₁ : ∀ s ∈ Ioc 0 δ, |iteratedDeriv (k + 1) g s| ≤ C₁ * rho a (k + 2) s) :
    HasDerivAt (averagedJet g k) (averagedJet g (k + 1) x) x := by
  let V := Ioo (x / 2) δ
  have hV : V ∈ 𝓝 x := Ioo_mem_nhds (by linarith [hx.1]) hx.2
  have hcont (j : ℕ) {u : ℝ} (hu : 0 < u) :
      ContinuousOn (fun y : ℝ => y ^ j * iteratedDeriv j g (u * y)) (Ioc 0 1) :=
    (continuousOn_id.pow _).mul ((smooth_iteratedDeriv hg j).continuousOn.comp
      (continuous_const.mul continuous_id).continuousOn (fun y hy => mul_pos hu hy.1))
  have hMeas (j : ℕ) {u : ℝ} (hu : 0 < u) :
      AEStronglyMeasurable (fun y : ℝ => y ^ j * iteratedDeriv j g (u * y))
        (volume.restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact (hcont j hu).aestronglyMeasurable measurableSet_Ioc
  obtain ⟨D, hD, hBound⟩ := weighted_rho_bound_on_parameter_interval a (k + 1) (half_pos hx.1)
  have hDom (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ V) :
      ‖y ^ (k + 1) * iteratedDeriv (k + 1) g (u * y)‖ ≤
        (C₁ * D) * rhoAverageEnvelope a y := by
    have hu₀ := (half_pos hx.1).trans hu.1
    have hs : u * y ∈ Ioc 0 δ :=
      ⟨mul_pos hu₀ hy.1, (mul_le_of_le_one_right hu₀.le hy.2).trans hu.2.le⟩
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy.1.le _), Real.norm_eq_abs]
    calc
      _ ≤ y ^ (k + 1) * (C₁ * rho a (k + 2) (u * y)) :=
        mul_le_mul_of_nonneg_left (h₁ _ hs) (pow_nonneg hy.1.le _)
      _ = C₁ * (y ^ (k + 1) * rho a (k + 2) (u * y)) := by ring
      _ ≤ C₁ * (D * rhoAverageEnvelope a y) :=
        mul_le_mul_of_nonneg_left (hBound u ⟨hu.1.le, hu.2.le⟩ y hy) hC₁
      _ = _ := by ring
  have hdiff (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ V) :
      HasDerivAt (fun v => y ^ k * iteratedDeriv k g (v * y))
        (y ^ (k + 1) * iteratedDeriv (k + 1) g (u * y)) u := by
    have hu₀ := (half_pos hx.1).trans hu.1
    have hp : u * y ∈ Ioi (0 : ℝ) := mul_pos hu₀ hy.1
    have hs : DifferentiableAt ℝ (iteratedDeriv k g) (u * y) :=
      ((smooth_iteratedDeriv hg k).contDiffAt (Ioi_mem_nhds hp)).differentiableAt (by simp)
    have hj : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (u * y)) (u * y) := by
      rw [iteratedDeriv_succ]
      exact hs.hasDerivAt
    have hd := (hj.comp u ((hasDerivAt_id u).mul_const y)).const_mul (y ^ k)
    convert hd using 1
    · rfl
    · rw [pow_succ]
      ring
  obtain ⟨_, _, hI⟩ := weighted_average_rho_bound ha (j := k + 1) (k := k) le_rfl
  have hbase := (hI hC₀ (smooth_iteratedDeriv hg k).continuousOn h₀ x ⟨hx.1, hx.2.le⟩).1
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => y ^ k * iteratedDeriv k g (u * y))
    (F' := fun u y => y ^ (k + 1) * iteratedDeriv (k + 1) g (u * y))
    hV (eventually_of_mem (Ioi_mem_nhds hx.1) fun _ hu => hMeas k hu)
    hbase (hMeas (k + 1) hx.1)
    (ae_of_all _ fun y hy u hu => hDom y (by simpa only [uIoc_of_le zero_le_one] using hy) u hu)
    ((intervalIntegrable_rhoAverageEnvelope ha).const_mul (C₁ * D))
    (ae_of_all _ fun y hy u hu => hdiff y (by simpa only [uIoc_of_le zero_le_one] using hy) u hu)
  exact h.2

/-- The exact derivative identity for a fixed finite jet on a common
neighborhood of zero. -/
theorem iteratedDeriv_averagedJet_zero {a δ : ℝ} (ha : -1 < a) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Ioi 0)) (n : ℕ)
    (hBounds : ∀ j ≤ n, ∃ C ≥ (0 : ℝ), ∀ s ∈ Ioc 0 δ,
        |iteratedDeriv j g s| ≤ C * rho a (j + 1) s) :
    EqOn (iteratedDeriv n (averagedJet g 0)) (averagedJet g n) (Ioo 0 δ) := by
  induction n with
  | zero => exact fun x _ => by rw [iteratedDeriv_zero]
  | succ n ih =>
      intro x hx
      have hEq : iteratedDeriv n (averagedJet g 0) =ᶠ[𝓝 x] averagedJet g n :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hj =>
          ih (fun j hj => hBounds j (hj.trans (Nat.le_succ _))) hj
      obtain ⟨C₀, hC₀, h₀⟩ := hBounds n (Nat.le_succ _)
      obtain ⟨C₁, hC₁, h₁⟩ := hBounds (n + 1) le_rfl
      rw [iteratedDeriv_succ, hEq.deriv_eq]
      exact (hasDerivAt_averagedJet ha hg hx hC₀ hC₁ h₀ h₁).deriv

end
end PainleveOrthogonalSymplectic
