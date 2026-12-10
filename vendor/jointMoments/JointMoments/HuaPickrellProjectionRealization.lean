import JointMoments.HuaPickrellProjection
import JointMoments.HuaPickrellFredholmBound
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A reproducing kernel with square-integrable rows determines an actual
orthogonal projection. The closed subspace is identified by the reproducing
relation in `L²`. This turns Qiu's convolution identity into the operator
required by Bufetov's restriction formula. -/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace JointMoments
noncomputable section

/-- If the rows reproduce one another almost everywhere, there is an
orthogonal projection whose value almost everywhere is the row pairing. -/
theorem exists_starProjection_of_reproducingRows {α : Type*} [MeasurableSpace α] (m : Measure α)
    (r : α → Lp ℝ 2 m)
    (hr : ∀ x, r x =ᵐ[m] fun y => ⟪r y, r x⟫_ℝ) :
    ∃ P : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m, IsStarProjection P ∧ ‖P‖ ≤ 1 ∧
      ∀ f : Lp ℝ 2 m, P f =ᵐ[m] fun x => ⟪r x, f⟫_ℝ := by
  let H : Submodule ℝ (Lp ℝ 2 m) :=
    { carrier := {f : Lp ℝ 2 m | f =ᵐ[m] fun x => ⟪r x, f⟫_ℝ}
      zero_mem' := by
        change ⇑(0 : Lp ℝ 2 m) =ᵐ[m] _
        simpa only [inner_zero_right, Pi.zero_def] using (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := m))
      add_mem' := by
        intro f g hf hg
        change f =ᵐ[m] fun x => ⟪r x, f⟫_ℝ at hf
        change g =ᵐ[m] fun x => ⟪r x, g⟫_ℝ at hg
        change ⇑(f + g) =ᵐ[m] fun x => ⟪r x, f + g⟫_ℝ
        filter_upwards [Lp.coeFn_add f g, hf, hg] with x hx hfx hgx
        rw [hx, Pi.add_apply, hfx, hgx, inner_add_right]
      smul_mem' := by
        intro c f hf
        change f =ᵐ[m] fun x => ⟪r x, f⟫_ℝ at hf
        change ⇑(c • f) =ᵐ[m] fun x => ⟪r x, c • f⟫_ℝ
        filter_upwards [Lp.coeFn_smul c f, hf] with x hx hfx
        rw [hx, Pi.smul_apply, hfx, real_inner_smul_right]
        rfl }
  have hClosed : IsClosed (H : Set (Lp ℝ 2 m)) := IsSeqClosed.isClosed (by
    intro g f hmem hlim
    obtain ⟨u, hu, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have he (n : ℕ) : g n =ᵐ[m] fun x => ⟪r x, g n⟫_ℝ := hmem n
    change f =ᵐ[m] fun x => ⟪r x, f⟫_ℝ
    filter_upwards [hae, ae_all_iff.mpr he] with x hax hx
    have hInner : Tendsto (fun n => ⟪r x, g (u n)⟫_ℝ) atTop (𝓝 ⟪r x, f⟫_ℝ) :=
      ((innerSL ℝ (r x)).continuous.continuousAt.tendsto).comp (hlim.comp hu.tendsto_atTop)
    exact tendsto_nhds_unique hax (hInner.congr fun n => (hx (u n)).symm))
  let : CompleteSpace H := hClosed.completeSpace_coe
  refine ⟨H.starProjection, isStarProjection_starProjection, H.starProjection_norm_le, fun f => ?_⟩
  have hh : H.starProjection f =ᵐ[m] fun x => ⟪r x, H.starProjection f⟫_ℝ :=
    H.starProjection_apply_mem f
  filter_upwards [hh] with x hx
  have hfix : H.starProjection (r x) = r x := Submodule.starProjection_eq_self_iff.mpr (hr x)
  rw [hx, ← H.inner_starProjection_left_eq_right, hfix]

/-- The exact infinite row-convolution identity supplies a genuine real
`L²` orthogonal projection for the receiving Hua–Pickrell kernel. -/
theorem exists_huaPickrellKernelOperator_of_reproducing {s : ℝ} (hs : -(1 / 2 : ℝ) < s)
    (hrepro : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      (∫ z, huaPickrellKernel s x z * huaPickrellKernel s y z) = huaPickrellKernel s x y) :
    ∃ P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
      IsStarProjection P ∧ ‖P‖ ≤ 1 ∧
      ∀ f : Lp ℝ 2 (volume : Measure ℝ), P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y := by
  have hm (x : ℝ) : MemLp (huaPickrellKernel s x) 2 volume := by
    by_cases hx : x = 0
    · subst x
      have h0 : huaPickrellKernel s 0 = (0 : ℝ → ℝ) := funext (huaPickrellKernel_zero_left s)
      rw [h0]
      exact MemLp.zero
    · exact memLp_huaPickrellKernel_row s hs hx
  let r (x : ℝ) := (hm x).toLp (huaPickrellKernel s x)
  have hrow (x : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
      ⟪r x, f⟫_ℝ = ∫ y, huaPickrellKernel s x y * f y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (hm x)] with y hy
    change r x y = _ at hy
    rw [RCLike.inner_apply, RCLike.conj_to_real, hy, mul_comm]
  have hr (x : ℝ) : r x =ᵐ[volume] fun y => ⟪r y, r x⟫_ℝ := by
    filter_upwards [MemLp.coeFn_toLp (hm x), show ∀ᵐ y : ℝ, y ≠ 0 by simp [ae_iff]] with y hy hy0
    change r x y = _ at hy
    rw [hrow, hy]
    have he : (∫ z, huaPickrellKernel s y z * r x z) =
        ∫ z, huaPickrellKernel s x z * huaPickrellKernel s y z := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (hm x)] with z hz
      change r x z = _ at hz
      rw [hz, mul_comm]
    rw [he]
    by_cases hx : x = 0
    · simp [hx, huaPickrellKernel_zero_left]
    · exact (hrepro x y hx hy0).symm
  obtain ⟨P, hP, hn, hA⟩ := exists_starProjection_of_reproducingRows volume r hr
  exact ⟨P, hP, hn, fun f => (hA f).mono fun x hx => hx.trans (hrow x f)⟩

end
end JointMoments
