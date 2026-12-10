import PainleveOrthogonalSymplectic.JacobiFiniteErrorMatrix
import Mathlib.Topology.ExtendFrom

/-! Full Euclidean side traces with a common value give an analytic
extension through a physical interval segment of the finite Jacobi error. -/

open Set Filter Complex SymplecticOrthogonal
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

open private tendsto_matrix_inv_of_det_one from PainleveOrthogonalSymplectic.JacobiFiniteErrorMatrix

/-- The common weighted jump cancels in the actual Jacobi error quotient.
Both full half-plane traces therefore have the same value. -/
theorem jacobiFiniteError_interval_common_trace {a b t w : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) (hw : w ∈ Ioo 0 1)
    (r : ℝ) (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ)
    (hU : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (w : ℂ), z ∈ upper)
    (hL : ∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] (w : ℂ), z ∉ upper ∧ z ∈ lower)
    {P : ℂ → RHMatrix} {Pplus Pminus : RHMatrix}
    (hPupper : jacobiFiniteErrorParametrix a b r (n+1) Ψ =ᶠ[𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)] P)
    (hPlower : jacobiFiniteErrorParametrix a b r (n+1) Ψ =ᶠ[𝓝[{z : ℂ | z.im < 0}] (w : ℂ)] P)
    (hPplus : Tendsto P (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 Pplus))
    (hPminus : Tendsto P (𝓝[{z : ℂ | z.im < 0}] (w : ℂ)) (𝓝 Pminus))
    (hDetUpper : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (w : ℂ), (P z).det = 1)
    (hDetLower : ∀ᶠ z in 𝓝[{z : ℂ | z.im < 0}] (w : ℂ), (P z).det = 1)
    (hDp : Pplus.det = 1) (hDm : Pminus.det = 1)
    (hJump : Pplus = Pminus * jacobiOuterJump (jacobiWeight a b w : ℂ)) :
    ∃ Q : RHMatrix,
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
        (𝓝[{z : ℂ | 0 < z.im}] (w : ℂ)) (𝓝 Q) ∧
      Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower)
        (𝓝[{z : ℂ | z.im < 0}] (w : ℂ)) (𝓝 Q) := by
  obtain ⟨Splus, Sminus, hSplus, hSminus, hS⟩ := jacobiLensS_trace_jump ha hb ht n hw upper lower hU hL
  have hw₀ := Complex.ofReal_ne_zero.mpr (jacobiWeight_pos (a := a) (b := b) hw).ne'
  have hJ : IsUnit (jacobiOuterJump (jacobiWeight a b w : ℂ)).det := by
    rw [jacobiOuterJump_det_one hw₀]
    exact isUnit_one
  have hCancel : Splus * Pplus⁻¹ = Sminus * Pminus⁻¹ := by
    rw [hS, hJump]
    exact jacobiFiniteError_common_jump hJ
  refine ⟨Sminus * Pminus⁻¹, ?_, ?_⟩
  · rw [← hCancel]
    apply (hSplus.mul (tendsto_matrix_inv_of_det_one hPplus hDetUpper hDp)).congr'
    filter_upwards [hPupper] with z hz
    simp [jacobiFiniteErrorMatrix, hz]
  · apply (hSminus.mul (tendsto_matrix_inv_of_det_one hPminus hDetLower hDm)).congr'
    filter_upwards [hPlower] with z hz
    simp [jacobiFiniteErrorMatrix, hz]

/-- Morera gluing from actual side limits. The use of a dense restriction
also makes the extension agree with all the stated common boundary limits. -/
theorem exists_analyticOnNhd_of_matching_horizontal_traces
    {f : ℂ → RHMatrix} {U : Set ℂ} (hU : IsOpen U) (c : ℝ)
    (hf : ∀ z ∈ U, z.im ≠ c → AnalyticAt ℂ f z)
    (hTrace : ∀ z ∈ U, z.im = c → ∃ A : RHMatrix,
      Tendsto f (𝓝[{w : ℂ | c < w.im}] z) (𝓝 A) ∧
      Tendsto f (𝓝[{w : ℂ | w.im < c}] z) (𝓝 A)) :
    ∃ F : ℂ → RHMatrix, AnalyticOnNhd ℂ F U ∧
      (∀ z ∈ U, z.im ≠ c → F z = f z) ∧
      ∀ z ∈ U, z.im = c →
        Tendsto f (𝓝[{w : ℂ | c < w.im}] z) (𝓝 (F z)) ∧
        Tendsto f (𝓝[{w : ℂ | w.im < c}] z) (𝓝 (F z)) := by
  let V : Set ℂ := {w | w.im ≠ c}
  have hV : IsOpen V := isOpen_ne_fun Complex.continuous_im continuous_const
  have hDense : Dense V := (dense_compl_singleton c).preimage Complex.isOpenMap_im
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hFilters (z : ℂ) (hz : z ∈ U) : 𝓝[W] z = 𝓝[V] z :=
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hU.mem_nhds hz))
  have hClosure : U ⊆ closure W := by
    intro z hz
    rw [mem_closure_iff_nhdsWithin_neBot, hFilters z hz]
    exact mem_closure_iff_nhdsWithin_neBot.mp (hDense z)
  have hUn : {w : ℂ | c < w.im} ∪ {w : ℂ | w.im < c} = V := by
    ext w
    change (c < w.im ∨ w.im < c) ↔ w.im ≠ c
    exact (or_comm.trans (ne_iff_lt_or_gt).symm)
  have hLimit (z : ℂ) (hz : z ∈ U) (A : RHMatrix)
      (hP : Tendsto f (𝓝[{w : ℂ | c < w.im}] z) (𝓝 A))
      (hN : Tendsto f (𝓝[{w : ℂ | w.im < c}] z) (𝓝 A)) :
      Tendsto f (𝓝[W] z) (𝓝 A) := by
    rw [hFilters z hz, ← hUn, nhdsWithin_union, tendsto_sup]
    exact ⟨hP, hN⟩
  have hLim (z : ℂ) (hz : z ∈ U) : ∃ A, Tendsto f (𝓝[W] z) (𝓝 A) := by
    by_cases he : z.im = c
    · obtain ⟨A, hP, hN⟩ := hTrace z hz he
      exact ⟨A, hLimit z hz A hP hN⟩
    · exact ⟨f z, (hf z hz he).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  let F := extendFrom W f
  have hFc : ContinuousOn F U := continuousOn_extendFrom hClosure hLim
  have hEq (z : ℂ) (hz : z ∈ U) (hne : z.im ≠ c) : F z = f z :=
    extendFrom_eq (hClosure hz) ((hf z hz hne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨F, ?_, hEq, ?_⟩
  · apply DifferentiableOn.analyticOnNhd _ hU
    apply differentiableOn_of_continuousOn_off_horizontal hU hFc c
    intro z hz hne
    apply (hf z hz hne).differentiableAt.congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds (show z ∈ W from ⟨hz, hne⟩)] with w hw
    exact hEq w hw.1 hw.2
  · intro z hz he
    obtain ⟨A, hP, hN⟩ := hTrace z hz he
    have hA : F z = A := extendFrom_eq (hClosure hz) (hLimit z hz A hP hN)
    rw [hA]
    exact ⟨hP, hN⟩

end PainleveOrthogonalSymplectic
