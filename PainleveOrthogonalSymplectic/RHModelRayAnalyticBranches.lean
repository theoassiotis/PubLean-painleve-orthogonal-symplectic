module

public import PainleveOrthogonalSymplectic.RHFiniteContourHolomorphicGlue
public import PainleveOrthogonalSymplectic.RHUniqueness
import all PainleveOrthogonalSymplectic.RHUniqueness
import Batteries.Tactic.OpenPrivate

/-! At a nonzero model-ray point, both sectors of the model matrix admit
local analytic continuation. The two continuations differ by the exact
constant model jump. -/

open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

open private rhClosedRay rhClosedRay_eq isClosed_rhClosedRay from PainleveOrthogonalSymplectic.RHUniqueness

private theorem rhRay_div_coord (j : Fin 3) (z : ℂ) :
    z / rhRayDir j = star (rhRayDir j) * z := by
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  have h := rhRayDir_mul_star j
  exact inv_eq_of_mul_eq_one_right h

/-- From the actual ordinary model traces and the constant jump, obtain one
analytic continuation for each side of a nonzero ray point. -/
theorem ModelRH.exists_analytic_branches_at_ray {a x : ℝ} {Ψ : ℂ → RHMatrix}
    {C : RHMatrix} (hΨ : ModelRH a x Ψ C) {j : Fin 3} {ξ : ℂ} (hξ : ξ ∈ rhRay j) :
    ∃ U : Set ℂ, IsOpen U ∧ ξ ∈ U ∧ ∃ H : ℂ → RHMatrix,
      AnalyticOnNhd ℂ H U ∧
      EqOn H Ψ (U ∩ rhSide j ξ false) ∧
      EqOn (fun z => H z * rhJump a j) Ψ (U ∩ rhSide j ξ true) := by
  let U := {z : ℂ | 0 < (star (rhRayDir j) * z).re} ∩
    ⋂ k : {k : Fin 3 // k ≠ j}, (rhClosedRay k.val)ᶜ
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_iInter_of_finite fun k => (isClosed_rhClosedRay k.val).isOpen_compl)
  have hξ₀ : ξ ≠ 0 := by
    intro h
    rcases (rhRay_iff_coordinate j ξ).mp hξ with ⟨_, hpos⟩
    simp [h] at hpos
  have hξU : ξ ∈ U := by
    refine ⟨((rhRay_iff_coordinate j ξ).mp hξ).2, mem_iInter.mpr fun k => ?_⟩
    rw [mem_compl_iff, rhClosedRay_eq]
    rintro (h | h)
    · exact Set.disjoint_left.mp (rhRay_disjoint k.property) h hξ
    · exact hξ₀ h
  have hcoord (z : ℂ) : ((z - 0) / rhRayDir j).im = (star (rhRayDir j) * z).im := by
    rw [sub_zero, rhRay_div_coord]
  have hDomain (z : ℂ) (hz : z ∈ U) (hz' : ((z - 0) / rhRayDir j).im ≠ 0) :
      z ∈ rhDomain := by
    refine ⟨fun h => by simp [h] at hz', fun k hk => ?_⟩
    rcases eq_or_ne k j with rfl | h
    · exact hz' ((hcoord z).trans (rhRay_im_eq_zero hk))
    · exact (mem_iInter.mp hz.2 ⟨k,h⟩) (by rw [rhClosedRay_eq]; exact Or.inl hk)
  let J := rhJump a j
  have hJ : IsUnit J.det := det_rhJump a j ▸ isUnit_one
  let F := fun z : ℂ => if ((z - 0) / rhRayDir j).im < 0 then Ψ z * J⁻¹ else Ψ z
  have hNegOpen : IsOpen {z : ℂ | ((z - 0) / rhRayDir j).im < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  have hPosOpen : IsOpen {z : ℂ | 0 < ((z - 0) / rhRayDir j).im} :=
    isOpen_lt continuous_const (by fun_prop)
  have hAnalytic (z : ℂ) (hz : z ∈ U) (hz' : ((z - 0) / rhRayDir j).im ≠ 0) :
      AnalyticAt ℂ F z := by
    have hA := hΨ.analytic z (hDomain z hz hz')
    rcases lt_or_gt_of_ne hz' with hn | hp
    · apply (hA.mul analyticAt_const).congr
      filter_upwards [hNegOpen.mem_nhds hn] with w hw
      change Ψ w * J⁻¹ = F w
      exact (ite_eq_left hw).symm
    · apply hA.congr
      filter_upwards [hPosOpen.mem_nhds hp] with w hw
      exact (ite_eq_right (not_lt_of_ge hw.le)).symm
  have hTrace (w : ℂ) (hw : w ∈ U) (hw' : ((w - 0) / rhRayDir j).im = 0) :
      ∃ A : RHMatrix,
        Tendsto F (𝓝[{z | 0 < ((z - 0) / rhRayDir j).im}] w) (𝓝 A) ∧
        Tendsto F (𝓝[{z | ((z - 0) / rhRayDir j).im < 0}] w) (𝓝 A) := by
    have hwRay : w ∈ rhRay j :=
      (rhRay_iff_coordinate j w).mpr ⟨(hcoord w).symm.trans hw', hw.1⟩
    obtain ⟨m,p,hm,hp,hJmp⟩ := hΨ.jumps j w hwRay
    let lpos := 𝓝[{z | 0 < ((z - 0) / rhRayDir j).im}] w
    let lneg := 𝓝[{z | ((z - 0) / rhRayDir j).im < 0}] w
    have hDiff (z : ℂ) :
        (star (rhRayDir j) * (z - w)).im = ((z - 0) / rhRayDir j).im := by
      rw [mul_sub, Complex.sub_im, rhRay_im_eq_zero hwRay, sub_zero, hcoord]
    have huPos : ∀ᶠ z in lpos, z ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hw)
    have huNeg : ∀ᶠ z in lneg, z ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hw)
    have hPos : lpos ≤ 𝓝[rhSide j w false] w := by
      apply le_inf nhdsWithin_le_nhds
      rw [le_principal_iff]
      filter_upwards [huPos, self_mem_nhdsWithin] with z hz hz'
      refine ⟨hDomain z hz (ne_of_gt hz'), ?_⟩
      change 0 < 1 * (star (rhRayDir j) * (z - w)).im
      rwa [one_mul, hDiff]
    have hNeg : lneg ≤ 𝓝[rhSide j w true] w := by
      apply le_inf nhdsWithin_le_nhds
      rw [le_principal_iff]
      filter_upwards [huNeg, self_mem_nhdsWithin] with z hz hz'
      refine ⟨hDomain z hz (ne_of_lt hz'), ?_⟩
      change 0 < -1 * (star (rhRayDir j) * (z - w)).im
      rw [neg_one_mul, hDiff]
      exact neg_pos.mpr hz'
    refine ⟨m, (hm.mono_left hPos).congr' ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (ite_eq_right (not_lt_of_ge hz.le)).symm
    · have hT := (hp.mono_left hNeg).mul (tendsto_const_nhds (x := J⁻¹))
      have hConst : p * J⁻¹ = m := by rw [hJmp, ← show J = rhJump a j from rfl,
        mul_assoc, Matrix.mul_nonsing_inv J hJ, mul_one]
      rw [hConst] at hT
      apply hT.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (ite_eq_left hz).symm
  have hDir : rhRayDir j ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_rhRayDir]; norm_num)
  obtain ⟨H,hH,hEq,_⟩ := exists_analyticOnNhd_of_matching_affine_line_traces hDir hU hAnalytic hTrace
  have hDiff (z : ℂ) :
      (star (rhRayDir j) * (z - ξ)).im = ((z - 0) / rhRayDir j).im := by
    rw [mul_sub, Complex.sub_im, rhRay_im_eq_zero hξ, sub_zero, hcoord]
  refine ⟨U,hU,hξU,H,hH,?_,?_⟩
  · intro z hz
    have hpos : 0 < ((z - 0) / rhRayDir j).im := by
      have h : 0 < 1 * (star (rhRayDir j) * (z - ξ)).im := hz.2.2
      rwa [one_mul, hDiff] at h
    rw [hEq z hz.1 (ne_of_gt hpos)]
    exact ite_eq_right (not_lt_of_ge hpos.le)
  · intro z hz
    have hneg : ((z - 0) / rhRayDir j).im < 0 := by
      have h : 0 < -1 * (star (rhRayDir j) * (z - ξ)).im := hz.2.2
      rw [neg_one_mul, hDiff] at h
      exact neg_pos.mp h
    change H z * J = Ψ z
    rw [hEq z hz.1 (ne_of_lt hneg)]
    change (if ((z-0)/rhRayDir j).im < 0 then Ψ z * J⁻¹ else Ψ z) * J = _
    rw [ite_eq_left hneg, mul_assoc, Matrix.nonsing_inv_mul J hJ, mul_one]

end PainleveOrthogonalSymplectic
