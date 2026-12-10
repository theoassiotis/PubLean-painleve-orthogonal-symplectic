module

public import SineBetaBKT.SelbergContourKernel
public import SineBetaBKT.FangSelbergFlux

/-! Continuity of coordinate contour fluxes. The differentiated coordinate's
tangent is excluded, so piecewise-linear contour bends do not create flux
jumps; positive gap powers are continuous at pair collisions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Selberg.Contour

lemma continuous_contourPoint_fixed (s : ℝ) : Continuous (contourPoint s) :=
  continuous_contourPoint.comp (continuous_const.prodMk continuous_id)

lemma gap_re_nonneg {s : ℝ} (hs : s ∈ Icc 0 1) (t u : ℝ) : 0 ≤ (gap s t u).re := by
  unfold gap
  rw [Complex.sub_re,contourPoint_re,contourPoint_re]
  have htu : min t u ≤ max t u := (min_le_left _ _).trans (le_max_left _ _)
  have hr := rectangleReal_monotone htu
  have h1 : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have hA := mul_nonneg h1 (sub_nonneg.mpr htu)
  have hB := mul_nonneg hs.1 (sub_nonneg.mpr hr)
  nlinarith

lemma continuous_gap_fixed (s : ℝ) : Continuous (fun p : ℝ × ℝ => gap s p.1 p.2) := by
  unfold gap
  exact ((continuous_contourPoint_fixed s).comp (continuous_fst.max continuous_snd)).sub
    ((continuous_contourPoint_fixed s).comp (continuous_fst.min continuous_snd))

/-- Positive complex gap powers are continuous across their zero, and the
oriented gap remains in the closed right half-plane. -/
lemma continuous_contourGapFactor {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc 0 1) :
    Continuous (fun p : ℝ × ℝ => contourGapFactor m s p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  change ContinuousAt (fun q : ℝ × ℝ => gap s q.1 q.2 ^ (differenceExponent m : ℂ)) p
  have hc : ContinuousAt (fun z : ℂ => z^(differenceExponent m : ℂ)) (gap s p.1 p.2) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (gap_re_nonneg hs p.1 p.2))
      (by change 0 < differenceExponent m; unfold differenceExponent; positivity)
  exact hc.comp (f := fun q : ℝ × ℝ => gap s q.1 q.2) (continuous_gap_fixed s).continuousAt

lemma continuousOn_contourEndpointFactor (m : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ContinuousOn (contourEndpointFactor m s) (Ioo (0 : ℝ) 1) := by
  intro t ht
  have hz := contourEndpoints_slit hs ht
  have h1 : ContinuousAt (fun w : ℝ => contourPoint s w^(betaExponent m : ℂ)) t :=
    (continuousAt_cpow_const (b := (betaExponent m : ℂ)) hz.1).comp
      (f := contourPoint s) (continuous_contourPoint_fixed s).continuousAt
  have hp : ContinuousAt (fun w : ℝ => 1-contourPoint s w) t :=
    (continuousAt_const : ContinuousAt (fun _w : ℝ => (1 : ℂ)) t).sub
      (continuous_contourPoint_fixed s).continuousAt
  have h2 : ContinuousAt (fun w : ℝ => (1-contourPoint s w)^(betaExponent m : ℂ)) t :=
    (continuousAt_cpow_const (b := (betaExponent m : ℂ)) hz.2).comp
      (f := fun w : ℝ => 1-contourPoint s w) hp
  exact (h1.mul h2).continuousWithinAt

lemma continuousOn_contourWeight_update {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : ℝ) (u : EvenCoordinates m) (i : Fin (2*m)) :
    ContinuousOn (fun t : ℝ => contourWeight m s x (Function.update u i t)) (Ioo (0 : ℝ) 1) := by
  classical
  have hup : Continuous (fun t : ℝ => Function.update u i t) := continuous_const.update i continuous_id
  have hpoint (j : Fin (2*m)) : Continuous (fun t : ℝ => contourPoint s (Function.update u i t j)) :=
    (continuous_contourPoint_fixed s).comp ((continuous_apply j).comp hup)
  have hphase : Continuous (fun t : ℝ =>
      Complex.exp (Complex.I*(x : ℂ)*((∑ j, contourPoint s (Function.update u i t j))-(m : ℂ)))) :=
    Complex.continuous_exp.comp (((continuous_finsetSum _ (fun j _ => hpoint j)).sub continuous_const).const_mul _)
  have he : ContinuousOn (fun t : ℝ => ∏ j, contourEndpointFactor m s (Function.update u i t j)) (Ioo 0 1) := by
    apply continuousOn_finsetProd
    intro j _
    by_cases hji : j=i
    · subst j
      simpa only [Function.update_self] using continuousOn_contourEndpointFactor m hs
    · have hEq : (fun t : ℝ => contourEndpointFactor m s (Function.update u i t j)) =
          fun _ => contourEndpointFactor m s (u j) := by
        funext t
        rw [Function.update_of_ne hji]
      rw [hEq]
      exact continuousOn_const
  have hg : Continuous (fun t : ℝ =>
      ∏ p ∈ orderedPairs (2*m), contourGapFactor m s (Function.update u i t p.1) (Function.update u i t p.2)) := by
    apply continuous_finsetProd
    intro p _
    exact (continuous_contourGapFactor hm hs).comp
      (((continuous_apply p.1).comp hup).prodMk ((continuous_apply p.2).comp hup))
  exact (hphase.continuousOn.mul he).mul hg.continuousOn

/-- No tangent discontinuity occurs in a coordinate flux: its own tangent
is absent and all the other coordinates are held fixed. -/
lemma continuousOn_contourFlux_update_Ioo {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : ℝ) (u : EvenCoordinates m) (i : Fin (2*m)) :
    ContinuousOn (fun t : ℝ => contourFlux m s x (Function.update u i t) i) (Ioo (0 : ℝ) 1) := by
  have hT : (fun t : ℝ => ∏ j ∈ Finset.univ.erase i, contourTangent s (Function.update u i t j)) =
      fun _ => ∏ j ∈ Finset.univ.erase i, contourTangent s (u j) := by
    funext t
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  convert ((continuousOn_contourWeight_update hm hs x u i).mul
    continuous_contourVelocity.continuousOn).mul_const
      (∏ j ∈ Finset.univ.erase i, contourTangent s (u j)) using 1
  funext t
  unfold contourFlux
  rw [Function.update_self,congrFun hT t]
  rfl

lemma contourFlux_update_zero (m : ℕ) (s x : ℝ) (u : EvenCoordinates m) (i : Fin (2*m)) :
    contourFlux m s x (Function.update u i 0) i=0 := by
  unfold contourFlux
  rw [Function.update_self,contourVelocity_zero,mul_zero,zero_mul]

lemma contourFlux_update_one (m : ℕ) (s x : ℝ) (u : EvenCoordinates m) (i : Fin (2*m)) :
    contourFlux m s x (Function.update u i 1) i=0 := by
  unfold contourFlux
  rw [Function.update_self,contourVelocity_one,mul_zero,zero_mul]

/-- A vanishing endpoint-power bound upgrades interior continuity to closed
interval continuity. The bound will be supplied by the checked contour flux
majorant, with exponent 1/m>0. -/
lemma continuousOn_contourFlux_update_of_bound {m : ℕ} (hm : 0 < m) {s : ℝ}
    (hs : s ∈ Icc 0 1) (x : ℝ) (u : EvenCoordinates m) (i : Fin (2*m))
    (C : ℝ) (hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖contourFlux m s x (Function.update u i t) i‖ ≤ C*(t*(1-t))^(1/(m : ℝ))) :
    ContinuousOn (fun t : ℝ => contourFlux m s x (Function.update u i t) i) (Icc (0 : ℝ) 1) := by
  have hq : 0 < 1/(m : ℝ) := by positivity
  have hc : ContinuousOn (fun t : ℝ => C*(t*(1-t))^(1/(m : ℝ))) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).rpow_const
      (fun _ _ => Or.inr hq.le))
  have hb : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖contourFlux m s x (Function.update u i t) i‖ ≤ C*(t*(1-t))^(1/(m : ℝ)) := by
    intro t ht
    by_cases h0 : t=0
    · subst t
      simp only [contourFlux_update_zero,norm_zero,zero_mul,Real.zero_rpow hq.ne',mul_zero,le_refl]
    by_cases h1 : t=1
    · subst t
      simp only [contourFlux_update_one,norm_zero,sub_self,mul_zero,Real.zero_rpow hq.ne',mul_zero,le_refl]
    exact hbound t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩
  intro t ht
  by_cases h0 : t=0
  · subst t
    rw [ContinuousWithinAt,contourFlux_update_zero]
    apply squeeze_zero_norm' (eventually_mem_nhdsWithin.mono (fun w hw => hb w hw))
    have hh := hc 0 ⟨le_rfl,zero_le_one⟩
    change Tendsto _ _ (𝓝 (C*((0 : ℝ)*(1-0))^(1/(m : ℝ)))) at hh
    simpa only [zero_mul,Real.zero_rpow hq.ne',mul_zero] using hh
  by_cases h1 : t=1
  · subst t
    rw [ContinuousWithinAt,contourFlux_update_one]
    apply squeeze_zero_norm' (eventually_mem_nhdsWithin.mono (fun w hw => hb w hw))
    have hh := hc 1 ⟨zero_le_one,le_rfl⟩
    change Tendsto _ _ (𝓝 (C*((1 : ℝ)*(1-1))^(1/(m : ℝ)))) at hh
    simpa only [sub_self,mul_zero,Real.zero_rpow hq.ne'] using hh
  exact ((continuousOn_contourFlux_update_Ioo hm hs x u i) t
    ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩).continuousAt
      (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩) |>.continuousWithinAt

end SineBetaBKT.Selberg.Contour
