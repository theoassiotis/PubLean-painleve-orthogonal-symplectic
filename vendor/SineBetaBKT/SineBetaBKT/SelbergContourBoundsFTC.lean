module
public import SineBetaBKT.SelbergContourBoundsContinuity
public import SineBetaBKT.SelbergContourBoundsFlux
public import SineBetaBKT.SelbergContourDerivative

/-! Actual finite-cut coordinate FTC and product-Fubini adapters for the
contour flux. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Selberg.Contour
open Fang

lemma update_mem_openUnitCube {m : ℕ} (u : EvenCoordinates m) (i : Fin (2*m))
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Function.update u i t ∈ openUnitCube m := by
  apply mem_openUnitCube.mpr
  intro j
  by_cases hji : j=i
  · subst j
    simpa only [Function.update_self,Set.mem_Ioo] using ht
  · simpa only [Function.update_of_ne hji,Set.mem_Ioo] using hu j hji

lemma continuousOn_contourFlux_update {m : ℕ} (hm : 0 < m) {s : ℝ}
    (hs : s ∈ Icc 0 1) (x : ℝ) (u : EvenCoordinates m) (i : Fin (2*m))
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t : ℝ => contourFlux m s x (Function.update u i t) i) (Icc (0 : ℝ) 1) := by
  let P : ℝ := ∏ j ∈ Finset.univ.erase i, betaFactor m (u j)
  apply continuousOn_contourFlux_update_of_bound hm hs x u i
    ((14*fluxBoundBase m x*(3 : ℝ)^(2*m))*P)
  intro t ht
  have hh := norm_contourFlux_endpoint_bound hm hs x (update_mem_openUnitCube u i hu ht) i
  simp only [Function.update_self] at hh
  have hp : (∏ j ∈ Finset.univ.erase i, betaFactor m (Function.update u i t j))=P := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hp] at hh
  exact hh.trans_eq (by ring)

lemma contourFluxDerivative_eq_zero_of_collision {m : ℕ} (hm : 0 < m) (s x : ℝ)
    (u : EvenCoordinates m) (hu : ¬Function.Injective u) (i : Fin (2*m)) :
    contourFluxDerivative m s x u i=0 := by
  rw [contourFluxDerivative,contourWeight_eq_zero_of_not_injective hm s x hu,zero_mul,zero_mul]

/-- Genuine FTC after splitting at contour bends and fixed collision values.
The section L1 premise is supplied a.e. by global integrability and Fubini. -/
theorem integral_contourFluxDerivative_update_eq_zero {m : ℕ} (hm : 0 < m) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (x : ℝ) (u : EvenCoordinates m) (i : Fin (2*m))
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1)
    (hi : IntegrableOn (fun t : ℝ => contourFluxDerivative m s x (Function.update u i t) i) (Ioo 0 1)) :
    (∫ t in Ioo (0 : ℝ) 1, contourFluxDerivative m s x (Function.update u i t) i)=0 := by
  classical
  by_cases hother : ∀ a b, a ≠ i → b ≠ i → u a=u b → a=b
  · let cuts : Finset ℝ := (Finset.univ.image u) ∪ {1/3,2/3}
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ cuts →
        HasDerivAt (fun v => contourFlux m s x (Function.update u i v) i)
          (contourFluxDerivative m s x (Function.update u i t) i) t := by
      intro t ht hn
      have hnc : ∀ j, t ≠ u j := by
        intro j he
        exact hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,he.symm⟩))
      have hL : t ≠ 1/3 := by
        intro he
        apply hn
        simp only [cuts,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
        exact Or.inr (Or.inl he)
      have hR : t ≠ 2/3 := by
        intro he
        apply hn
        simp only [cuts,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
        exact Or.inr (Or.inr he)
      have hInj : Function.Injective (Function.update u i t) := by
        intro a b hab
        by_cases hai : a=i
        · subst a
          by_cases hbi : b=i
          · exact hbi.symm
          · exfalso
            apply hnc b
            simpa only [Function.update_self,Function.update_of_ne hbi] using hab
        · by_cases hbi : b=i
          · subst b
            exfalso
            apply hnc a
            simpa only [Function.update_self,Function.update_of_ne hai] using hab.symm
          · apply hother a b hai hbi
            simpa only [Function.update_of_ne hai,Function.update_of_ne hbi] using hab
      have hh := hasDerivAt_contourFlux_update m s x (Function.update u i t) i hs
        (update_mem_openUnitCube u i hu ht) hInj (by simpa only [Function.update_self] using hL)
          (by simpa only [Function.update_self] using hR)
      simpa only [Function.update_self,Function.update_idem] using hh
    have hh := integral_eq_sub_of_hasDerivAt_off_finset cuts zero_le_one
      (continuousOn_contourFlux_update hm (Ioo_subset_Icc_self hs) x u i hu) hd
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi)
    rw [contourFlux_update_one,contourFlux_update_zero,sub_self] at hh
    simpa only [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] using hh
  · push Not at hother
    obtain ⟨a,b,hai,hbi,hab,hne⟩ := hother
    have he (t : ℝ) : ¬Function.Injective (Function.update u i t) := by
      intro hinj
      apply hne
      apply hinj
      simpa only [Function.update_of_ne hai,Function.update_of_ne hbi] using hab
    simp_rw [contourFluxDerivative_eq_zero_of_collision hm s x _ (he _) i]
    simp only [integral_zero]

/-- It suffices to prove zero section integrals on those sections that are
integrable: Fubini supplies this property almost everywhere. -/
lemma integral_eq_zero_of_update_sections_of_integrable {n : ℕ} (i : Fin n)
    (F : (Fin n → ℝ) → ℂ) (hF : Integrable F)
    (hzero : ∀ u, Integrable (fun t : ℝ => F (Function.update u i t)) →
      (∫ t : ℝ, F (Function.update u i t))=0) : (∫ u, F u)=0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
    have hm : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) volume := by
      simpa only [e,← volume_pi] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) i).symm
    have hpair := hm.integrable_comp_of_integrable hF
    rw [← hm.integral_comp' F,integral_prod_symm (fun p : ℝ × (Fin n → ℝ) => F (e p)) hpair]
    apply integral_eq_zero_of_ae
    filter_upwards [hpair.prod_left_ae] with v hv
    have he : (fun t : ℝ => F (e (t,v)))=(fun t => F (Function.update (Fin.insertNth i 0 v) i t)) := by
      funext t
      rw [Fin.update_insertNth]
      rfl
    change Integrable (fun t : ℝ => F (e (t,v))) at hv
    rw [he] at hv ⊢
    exact hzero (Fin.insertNth i 0 v) hv

/-- The actual coordinate contour divergence integrates to zero on the full
product cube. Every analytic premise is discharged: global L1 comes from
the selected-gap majorant, and section L1 from Fubini. -/
theorem integral_contourFluxDerivative_eq_zero {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (x : ℝ) (i : Fin (2*m)) :
    (∫ u in openUnitCube m, contourFluxDerivative m s x u i ∂productVolume m)=0 := by
  let F : EvenCoordinates m → ℂ := (openUnitCube m).indicator (fun u => contourFluxDerivative m s x u i)
  have hm0 : 0 < m := by omega
  have hOn := integrableOn_contourFluxDerivative hm hs.1.le le_rfl hs.2 x i
  have hIntP : Integrable F (productVolume m) :=
    (integrable_indicator_iff (isOpen_openUnitCube m).measurableSet).mpr hOn
  have hInt : Integrable F := by simpa only [productVolume,← volume_pi] using hIntP
  have hzero : (∫ u, F u)=0 := by
    apply integral_eq_zero_of_update_sections_of_integrable i F hInt
    intro u hSec
    by_cases hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1
    · have hEq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          F (Function.update u i t)=contourFluxDerivative m s x (Function.update u i t) i :=
        Set.indicator_of_mem (update_mem_openUnitCube u i hu ht) _
      have hOut (t : ℝ) (ht : t ∉ Ioo (0 : ℝ) 1) : F (Function.update u i t)=0 := by
        apply Set.indicator_of_notMem
        intro hc
        have hh := mem_openUnitCube.mp hc i
        simp only [Function.update_self] at hh
        exact ht hh
      have hRaw : IntegrableOn (fun t : ℝ => contourFluxDerivative m s x (Function.update u i t) i) (Ioo 0 1) := by
        apply hSec.integrableOn.congr_fun _ measurableSet_Ioo
        intro t ht
        exact hEq t ht
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0 : ℝ) 1) hOut]
      calc
        _ = ∫ t in Ioo (0 : ℝ) 1, contourFluxDerivative m s x (Function.update u i t) i :=
          setIntegral_congr_fun measurableSet_Ioo hEq
        _ = 0 := integral_contourFluxDerivative_update_eq_zero hm0 hs x u i hu hRaw
    · have he (t : ℝ) : F (Function.update u i t)=0 := by
        apply Set.indicator_of_notMem
        intro hc
        apply hu
        intro j hji
        have hh := mem_openUnitCube.mp hc j
        simpa only [Function.update_of_ne hji,Set.mem_Ioo] using hh
      simp_rw [he]
      simp only [integral_zero]
  have hzeroP : (∫ u, F u ∂productVolume m)=0 := by
    simpa only [productVolume,← volume_pi] using hzero
  simpa only [F,integral_indicator (isOpen_openUnitCube m).measurableSet] using hzeroP

/-- The shape derivative has zero integral at every interior shape parameter. -/
theorem integral_contourShapeDerivative_eq_zero {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    (∫ u in openUnitCube m, contourShapeDerivative m s x u ∂productVolume m)=0 := by
  unfold contourShapeDerivative
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrableOn_contourFluxDerivative hm hs.1.le le_rfl hs.2 x i)]
  simp only [integral_contourFluxDerivative_eq_zero hm hs x,Finset.sum_const_zero]

end SineBetaBKT.Selberg.Contour
