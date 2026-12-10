module

public import SineBetaBKT.PhaseEntranceFutureVersion
public import MatrixBougerol.BrownianFutureIndependence
public import Mathlib.MeasureTheory.Constructions.Projective

/-! The entire recentered future path has the fixed Brownian pair law and
is independent of the entire past-increment field at its origin. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
open SineBetaBKT.CappedBrownianShift
open MatrixBougerol.BrownianFutureIndependence

namespace SineBetaBKT.PhaseEntranceFuture

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem measurable_mk_complex {E : Type*} [MeasurableSpace E] {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun w => Complex.mk (f w) (g w)) :=
  Complex.equivRealProdCLM.symm.continuous.measurable.comp (hf.prodMk hg)

private theorem indepFun_to_finTwo {E : Type*} [MeasurableSpace E] (f : Fin 2 → Ω → E)
    (h : IndepFun (f 0) (f 1) μ) : iIndepFun f μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · have hu : S = Finset.univ := by ext i; fin_cases i <;> simp_all
    subst S
    have he : (⋂ i ∈ (Finset.univ : Finset (Fin 2)), f i ⁻¹' A i) =
        f 0 ⁻¹' A 0 ∩ f 1 ⁻¹' A 1 := by
      ext w
      simp [Fin.forall_fin_two]
    rw [he, Fin.prod_univ_two]
    exact h.measure_inter_preimage_eq_mul _ _ (hA 0 (Finset.mem_univ _)) (hA 1 (Finset.mem_univ _))
  · have hs : S = ({0} : Finset (Fin 2)) := by ext i; fin_cases i <;> simp_all
    rw [hs]
    simp
  · have hs : S = ({1} : Finset (Fin 2)) := by ext i; fin_cases i <;> simp_all
    rw [hs]
    simp
  · have hs : S = ∅ := by ext i; fin_cases i <;> simp_all
    rw [hs]
    simp

omit [IsProbabilityMeasure μ] in
/-- A standard real Brownian path law is fixed by the finite-dimensional
projective family. This applies across different source sample spaces. -/
theorem brownian_pathLaw_eq {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    (B : ℝ≥0 → Ω → ℝ) (B' : ℝ≥0 → Ω' → ℝ)
    (hB : IsPreBrownianReal B μ) (hB' : IsPreBrownianReal B' μ')
    (mB : ∀ t, Measurable (B t)) (mB' : ∀ t, Measurable (B' t)) :
    μ.map (fun w t => B t w) = μ'.map (fun w t => B' t w) := by
  let L (I : Finset ℝ≥0) := ProbabilityTheory.BrownianReal.projectiveFamily I
  have hL : ∀ I, IsFiniteMeasure (L I) := fun I => inferInstance
  apply IsProjectiveLimit.unique (P := L)
  · intro I
    have hm : Measurable (I.restrict : (ℝ≥0 → ℝ) → I → ℝ) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply i.val
    change (μ.map (fun w t => B t w)).map I.restrict = L I
    rw [Measure.map_map hm (measurable_pi_iff.2 mB)]
    exact (hB.hasLaw I).map_eq
  · intro I
    have hm : Measurable (I.restrict : (ℝ≥0 → ℝ) → I → ℝ) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply i.val
    change (μ'.map (fun w t => B' t w)).map I.restrict = L I
    rw [Measure.map_map hm (measurable_pi_iff.2 mB')]
    exact (hB'.hasLaw I).map_eq

/-- Independent standard Brownian coordinates determine the measure on the
literal supported continuous path space used by BKT. -/
theorem canonicalPairLaw_unique (P Q : Measure ContinuousPairPath)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP₀ : IsPreBrownianReal continuousFirstDriver P) (hP₁ : IsPreBrownianReal continuousSecondDriver P)
    (hQ₀ : IsPreBrownianReal continuousFirstDriver Q) (hQ₁ : IsPreBrownianReal continuousSecondDriver Q)
    (hP : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    (hQ : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) Q) : P = Q := by
  have h₀ := brownian_pathLaw_eq _ _ hP₀ hQ₀ measurable_continuousFirstDriver measurable_continuousFirstDriver
  have h₁ := brownian_pathLaw_eq _ _ hP₁ hQ₁ measurable_continuousSecondDriver measurable_continuousSecondDriver
  apply map_subtype_val_injective (fun w : PairPath => Continuous w.1 ∧ Continuous w.2)
  have m₀ : Measurable (fun w t => continuousFirstDriver t w) := .of_eval measurable_continuousFirstDriver
  have m₁ : Measurable (fun w t => continuousSecondDriver t w) := .of_eval measurable_continuousSecondDriver
  change P.map (fun w => ((fun t => continuousFirstDriver t w),(fun t => continuousSecondDriver t w))) = _
  change _ = Q.map (fun w => ((fun t => continuousFirstDriver t w),(fun t => continuousSecondDriver t w)))
  rw [hP.map_prod_eq_prod_map_map m₀.aemeasurable m₁.aemeasurable,
    hQ.map_prod_eq_prod_map_map m₀.aemeasurable m₁.aemeasurable, h₀, h₁]

/-- The increment field on the bounded past window `[s−n,s]`. -/
abbrev finiteIncrementPast (W : ℝ → Ω → ℂ) (s : ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ p : {p : ℝ × ℝ // s-(n:ℝ) ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s},
    MeasurableSpace.comap (fun w => W p.val.2 w-W p.val.1 w) (borel ℂ)

omit mΩ in
private theorem finiteIncrementPast_mono (W : ℝ → Ω → ℂ) (s : ℝ) : Monotone (finiteIncrementPast W s) := by
  intro m n hmn
  apply iSup_le
  intro p
  have hmn' : (m:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr hmn
  have hp : s-(n:ℝ) ≤ p.val.1 := by
    linarith [p.property.1]
  exact le_iSup (fun q : {q : ℝ × ℝ // s-(n:ℝ) ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ s} =>
    MeasurableSpace.comap (fun w => W q.val.2 w-W q.val.1 w) (borel ℂ))
    ⟨p.val,hp,p.property.2⟩

omit mΩ in
theorem incrementPast_eq_iSup_finite (W : ℝ → Ω → ℂ) (s : ℝ) :
    incrementPast W s = ⨆ n : ℕ, finiteIncrementPast W s n := by
  apply le_antisymm
  · apply iSup_le
    intro p
    let n := ⌈s-p.val.1⌉₊
    have hn : s-(n:ℝ) ≤ p.val.1 := by linarith [Nat.le_ceil (s-p.val.1)]
    refine le_trans ?_ (le_iSup (finiteIncrementPast W s) n)
    exact le_iSup (fun q : {q : ℝ × ℝ // s-(n:ℝ) ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ s} =>
      MeasurableSpace.comap (fun w => W q.val.2 w-W q.val.1 w) (borel ℂ))
      ⟨p.val,hn,p.property⟩
  · apply iSup_le
    intro n
    apply iSup_le
    intro p
    exact le_iSup (fun q : {q : ℝ × ℝ // q.1 ≤ q.2 ∧ q.2 ≤ s} =>
      MeasurableSpace.comap (fun w => W q.val.2 w-W q.val.1 w) (borel ℂ))
      ⟨p.val,p.property.2⟩

/-- A finite past window and all future increments may be viewed inside one
Brownian pair starting at the left endpoint of that window. -/
private theorem recentered_indep_finite_past (W : ℝ → Ω → ℂ) (s : ℝ) (n : ℕ)
    (h₀ : IsPreBrownianReal (fun t w => (recentered W (s-(n:ℝ)) t w).re) μ)
    (h₁ : IsPreBrownianReal (fun t w => (recentered W (s-(n:ℝ)) t w).im) μ)
    (hI : IndepFun (fun w t => (recentered W (s-(n:ℝ)) t w).re)
      (fun w t => (recentered W (s-(n:ℝ)) t w).im) μ) :
    Indep (MeasurableSpace.comap (fun w t => recentered W s t w) inferInstance)
      (finiteIncrementPast W s n) μ := by
  let c : ℝ := s-(n:ℝ)
  let N : ℝ≥0 := n
  have hN : c+(N:ℝ) = s := by simp [c, N]
  let B (j : Fin 2) (t : ℝ≥0) (w : Ω) :=
    if j = 0 then (recentered W c t w).re else (recentered W c t w).im
  have hB (j : Fin 2) : IsPreBrownianReal (B j) μ := by
    fin_cases j
    · exact h₀
    · exact h₁
  have hInd : iIndepFun (fun j w t => B j t w) μ := indepFun_to_finTwo _ hI
  have hGauss := indepFun_future_past hB hInd N
  let Vf (w : Ω) (p : Fin 2 × ℝ≥0) := B p.1 (N+p.2) w-B p.1 N w
  let Vp (w : Ω) (p : Fin 2 × Iic N) := B p.1 p.2.1 w
  have hfuture : MeasurableSpace.comap (fun w t => recentered W s t w) inferInstance ≤
      MeasurableSpace.comap Vf inferInstance := by
    let G (f : Fin 2 × ℝ≥0 → ℝ) (t : ℝ≥0) := Complex.mk (f (0,t)) (f (1,t))
    have hG : Measurable G := Measurable.of_eval fun t =>
      measurable_mk_complex (measurable_pi_apply (0,t)) (measurable_pi_apply (1,t))
    have hEq : (fun w t => recentered W s t w) = G ∘ Vf := by
      funext w t
      have htime : c+((N+t:ℝ≥0):ℝ) = s+(t:ℝ) := by rw [NNReal.coe_add, ← add_assoc, hN]
      apply Complex.ext
      · change (W (s+(t:ℝ)) w-W s w).re =
          (recentered W c (N+t) w).re-(recentered W c N w).re
        rw [← Complex.sub_re, recentered_sub, htime, hN]
      · change (W (s+(t:ℝ)) w-W s w).im =
          (recentered W c (N+t) w).im-(recentered W c N w).im
        rw [← Complex.sub_im, recentered_sub, htime, hN]
    rw [hEq]
    exact (hG.comp (comap_measurable Vf)).comap_le
  have hpast : finiteIncrementPast W s n ≤ MeasurableSpace.comap Vp inferInstance := by
    apply iSup_le
    rintro ⟨⟨u,v⟩, cu,uv,vs⟩
    let u' : ℝ≥0 := (u-c).toNNReal
    let v' : ℝ≥0 := (v-c).toNNReal
    have hc : c ≤ u := cu
    have huv' : c+(u':ℝ) = u := by
      change c+((u-c).toNNReal:ℝ) = u
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hc)]
      ring
    have hvv' : c+(v':ℝ) = v := by
      change c+((v-c).toNNReal:ℝ) = v
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hc.trans uv))]
      ring
    have huN : u' ≤ N := NNReal.coe_le_coe.mp (by linarith)
    have hvN : v' ≤ N := NNReal.coe_le_coe.mp (by linarith)
    let G (f : Fin 2 × Iic N → ℝ) := Complex.mk
      (f (0,⟨v',hvN⟩)-f (0,⟨u',huN⟩)) (f (1,⟨v',hvN⟩)-f (1,⟨u',huN⟩))
    have hm (j : Fin 2) (t : Iic N) : Measurable (fun f : Fin 2 × Iic N → ℝ => f (j,t)) :=
      measurable_pi_apply (j,t)
    have hG : Measurable G := measurable_mk_complex
      ((hm 0 ⟨v',hvN⟩).sub (hm 0 ⟨u',huN⟩)) ((hm 1 ⟨v',hvN⟩).sub (hm 1 ⟨u',huN⟩))
    change MeasurableSpace.comap (fun w => W v w-W u w) (borel ℂ) ≤ _
    have hEq : (fun w => W v w-W u w) = G ∘ Vp := by
      funext w
      apply Complex.ext
      · change (W v w-W u w).re =
          (recentered W c v' w).re-(recentered W c u' w).re
        rw [← Complex.sub_re, recentered_sub, huv', hvv']
      · change (W v w-W u w).im =
          (recentered W c v' w).im-(recentered W c u' w).im
        rw [← Complex.sub_im, recentered_sub, huv', hvv']
    rw [hEq]
    exact (hG.comp (comap_measurable Vp)).comap_le
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hGauss hfuture) hpast

/-- Standard independent real Brownian coordinates under every recentering
imply independence of all future increments from the full raw past. -/
theorem recentered_indep_incrementPast (W : ℝ → Ω → ℂ) (hW : ∀ t, Measurable (W t))
    (h₀ : ∀ c, IsPreBrownianReal (fun t w => (recentered W c t w).re) μ)
    (h₁ : ∀ c, IsPreBrownianReal (fun t w => (recentered W c t w).im) μ)
    (hI : ∀ c, IndepFun (fun w t => (recentered W c t w).re)
      (fun w t => (recentered W c t w).im) μ) (s : ℝ) :
    Indep (MeasurableSpace.comap (fun w t => recentered W s t w) inferInstance)
      (incrementPast W s) μ := by
  rw [incrementPast_eq_iSup_finite]
  apply Indep.symm
  apply indep_iSup_of_monotone
  · exact fun n => (recentered_indep_finite_past W s n (h₀ _) (h₁ _) (hI _)).symm
  · intro n
    exact (le_iSup (finiteIncrementPast W s) n).trans
      ((incrementPast_eq_iSup_finite W s).symm.le.trans (incrementPast_le W hW s))
  · exact (Measurable.of_eval fun t : ℝ≥0 => (hW (s+(t:ℝ))).sub (hW s)).comap_le
  · exact finiteIncrementPast_mono W s

end SineBetaBKT.PhaseEntranceFuture
