import JointMoments.HuaPickrellExteriorOperator
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Finite positive-trace criteria for the exterior kernel operator in AKW,
Lemma 2.14. These are explicit bounds on arbitrary finite orthonormal
families; no trace-class API is asserted. -/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace JointMoments
noncomputable section

variable {α : Type*} [MeasurableSpace α] {m : Measure α}

private theorem exterior_norm_sq (u : Lp ℝ 2 m) : ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, pow_two]

/-- Rowwise Bessel's inequality bounds every finite square sum for the
one-sided exterior operator by the exterior diagonal integral. -/
theorem sum_norm_exterior_kernelOperator_sq_le
    (A : Set α) (hA : MeasurableSet A)
    (P : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) (K : α → α → ℝ) (D : α → ℝ)
    (haction : ∀ f : Lp ℝ 2 m, P f =ᵐ[m] fun x => ∫ y, K x y * f y ∂m)
    (hrow : ∀ᵐ x ∂m, MemLp (K x) 2 m ∧ (∫ y, K x y ^ 2 ∂m) ≤ D x)
    (hD : IntegrableOn D Aᶜ m)
    {ι : Type*} (v : ι → Lp ℝ 2 m) (hv : Orthonormal ℝ v) (S : Finset ι) :
    ∑ i ∈ S, ‖((1 - indicatorOnL2 (m := m) A hA) * P) (v i)‖ ^ 2 ≤ ∫ x in Aᶜ, D x ∂m := by
  classical
  let T : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m := (1 - indicatorOnL2 (m := m) A hA) * P
  have hi (i : ι) : Integrable (fun x => (T (v i) x) ^ 2) m :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have heq : ∀ᵐ x ∂m, ∀ i ∈ S, T (v i) x =
      Aᶜ.indicator (fun x => ∫ y, K x y * v i y ∂m) x := by
    apply (S.eventually_all).mpr
    intro i hi
    filter_upwards [one_sub_indicatorOnL2_apply_ae A hA (P (v i)), haction (v i)]
      with x hx hy
    change ((1 - indicatorOnL2 A hA) (P (v i))) x = _
    rw [hx]
    by_cases h : x ∈ Aᶜ <;> simp [h, Set.indicator, hy]
  have hbound : ∀ᵐ x ∂m, (∑ i ∈ S, (T (v i) x) ^ 2) ≤ Aᶜ.indicator D x := by
    filter_upwards [heq, hrow] with x hx hr
    by_cases h : x ∈ Aᶜ
    · rw [indicator_of_mem h]
      let r := hr.1.toLp (K x)
      have hInner (i : ι) : ⟪v i, r⟫_ℝ = ∫ y, K x y * v i y ∂m := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp hr.1] with y hy
        simp [RCLike.inner_apply, r, hy]
      have hNorm : ‖r‖ ^ 2 = ∫ y, K x y ^ 2 ∂m := by
        rw [exterior_norm_sq]
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp hr.1] with y hy
        exact congrArg (· ^ 2) hy
      calc
        _ = ∑ i ∈ S, ‖⟪v i, r⟫_ℝ‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hx i hi, indicator_of_mem h, ← hInner i, Real.norm_eq_abs, sq_abs]
        _ ≤ ‖r‖ ^ 2 := hv.sum_inner_products_le r
        _ ≤ D x := hNorm ▸ hr.2
    · simp only [indicator_of_notMem h]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i hi
      rw [hx i hi, indicator_of_notMem h, zero_pow (by decide : 2 ≠ 0)]
  calc
    _ = ∫ x, ∑ i ∈ S, (T (v i) x) ^ 2 ∂m := by
      rw [integral_finsetSum S (fun i _ => hi i)]
      apply Finset.sum_congr rfl
      intro i _
      exact exterior_norm_sq _
    _ ≤ ∫ x, Aᶜ.indicator D x ∂m := integral_mono_ae
      (integrable_finsetSum S (fun i _ => hi i))
      ((integrable_indicator_iff hA.compl).mpr hD) hbound
    _ = _ := integral_indicator hA.compl


section FiniteTrace

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The finite orthonormal-family square-sum criterion, without invoking
any trace-class operator API. -/
def FiniteSquareSumBound (T : E →L[ℝ] E) (C : ℝ) : Prop :=
  ∀ (ι : Type u) (v : ι → E), Orthonormal ℝ v → ∀ S : Finset ι,
    ∑ i ∈ S, ‖T (v i)‖ ^ 2 ≤ C

/-- The finite square-sum criterion has the same bound for the adjoint. -/
theorem FiniteSquareSumBound.adjoint {T : E →L[ℝ] E} {C : ℝ}
    (hT : FiniteSquareSumBound T C) : FiniteSquareSumBound T.adjoint C := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ E
  have hTb : Summable (fun j : w => ‖T (b j)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (hT w b b.orthonormal)
  intro ι v hv S
  have hinner (i : ι) (j : w) :
      ⟪T.adjoint (v i), b j⟫_ℝ * ⟪b j, T.adjoint (v i)⟫_ℝ =
        ‖⟪v i, T (b j)⟫_ℝ‖ ^ 2 := by
    have hL : ⟪T.adjoint (v i), b j⟫_ℝ = ⟪v i, T (b j)⟫_ℝ :=
      T.adjoint_inner_left (b j) (v i)
    have hR : ⟪b j, T.adjoint (v i)⟫_ℝ = ⟪v i, T (b j)⟫_ℝ :=
      (real_inner_comm _ _).trans hL
    rw [hL, hR]
    rw [Real.norm_eq_abs, sq_abs, pow_two]
  have hsum (i : ι) : Summable (fun j : w => ‖⟪v i, T (b j)⟫_ℝ‖ ^ 2) := by
    simpa only [hinner] using b.summable_inner_mul_inner (T.adjoint (v i)) (T.adjoint (v i))
  have hparseval (i : ι) : (∑' j : w, ‖⟪v i, T (b j)⟫_ℝ‖ ^ 2) =
      ‖T.adjoint (v i)‖ ^ 2 := by
    simpa only [hinner, real_inner_self_eq_norm_sq] using
      b.tsum_inner_mul_inner (T.adjoint (v i)) (T.adjoint (v i))
  calc
    _ = ∑ i ∈ S, ∑' j : w, ‖⟪v i, T (b j)⟫_ℝ‖ ^ 2 := by simp only [hparseval]
    _ = ∑' j : w, ∑ i ∈ S, ‖⟪v i, T (b j)⟫_ℝ‖ ^ 2 :=
      (Summable.tsum_finsetSum (fun i _ => hsum i)).symm
    _ ≤ ∑' j : w, ‖T (b j)‖ ^ 2 :=
      (hasSum_sum (fun i (_ : i ∈ S) => (hsum i).hasSum)).summable.tsum_le_tsum
        (fun j => hv.sum_inner_products_le (T (b j))) hTb
    _ ≤ C := Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (hT w b b.orthonormal)


/-- The finite square-sum condition is equivalent for an operator and its
adjoint, with exactly the same numerical bound. -/
theorem finiteSquareSumBound_adjoint_iff (T : E →L[ℝ] E) (C : ℝ) :
    FiniteSquareSumBound T.adjoint C ↔ FiniteSquareSumBound T C := by
  constructor
  · intro h
    simpa only [ContinuousLinearMap.adjoint_adjoint] using h.adjoint
  · exact FiniteSquareSumBound.adjoint


/-- Positivity together with a common bound on all finite orthonormal
diagonal sums. This is the finite positive-trace criterion only. -/
def FinitePositiveTraceBound (B : E →L[ℝ] E) (C : ℝ) : Prop :=
  star B = B ∧ (∀ f : E, 0 ≤ ⟪B f, f⟫_ℝ) ∧
    ∀ (ι : Type u) (v : ι → E), Orthonormal ℝ v → ∀ S : Finset ι,
      ∑ i ∈ S, ⟪B (v i), v i⟫_ℝ ≤ C

/-- Passing the finite square-sum bound to the adjoint gives the positive
compression criterion for an actual orthogonal projection. -/
theorem finitePositiveTraceBound_exterior_compression
    (P Q : E →L[ℝ] E) (hP : P * P = P)
    (hPs : star P = P) (hQs : star Q = Q) (C : ℝ)
    (hT : FiniteSquareSumBound ((1 - Q) * P) C) :
    FinitePositiveTraceBound ((1 - Q) * P * (1 - Q)) C := by
  let T : E →L[ℝ] E := (1 - Q) * P
  have hGram : T * star T = (1 - Q) * P * (1 - Q) := by
    simp only [T, star_mul, star_sub, star_one, hPs, hQs]
    calc
      (1 - Q) * P * (P * (1 - Q)) = (1 - Q) * (P * P) * (1 - Q) := by
        noncomm_ring
      _ = _ := by rw [hP]
  have hinner (f : E) : ⟪((1 - Q) * P * (1 - Q)) f, f⟫_ℝ = ‖T.adjoint f‖ ^ 2 := by
    rw [← hGram]
    change ⟪T (T.adjoint f), f⟫_ℝ = _
    rw [← T.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hstar : star ((1 - Q) * P * (1 - Q)) = (1 - Q) * P * (1 - Q) := by
    simp only [star_mul, star_sub, star_one, hPs, hQs]
    noncomm_ring
  refine ⟨hstar, fun f => (hinner f).symm ▸ sq_nonneg _, ?_⟩
  intro ι v hv S
  simp_rw [hinner]
  exact hT.adjoint ι v hv S

end FiniteTrace


/-- The exterior positive compression has uniformly bounded finite
orthonormal diagonal sums, from the actual kernel action and row bound. -/
theorem finitePositiveTraceBound_exterior_kernelOperator
    (A : Set α) (hA : MeasurableSet A)
    (P : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) (K : α → α → ℝ) (D : α → ℝ)
    (hP : P * P = P) (hPs : star P = P)
    (haction : ∀ f : Lp ℝ 2 m, P f =ᵐ[m] fun x => ∫ y, K x y * f y ∂m)
    (hrow : ∀ᵐ x ∂m, MemLp (K x) 2 m ∧ (∫ y, K x y ^ 2 ∂m) ≤ D x)
    (hD : IntegrableOn D Aᶜ m) :
    FinitePositiveTraceBound
      ((1 - indicatorOnL2 (m := m) A hA) * P * (1 - indicatorOnL2 A hA))
      (∫ x in Aᶜ, D x ∂m) := by
  apply finitePositiveTraceBound_exterior_compression P (indicatorOnL2 A hA)
    hP hPs (indicatorOnL2_star A hA)
  intro ι v hv S
  exact sum_norm_exterior_kernelOperator_sq_le A hA P K D haction hrow hD v hv S


/-- The literal infinite kernel satisfies the real-integral row bound,
with no projection identity assumed. -/
theorem huaPickrell_row_integral_sq_le (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∀ᵐ x : ℝ ∂volume, MemLp (huaPickrellKernel s x) 2 volume ∧
      (∫ y, huaPickrellKernel s x y ^ 2) ≤ huaPickrellKernel s x x := by
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
  have hi := integrable_huaPickrellKernel_row_sq s hs hx
  have hle := lintegral_huaPickrellKernel_row_sq_le s hs hx
  have hD₀ : 0 ≤ huaPickrellKernel s x x := by
    have hn := ISDE.huaPickrellCorrelation_nonneg_of_kernelLimit
      (ISDE.huaPickrellKernelLimit s (by linarith)) (y := fun _ : Fin 1 => x) (fun _ => hx)
    change 0 ≤ Matrix.det (fun _ _ : Fin 1 => ISDE.huaPickrellBesselKernel s x x) at hn
    rwa [huaPickrellKernel_eq_isde,
      ← Matrix.det_fin_one (fun _ _ : Fin 1 => ISDE.huaPickrellBesselKernel s x x)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)] at hle
  exact ⟨memLp_huaPickrellKernel_row s hs hx, (ENNReal.ofReal_le_ofReal_iff hD₀).mp hle⟩

/-- The actual Hua–Pickrell kernel action has the exterior finite positive
trace bound whenever its diagonal is integrable there and the supplied
operator is an orthogonal projection. -/
theorem finitePositiveTraceBound_huaPickrell_exteriorOperator {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s)
    (P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (hP : P * P = P) (hPs : star P = P)
    (haction : ∀ f : Lp ℝ 2 (volume : Measure ℝ),
      P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y)
    (hD : IntegrableOn (fun x : ℝ => huaPickrellKernel s x x) {x : ℝ | |x| < R}ᶜ) :
    FinitePositiveTraceBound
      ((1 - huaPickrellInsideProjection R) * P * (1 - huaPickrellInsideProjection R))
      (∫ x in {x : ℝ | |x| < R}ᶜ, huaPickrellKernel s x x) :=
  finitePositiveTraceBound_exterior_kernelOperator {x : ℝ | |x| < R}
    (isOpen_lt continuous_abs continuous_const).measurableSet P (huaPickrellKernel s)
    (fun x => huaPickrellKernel s x x) hP hPs haction (huaPickrell_row_integral_sq_le s hs) hD


/-- The exterior intensity bound supplies actual diagonal integrability
and the matching real integral bound. Interval endpoints are Lebesgue null. -/
theorem huaPickrell_exterior_diagonal_integrable_lt_one {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R)
    (htrace : (∫⁻ x in {x : ℝ | R < |x|},
      ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1) :
    IntegrableOn (fun x : ℝ => huaPickrellKernel s x x) {x : ℝ | |x| < R}ᶜ ∧
      (∫ x in {x : ℝ | |x| < R}ᶜ, huaPickrellKernel s x x) < 1 := by
  let A := {x : ℝ | |x| < R}
  let D : ℝ → ℝ := fun x => huaPickrellKernel s x x
  have hr : Aᶜ =ᵐ[volume] {x : ℝ | R < |x|} := by
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ R by simp [ae_iff],
      show ∀ᵐ x : ℝ ∂volume, x ≠ -R by simp [ae_iff]] with x hx hnx
    have habs : |x| ≠ R := by
      intro he
      rcases (abs_eq hR.le).mp he with he | he
      · exact hx he
      · exact hnx he
    apply propext
    change (¬ |x| < R) ↔ R < |x|
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (Ne.symm habs),
      fun h => not_lt_of_ge h.le⟩
  have hm : Measurable D := by
    simp only [D, huaPickrellKernel_eq_isde]
    apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
    exact (ISDE.continuousOn_huaPickrellBesselKernel s).comp
      (continuous_id.prodMk continuous_id).continuousOn (fun _ hx => ⟨hx, hx⟩)
  have hnonneg : ∀ᵐ x : ℝ ∂volume, 0 ≤ D x :=
    (huaPickrell_row_integral_sq_le s hs).mono fun x hx =>
      (integral_nonneg fun _ => sq_nonneg _).trans hx.2
  have hD₀ : ∀ᵐ x ∂(volume.restrict Aᶜ), 0 ≤ D x :=
    Measure.restrict_le_self.absolutelyContinuous.ae_le hnonneg
  have hb : (∫⁻ x in Aᶜ, ENNReal.ofReal (D x)) < 1 := by
    rw [Measure.restrict_congr_set hr]
    simpa only [D, huaPickrellKernel_eq_isde] using htrace
  have hi : IntegrableOn D Aᶜ := (lintegral_ofReal_ne_top_iff_integrable
    hm.aestronglyMeasurable hD₀).mp (ne_of_lt (hb.trans (by simp)))
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hD₀, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)] at hb
  exact hb

/-- The checked exterior intensity tail supplies a radius and a finite
positive-trace bound strictly below one for the actual compression. The
projection realization and its literal kernel action remain explicit. -/
theorem exists_finitePositiveTraceBound_huaPickrell_exteriorOperator {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s)
    (P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (hP : P * P = P) (hPs : star P = P)
    (haction : ∀ f : Lp ℝ 2 (volume : Measure ℝ),
      P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y) :
    ∃ R : ℝ, 0 < R ∧
      (∫ x in {x : ℝ | |x| < R}ᶜ, huaPickrellKernel s x x) < 1 ∧
      FinitePositiveTraceBound
        ((1 - huaPickrellInsideProjection R) * P * (1 - huaPickrellInsideProjection R))
        (∫ x in {x : ℝ | |x| < R}ᶜ, huaPickrellKernel s x x) := by
  obtain ⟨R, hR, htrace⟩ := exists_pos_lintegral_huaPickrellBesselKernel_exterior_lt_one hs
  obtain ⟨hi, hlt⟩ := huaPickrell_exterior_diagonal_integrable_lt_one hs hR htrace
  exact ⟨R, hR, hlt,
    finitePositiveTraceBound_huaPickrell_exteriorOperator hs P hP hPs haction hi⟩

end
end JointMoments
