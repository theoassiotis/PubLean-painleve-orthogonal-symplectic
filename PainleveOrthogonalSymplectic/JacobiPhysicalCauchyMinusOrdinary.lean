import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyBlockAssembly
import PainleveOrthogonalSymplectic.JacobiPhysicalContourGeometry
import PainleveOrthogonalSymplectic.RHFiniteCircleL2OrdinaryTraces

/-! Identification of the assembled Cauchy-minus operator with the ordinary
minus trace of the full literal transform on the physical contour. -/

open Complex Filter MeasureTheory Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

local notation "Data" => FiniteErrorContourL2 (Fin 2) Piece P.length
local notation "Chart" => AddCircle (2*Real.pi)
local notation "μC" => (@AddCircle.haarAddCircle (2*Real.pi) _)

private theorem circlePoint_mem_sphere (q : Fin 2) (t : Chart) :
    P.circlePoint q t ∈ Metric.sphere (center q) r := by
  simp [circlePoint, norm_circleRadialPoint, abs_of_pos P.upper.radius_pos]

private theorem circle_remainder_continuousAt (f : Data) (i j q l : Fin 2) (hql : q ≠ l)
    (g : FiniteCircleL2) {z : ℂ}
    (hz : z ∈ Metric.sphere (center q) r) (hv : z ∉ P.errorVertices) :
    ContinuousAt (fun w => circleValue r l g w + ∑ k, P.segmentValue k (f.2 k i j) w) z := by
  have hOther : ‖z-center l‖ ≠ r := by
    intro h
    have hS : z ∈ Metric.sphere (center l) r := by simpa only [Metric.mem_sphere, dist_eq_norm]
    have he := P.eq_errorPieces_of_mem_of_notMem_vertices (i := Sum.inl q) (j := Sum.inl l) hz hS hv
    exact hql (Sum.inl.inj he)
  apply (P.analyticAt_circleValue l g hOther).continuousAt.add
  apply (Finset.analyticAt_fun_sum _ (fun k _ => P.analyticAt_segmentValue k (f.2 k i j) ?_)).continuousAt
  intro h
  have he := P.eq_errorPieces_of_mem_of_notMem_vertices (i := Sum.inl q) (j := Sum.inr k) hz h hv
  simp at he

private theorem circleValue_minus_of_full_limit (q : Fin 2) (f : FiniteCircleL2)
    {H : ℂ → ℂ} {M : Chart → ℂ} {t : Chart}
    (hH : ContinuousAt H (P.circlePoint q t))
    (hLimit : Tendsto (fun z => circleValue r q f z + H z)
      (𝓝[{z | ‖z-center q‖ < r}] (P.circlePoint q t)) (𝓝 (M t))) :
    Tendsto (fun z => circleCauchyEvaluationCLM (2*Real.pi) r (z-center q) f)
      (𝓝[{z | ‖z-center q‖ < r}] (P.circlePoint q t))
      (𝓝 (M t - H (P.circlePoint q t))) := by
  have h := hLimit.sub (hH.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [add_sub_cancel_right] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact circleValue_eq_eval_of_norm P.upper.radius_pos q (ne_of_lt hz) f

/-- The exterior-operator assembly gives the ordinary full interior trace
of the literal transform on the left matching circle almost everywhere. -/
theorem coeFn_cauchyMinus_eq_ordinary_circle_zero (f : Data)
    (i j : Fin 2) {g : Chart → ℂ}
    (hOrd : ∀ᵐ t ∂μC, P.circlePoint 0 t ∉ P.errorVertices ∧
      Tendsto (fun z => P.literalCauchy f z i j)
        (𝓝[{z | ‖z-center 0‖ < r}] (P.circlePoint 0 t)) (𝓝 (g t))) :
    (P.cauchyMinus (Fin 2) f).1.1 i j =ᵐ[μC] g := by
  filter_upwards [hOrd, P.coeFn_cauchyMinus_circle_zero f i j,
    circleCauchyMinus_ae_eq_ordinary_interior_trace P.upper.radius_pos (center 0) (f.1.1 i j)]
    with t hOrd hAE hSelf
  let H := fun z => circleValue r 1 (f.1.2 i j) z + ∑ k, P.segmentValue k (f.2 k i j) z
  have hH := P.circle_remainder_continuousAt f i j 0 1 (by decide)
    (f.1.2 i j) (P.circlePoint_mem_sphere 0 t) hOrd.1
  have hLimit : Tendsto (fun z => circleValue r 0 (f.1.1 i j) z + H z)
      (𝓝[{z | ‖z-center 0‖ < r}] (P.circlePoint 0 t)) (𝓝 (g t)) := by
    convert hOrd.2 using 1
    funext z
    unfold literalCauchy H
    abel
  have hEq := hSelf _ (P.circleValue_minus_of_full_limit 0 (f.1.1 i j) hH hLimit)
  rw [hAE, ← hEq]
  abel

/-- The exterior-operator assembly gives the ordinary full interior trace
of the literal transform on the right matching circle almost everywhere. -/
theorem coeFn_cauchyMinus_eq_ordinary_circle_one (f : Data)
    (i j : Fin 2) {g : Chart → ℂ}
    (hOrd : ∀ᵐ t ∂μC, P.circlePoint 1 t ∉ P.errorVertices ∧
      Tendsto (fun z => P.literalCauchy f z i j)
        (𝓝[{z | ‖z-center 1‖ < r}] (P.circlePoint 1 t)) (𝓝 (g t))) :
    (P.cauchyMinus (Fin 2) f).1.2 i j =ᵐ[μC] g := by
  filter_upwards [hOrd, P.coeFn_cauchyMinus_circle_one f i j,
    circleCauchyMinus_ae_eq_ordinary_interior_trace P.upper.radius_pos (center 1) (f.1.2 i j)]
    with t hOrd hAE hSelf
  let H := fun z => circleValue r 0 (f.1.1 i j) z + ∑ k, P.segmentValue k (f.2 k i j) z
  have hH := P.circle_remainder_continuousAt f i j 1 0 (by decide)
    (f.1.1 i j) (P.circlePoint_mem_sphere 1 t) hOrd.1
  have hLimit : Tendsto (fun z => circleValue r 1 (f.1.2 i j) z + H z)
      (𝓝[{z | ‖z-center 1‖ < r}] (P.circlePoint 1 t)) (𝓝 (g t)) := by
    convert hOrd.2 using 1
    funext z
    unfold literalCauchy H
    abel
  have hEq := hSelf _ (P.circleValue_minus_of_full_limit 1 (f.1.2 i j) hH hLimit)
  rw [hAE, ← hEq]
  abel

private theorem segment_remainder_continuousAt (f : Data) (i j : Fin 2) (k : Piece)
    {z : ℂ} (hz : z ∈ P.segmentSupport k) (hv : z ∉ P.errorVertices) :
    ContinuousAt (fun w => circleValue r 0 (f.1.1 i j) w + circleValue r 1 (f.1.2 i j) w +
      ∑ q ∈ Finset.univ.erase k, P.segmentValue q (f.2 q i j) w) z := by
  have hCircle (q : Fin 2) : ‖z-center q‖ ≠ r := by
    intro h
    have hS : z ∈ Metric.sphere (center q) r := by simpa only [Metric.mem_sphere, dist_eq_norm]
    have he := P.eq_errorPieces_of_mem_of_notMem_vertices (i := Sum.inr k) (j := Sum.inl q) hz hS hv
    simp at he
  apply ((P.analyticAt_circleValue 0 (f.1.1 i j) (hCircle 0)).continuousAt.add
    (P.analyticAt_circleValue 1 (f.1.2 i j) (hCircle 1)).continuousAt).add
  apply (Finset.analyticAt_fun_sum _ (fun q hq => P.analyticAt_segmentValue q (f.2 q i j) ?_)).continuousAt
  intro h
  have he := P.eq_errorPieces_of_mem_of_notMem_vertices (i := Sum.inr k) (j := Sum.inr q) hz h hv
  exact (Finset.mem_erase.mp hq).1 (Sum.inr.inj he).symm

private theorem tendsto_translate_affineSegmentSide (p d : ℂ) (b : Bool) (s : ℝ) :
    Tendsto (fun z : ℂ => p + z) (𝓝[affineSegmentSide 0 d b] (d*(s:ℂ)))
      (𝓝[affineSegmentSide p d b] (p+d*(s:ℂ))) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(continuous_const.add continuous_id).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  cases b <;> simpa [affineSegmentSide, add_sub_cancel_left] using hz

/-- The full oriented minus trace on an open arm equals the assembled
Cauchy-minus operator almost everywhere. In the attachment-to-bridge chart
the minus side reverses on the two right-hand pieces. -/
theorem coeFn_cauchyMinus_eq_ordinary_segment (f : Data) (i j : Fin 2) (k : Piece)
    {g : ℝ → ℂ}
    (hOrd : ∀ s ∈ Ioo 0 (P.length k), P.point k s ∉ P.errorVertices ∧
      Tendsto (fun z => P.literalCauchy f z i j)
        (𝓝[affineSegmentSide (P.attachment k) (P.direction k) (!P.outward k)] (P.point k s))
        (𝓝 (g s))) :
    (P.cauchyMinus (Fin 2) f).2 k i j =ᵐ[finiteSegmentJumpMeasure (P.length k)] g := by
  let H := fun z => circleValue r 0 (f.1.1 i j) z + circleValue r 1 (f.1.2 i j) z +
    ∑ q ∈ Finset.univ.erase k, P.segmentValue q (f.2 q i j) z
  have hDecomp (z : ℂ) :
      P.literalCauchy f z i j = P.segmentValue k (f.2 k i j) z + H z := by
    unfold literalCauchy H
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    abel
  have hSelf := finiteSegmentCauchyMinus_ae_eq_ordinary_trace
      (P.length k) (P.outward k) (P.direction_ne_zero k) (f.2 k i j)
      (g := fun s => g s-H (P.point k s)) (by
    intro s hs
    have hH := P.segment_remainder_continuousAt f i j k
      (mem_image_of_mem _ (Ioo_subset_Icc_self hs)) (hOrd s hs).1
    have hL := (hOrd s hs).2.sub (hH.tendsto.mono_left nhdsWithin_le_nhds)
    change Tendsto (fun z => P.literalCauchy f z i j - H z) _ _ at hL
    simp only [hDecomp, add_sub_cancel_right] at hL
    have hTranslated := hL.comp
      (tendsto_translate_affineSegmentSide (P.attachment k) (P.direction k) (!P.outward k) s)
    apply hTranslated.congr
    intro z
    rw [Function.comp_apply, P.segmentValue_eq_eval, add_sub_cancel_left])
  filter_upwards [P.coeFn_cauchyMinus_segment f k i j,hSelf] with s hAE hs
  rw [hAE, ← hs]
  change g s - H (P.point k s) + H (P.point k s) = g s
  abel

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
