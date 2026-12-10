module

public import PainleveOrthogonalSymplectic.RHFiniteSegmentReversal
public import PainleveOrthogonalSymplectic.JacobiExteriorContour
import Mathlib.Tactic

/-! Exact oriented segment blocks of the four-piece exterior Jacobi polygon. -/
open Complex Filter MeasureTheory Set
open scoped Real Topology ENNReal
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

local notation "μR" => (Measure.restrict (volume : Measure ℝ) (Ioi (0 : ℝ)))
variable {r : ℝ} (P : JacobiExteriorContour r)

theorem point_length (k : Piece) : P.point k (P.length k) = P.bridge k := by
  have hn := Complex.ofReal_ne_zero.mpr (ne_of_gt (P.length_pos k))
  change (‖P.bridge k-P.attachment k‖ : ℂ) ≠ 0 at hn
  unfold point direction jacobiLensUnitDirection length
  rw [div_mul_cancel₀ _ hn]
  ring

theorem same_bridge {k l : Piece} (h : k.1=l.1) : P.bridge k=P.bridge l := by
  simp only [bridge,h]

private theorem unitDirection_reverse (p q : ℂ) :
    jacobiLensUnitDirection p q = -jacobiLensUnitDirection q p := by
  simp only [jacobiLensUnitDirection,norm_sub_rev q p]
  ring

/-- Distinct pieces on the same lip have distinct directions at their common bridge. -/
theorem direction_ne_of_same_lip {k l : Piece} (hLip : k.1=l.1) (hne : k.2≠l.2) :
    P.direction k≠P.direction l := by
  rcases k with ⟨b,i⟩
  rcases l with ⟨c,j⟩
  dsimp only at hLip hne
  subst c
  have hu : jacobiLensUnitDirection P.upperLeft (jacobiLensBridge r 1) ≠
      jacobiLensUnitDirection P.upperRight (jacobiLensBridge r 1) := by
    intro he
    apply P.upper.bridge_directions.2.2
    rw [unitDirection_reverse (jacobiLensBridge r 1) P.upperLeft,
      unitDirection_reverse (jacobiLensBridge r 1) P.upperRight,he]
  have hl : jacobiLensUnitDirection P.lowerLeft (jacobiLensBridge r (-1)) ≠
      jacobiLensUnitDirection P.lowerRight (jacobiLensBridge r (-1)) := by
    intro he
    apply P.lower.bridge_directions.2.2
    rw [unitDirection_reverse (jacobiLensBridge r (-1)) P.lowerLeft,
      unitDirection_reverse (jacobiLensBridge r (-1)) P.lowerRight,he]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [direction,attachment,bridge,ne_comm]

/-- Signed Cauchy kernel with source `k` and target `l`, both in attachment coordinates. -/
def segmentKernel (k l : Piece) (x s : ℝ) : ℂ :=
  (if P.outward k then 1 else -1) *
    (((2*(Real.pi:ℂ)*I)⁻¹ * P.direction k)/(P.point k s-P.point l x))

/-- Actual bounded bridge-touching block for distinct pieces of a single lip. -/
def bridgeSegmentOperator (k l : Piece) (hLip : k.1=l.1) (hne : k.2≠l.2) :
    FiniteSegmentL2 (P.length k) →L[ℂ] FiniteSegmentL2 (P.length l) :=
  finiteSegmentBridgeOperator (P.length k) (P.length l) (P.outward k)
    (P.norm_direction k) (P.norm_direction l) (P.direction_ne_of_same_lip hLip hne)

theorem norm_bridgeSegmentOperator_le (k l : Piece) (hLip : k.1=l.1) (hne : k.2≠l.2) :
    ‖P.bridgeSegmentOperator k l hLip hne‖ ≤
      4*(1/(2*Real.pi*(‖P.direction k-P.direction l‖/2))) :=
  norm_finiteSegmentBridgeOperator_le _ _ _ _ _ _

/-- The bridge block has the exact oriented finite contour kernel. -/
theorem coeFn_bridgeSegmentOperator (k l : Piece) (hLip : k.1=l.1) (hne : k.2≠l.2)
    (f : FiniteSegmentL2 (P.length k)) :
    P.bridgeSegmentOperator k l hLip hne f =ᵐ[(μR).restrict (Iic (P.length l))]
      fun x => ∫ s in Ioc 0 (P.length k), P.segmentKernel k l x s*f s := by
  have hB : P.attachment k+P.direction k*(P.length k:ℂ) =
      P.attachment l+P.direction l*(P.length l:ℂ) :=
    (P.point_length k).trans ((P.same_bridge hLip).trans (P.point_length l).symm)
  exact coeFn_finiteSegmentBridgeOperator _ _ _ _ _ _ _ _ hB f

/-- The physical arclength point is the corresponding affine polygon piece. -/
theorem point_eq_piece (k : Piece) (s : ℝ) :
    P.point k s = jacobiLensPiece r (if k.1 then 1 else -1)
      (if k.1 then P.upperLeft else P.lowerLeft)
      (if k.1 then P.upperRight else P.lowerRight) k.2 (s/P.length k) := by
  rw [P.point_eq_segment]
  rcases k with ⟨b,j⟩
  cases b <;> simp [attachment,bridge,jacobiLensPiece]

/-- Explicit positive gap between the upper and lower exterior polygons. -/
def verticalGap : ℝ :=
  min (min P.upperLeft.im P.upperRight.im) (r+1) -
    max (max P.lowerLeft.im P.lowerRight.im) (-(r+1))

theorem verticalGap_pos : 0 < P.verticalGap :=
  (jacobiLens_all_upper_lower_distance P.upper P.lower
    (t := 0) (s := 0) (by norm_num) (by norm_num) 0 0).1

/-- Every upper/lower pair has the same strictly positive Euclidean separation. -/
theorem cross_lip_separation (k l : Piece) (hLip : k.1≠l.1)
    {x s : ℝ} (hx : x ∈ Ioc 0 (P.length l)) (hs : s ∈ Ioc 0 (P.length k)) :
    P.verticalGap ≤ ‖P.point k s-P.point l x‖ := by
  have hsp : s/P.length k ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs.1.le (P.length_pos k).le, (div_le_one₀ (P.length_pos k)).mpr hs.2⟩
  have hxp : x/P.length l ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.1.le (P.length_pos l).le, (div_le_one₀ (P.length_pos l)).mpr hx.2⟩
  rw [P.point_eq_piece k s,P.point_eq_piece l x]
  rcases k with ⟨b,i⟩
  rcases l with ⟨c,j⟩
  cases b <;> cases c
  · exact False.elim (hLip rfl)
  · simpa only [Bool.false_eq_true,ite_false,ite_true,norm_sub_rev,verticalGap] using
      (jacobiLens_all_upper_lower_distance P.upper P.lower hxp hsp j i).2
  · simpa only [Bool.false_eq_true,ite_false,ite_true,verticalGap] using
      (jacobiLens_all_upper_lower_distance P.upper P.lower hsp hxp i j).2
  · exact False.elim (hLip rfl)

/-- Actual upper/lower interaction on finite arclength spaces. -/
def separatedSegmentOperator (k l : Piece) (hLip : k.1≠l.1) :
    FiniteSegmentL2 (P.length k) →L[ℂ] FiniteSegmentL2 (P.length l) :=
  finiteSegmentSeparatedOperator (P.length_pos k) (P.length_pos l) P.verticalGap_pos
    (P.outward k) (P.attachment k) (P.attachment l) (v := P.direction l) (P.norm_direction k)
    (fun _x hx _s hs => P.cross_lip_separation k l hLip hx hs)

theorem norm_separatedSegmentOperator_le (k l : Piece) (hLip : k.1≠l.1) :
    ‖P.separatedSegmentOperator k l hLip‖ ≤
      4*((P.length k+P.length l)/(2*Real.pi*P.verticalGap)) :=
  norm_finiteSegmentSeparatedOperator_le _ _ _ _ _ _ _ _

/-- The separated block also has the uncut actual oriented Cauchy kernel. -/
theorem coeFn_separatedSegmentOperator (k l : Piece) (hLip : k.1≠l.1)
    (f : FiniteSegmentL2 (P.length k)) :
    P.separatedSegmentOperator k l hLip f =ᵐ[(μR).restrict (Iic (P.length l))]
      fun x => ∫ s in Ioc 0 (P.length k), P.segmentKernel k l x s*f s := by
  have hA := coeFn_finiteSegmentSeparatedOperator (P.length_pos k) (P.length_pos l) P.verticalGap_pos
    (P.outward k) (P.attachment k) (P.attachment l) (v := P.direction l) (P.norm_direction k)
    (fun _x hx _s hs => P.cross_lip_separation k l hLip hx hs) f
  have hMem : ∀ᵐ x ∂(μR).restrict (Iic (P.length l)), x ∈ Ioc 0 (P.length l) := by
    rw [finiteSegmentMeasure_eq]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [hA,hMem] with x hA hx
  unfold separatedSegmentOperator
  rw [hA]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hh : x ≤ P.length l ∧ s ≤ P.length k := ⟨hx.2,hs.2⟩
  simp [finiteSeparatedSegmentKernel,hh,segmentKernel,point]

/-- All twelve actual off-diagonal oriented polygon blocks, with diagonal zero. -/
def segmentInteraction (k l : Piece) :
    FiniteSegmentL2 (P.length k) →L[ℂ] FiniteSegmentL2 (P.length l) :=
  if heq : k=l then 0 else
    if hLip : k.1=l.1 then P.bridgeSegmentOperator k l hLip
      (by intro hh; exact heq (Prod.ext hLip hh))
    else P.separatedSegmentOperator k l hLip

@[simp] theorem segmentInteraction_self (k : Piece) : P.segmentInteraction k k=0 := by
  simp [segmentInteraction]

/-- Exact finite contour integral for every pair of distinct polygon pieces. -/
theorem coeFn_segmentInteraction (k l : Piece) (hne : k≠l)
    (f : FiniteSegmentL2 (P.length k)) :
    P.segmentInteraction k l f =ᵐ[(μR).restrict (Iic (P.length l))]
      fun x => ∫ s in Ioc 0 (P.length k), P.segmentKernel k l x s*f s := by
  unfold segmentInteraction
  rw [dite_eq_right hne]
  split_ifs with hLip
  · exact P.coeFn_bridgeSegmentOperator k l hLip _ f
  · exact P.coeFn_separatedSegmentOperator k l hLip f

/-- Entrywise matrix block, with no additional boundary-regularity premise. -/
def matrixSegmentInteraction (ι : Type*) [Fintype ι] (k l : Piece) :
    MatrixFiniteSegmentL2 ι (P.length k) →L[ℂ] MatrixFiniteSegmentL2 ι (P.length l) :=
  finiteContourMatrixTransfer (P.segmentInteraction k l)

theorem matrixSegmentInteraction_apply (ι : Type*) [Fintype ι] (k l : Piece)
    (f : MatrixFiniteSegmentL2 ι (P.length k)) (i j : ι) :
    P.matrixSegmentInteraction ι k l f i j = P.segmentInteraction k l (f i j) := rfl

@[simp] theorem matrixSegmentInteraction_self (ι : Type*) [Fintype ι] (k : Piece) :
    P.matrixSegmentInteraction ι k k=0 := by
  apply ContinuousLinearMap.ext
  intro f
  funext i j
  change P.segmentInteraction k k (f i j)=0
  rw [P.segmentInteraction_self]
  rfl

/-- Explicit Schur bound for each block of the finite polygon table. -/
def segmentInteractionBound (k l : Piece) : ℝ :=
  if k=l then 0 else if k.1=l.1 then
    4*(1/(2*Real.pi*(‖P.direction k-P.direction l‖/2)))
  else 4*((P.length k+P.length l)/(2*Real.pi*P.verticalGap))

theorem segmentInteractionBound_nonneg (k l : Piece) : 0 ≤ P.segmentInteractionBound k l := by
  have hL := P.length_pos k
  have hM := P.length_pos l
  have hGap := P.verticalGap_pos
  unfold segmentInteractionBound
  split_ifs <;> positivity

theorem norm_segmentInteraction_le (k l : Piece) :
    ‖P.segmentInteraction k l‖ ≤ P.segmentInteractionBound k l := by
  unfold segmentInteraction segmentInteractionBound
  split_ifs with heq hLip
  · simp
  · exact P.norm_bridgeSegmentOperator_le k l hLip _
  · exact P.norm_separatedSegmentOperator_le k l hLip

theorem norm_matrixSegmentInteraction_le (ι : Type*) [Fintype ι] (k l : Piece) :
    ‖P.matrixSegmentInteraction ι k l‖ ≤ P.segmentInteractionBound k l :=
  (norm_finiteContourMatrixTransfer_le _).trans (P.norm_segmentInteraction_le k l)

/-- Every entry of every off-diagonal matrix block is the actual signed contour integral. -/
theorem coeFn_matrixSegmentInteraction (ι : Type*) [Fintype ι] (k l : Piece) (hne : k≠l)
    (f : MatrixFiniteSegmentL2 ι (P.length k)) (i j : ι) :
    P.matrixSegmentInteraction ι k l f i j =ᵐ[(μR).restrict (Iic (P.length l))]
      fun x => ∫ s in Ioc 0 (P.length k), P.segmentKernel k l x s*f i j s :=
  P.coeFn_segmentInteraction k l hne (f i j)

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
