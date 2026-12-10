module

public import PainleveOrthogonalSymplectic.JacobiInverseRayCrossing
public import PainleveOrthogonalSymplectic.RHLInfPointwiseJets
import all PainleveOrthogonalSymplectic.RHMatchingAngular
import all PainleveOrthogonalSymplectic.RHMatchingCircle
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The actual right finite Jacobi matching circle gives a static L∞ symbol.
Its exceptional angles are finite by reflection of the exact inverse-ray
crossing theorem. All positive real-time jets vanish identically. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff Matrix Matrix.Norms.Operator
open private circleRadialPoint_injective from PainleveOrthogonalSymplectic.RHMatchingAngular
open private norm_rhEntry_le from PainleveOrthogonalSymplectic.RHMatchingCircle

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0<T)]

/-- The standard positively oriented angular parametrization at one. -/
def jacobiRightCirclePoint (r : ℝ) (t : AddCircle T) : ℂ := 1+circleRadialPoint r t

omit [Fact (0<T)] in
theorem continuous_jacobiRightCirclePoint (r : ℝ) : Continuous (jacobiRightCirclePoint (T := T) r) :=
  continuous_const.add (continuous_circleRadialPoint r)

omit [Fact (0<T)] in
@[simp] theorem norm_jacobiRightCirclePoint_sub_one (r : ℝ) (t : AddCircle T) :
    ‖jacobiRightCirclePoint r t-1‖=|r| := by simp [jacobiRightCirclePoint,norm_circleRadialPoint]

/-- Reflection about the interval midpoint preserves its off-cut domain. -/
theorem jacobiOuterDomain_reflect_iff (z : ℂ) : 1-z∈jacobiOuterDomain ↔ z∈jacobiOuterDomain := by
  have h (w : ℂ) : w∈jacobiOuterDomain → 1-w∈jacobiOuterDomain := by
    rintro (hi | hr | hr)
    · exact Or.inl (by simpa using neg_ne_zero.mpr hi)
    · exact Or.inr (Or.inr (by simpa using sub_lt_sub_left hr 1))
    · exact Or.inr (Or.inl (by simpa using sub_neg.mpr hr))
  exact ⟨fun hz => by simpa only [sub_sub_cancel] using h (1-z) hz,h z⟩

/-- Reflection carries the exact finite right coordinate to the left one. -/
theorem jacobiRightCoordinate_reflect (N : ℕ) (z : ℂ) :
    jacobiRightCoordinate N z=jacobiLocalCoordinate N (1-z) := rfl

/-- A fixed sufficiently small right circle has only finitely many physical
cut/model-ray intersection points, simultaneously for every positive rank. -/
theorem exists_jacobiRightCircle_finite_exceptional_points :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r, 0<r → r<δ → ∀ N : ℕ, 0<N →
      {z∈Metric.sphere (1:ℂ) r | z∉jacobiOuterDomain ∨ jacobiRightCoordinate N z∉rhDomain}.Finite := by
  obtain ⟨δ,hδ,hδHalf,hFin⟩ := exists_jacobiLeftCircle_finite_exceptional_points
  refine ⟨δ,hδ,hδHalf,fun r hr hrδ N hN => ?_⟩
  apply ((hFin r hr hrδ N hN).image (fun w : ℂ => 1-w)).subset
  intro z hz
  refine ⟨1-z,⟨?_,?_⟩,by ring⟩
  · simpa only [Metric.mem_sphere,dist_eq_norm,sub_zero,norm_sub_rev] using hz.1
  · simpa only [jacobiOuterDomain_reflect_iff,←jacobiRightCoordinate_reflect] using hz.2

/-- Almost every angle is on the physical off-cut/off-ray domain of the
actual right parametrix; the exceptional set does not depend on time. -/
theorem exists_jacobiRightCircle_ae_offCut_and_rays :
    ∃ δ>(0:ℝ), ∀ r, 0<r → r<δ → ∀ N : ℕ, 0<N →
      ∀ᵐ t : AddCircle T ∂AddCircle.haarAddCircle,
        jacobiRightCirclePoint r t∈jacobiOuterDomain ∧
          jacobiRightCoordinate N (jacobiRightCirclePoint r t)∈rhDomain := by
  obtain ⟨δ,hδ,_,hFin⟩ := exists_jacobiRightCircle_finite_exceptional_points
  refine ⟨δ,hδ,fun r hr hrδ N hN => ?_⟩
  let μ := @AddCircle.haarAddCircle T _
  have : NullSingletonClass μ := by
    constructor
    intro t
    have hv : (volume : Measure (AddCircle T)) {t}=0 := by
      rw [←Metric.closedBall_zero]
      simp only [AddCircle.volume_closedBall,mul_zero,min_eq_right (Fact.out : 0<T).le,ENNReal.ofReal_zero]
    rw [AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply,smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (ENNReal.ofReal_pos.mpr (Fact.out : 0<T)).ne'
  have hInj : Function.Injective (jacobiRightCirclePoint (T := T) r) := by
    intro t u htu
    apply circleRadialPoint_injective (Fact.out : 0<T).ne' hr.ne'
    exact add_left_cancel htu
  have hFinite := (hFin r hr hrδ N hN).preimage hInj.injOn
  rw [ae_iff]
  apply (hFinite.subset ?_).measure_zero μ
  intro t ht
  refine ⟨?_,not_and_or.mp ht⟩
  simp only [Metric.mem_sphere,dist_eq_norm,norm_jacobiRightCirclePoint_sub_one,abs_of_pos hr]

/-- The angular regular charts for the right-circle quotient. -/
def jacobiRightCircleRegular (r : ℝ) (N : ℕ) : Set (AddCircle T) :=
  {t | jacobiRightCirclePoint r t∈jacobiOuterDomain ∧
    jacobiRightCoordinate N (jacobiRightCirclePoint r t)∈rhDomain}

/-- Static physical right-circle defect, zero-filled at the finitely many
cut and model-ray intersections. -/
def jacobiRightCircleDefect (r : ℝ) (N : ℕ) (a b : ℝ) (t : AddCircle T) : RHMatrix := by
  classical
  exact if t∈jacobiRightCircleRegular r N then
    jacobiRightLocalParametrix a b N (jacobiRightCirclePoint r t) *
      (jacobiOuterParametrix a b (jacobiRightCirclePoint r t))⁻¹-1
  else 0

private theorem rightCircle_exists_LInf_of_bound {f : AddCircle T → RHMatrix} {K : ℝ}
    (hK : 0≤K) (hMeas : Measurable f) (hBound : ∀ t, ‖f t‖≤K) :
    ∃ Δ : MatrixCircleLInf (Fin 2) T, ‖Δ‖≤K ∧ ∀ i j,
      (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle] (fun t => f t i j) := by
  let μ := @AddCircle.haarAddCircle T _
  let F (i j : Fin 2) (t : AddCircle T) := f t i j
  have hMem (i j : Fin 2) : MemLp (F i j) ∞ μ := by
    have hE : Continuous (fun A : RHMatrix => A i j) := by fun_prop
    exact MemLp.of_bound (hE.measurable.comp hMeas).aestronglyMeasurable K
      (ae_of_all _ fun t => (norm_rhEntry_le _ _ _).trans (hBound t))
  let Δ : MatrixCircleLInf (Fin 2) T := fun i j => (hMem i j).toLp (F i j)
  refine ⟨Δ,?_,fun i j => (hMem i j).coeFn_toLp⟩
  apply norm_matrixCircleLInf_le_of_ae_bound hK
  intro i j
  filter_upwards [(hMem i j).coeFn_toLp] with t ht
  rw [show Δ i j t=F i j t from ht]
  exact (norm_rhEntry_le _ _ _).trans (hBound t)

private theorem rightCircle_isOpen_outerDomain : IsOpen jacobiOuterDomain :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re))

/-- The actual static right-circle defect defines a uniformly O(1/N)
matrix L∞ symbol. Its representative equals the physical quotient almost
everywhere, and every positive real-time norm derivative is exactly zero.
All real a and all Bessel orders b>-1 are included. -/
theorem exists_jacobiRightCircleDefectLInf_jets (a : ℝ) {b : ℝ} (hb : -1<b) :
    ∃ η>(0:ℝ), η≤1/2 ∧ ∀ r : ℝ, 0<r → r<η →
      ∃ N₀ : ℕ, 0<N₀ ∧ ∃ B>(0:ℝ), ∃ D : ℕ → ℝ → MatrixCircleLInf (Fin 2) T,
        (∀ N : ℕ, ContDiff ℝ ∞ (D N)) ∧
        (∀ N≥N₀, ∀ x : ℝ, ∀ i j,
          (D N x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
            (fun t => (jacobiRightLocalParametrix a b N (jacobiRightCirclePoint r t) *
              (jacobiOuterParametrix a b (jacobiRightCirclePoint r t))⁻¹-1) i j)) ∧
        (∀ N≥N₀, ∀ x : ℝ, ‖D N x‖≤B/(N:ℝ)) ∧
        (∀ N : ℕ, ∀ k : ℕ, 0<k → ∀ x : ℝ, iteratedDeriv k (D N) x=0) := by
  classical
  obtain ⟨δM,hδM,hδHalf,hMatch⟩ := exists_jacobiRightLocal_circle_matching a hb
  obtain ⟨δC,hδC,hCoordinate⟩ := Metric.eventually_nhds_iff.mp
    analyticAt_jacobiConformalPhaseRight.eventually_analyticAt
  obtain ⟨δA,hδA,hAnalytic⟩ := Metric.eventually_nhds_iff.mp
    (eventually_analyticAt_jacobiRightLocal a hb)
  obtain ⟨δE,hδE,hAE⟩ := exists_jacobiRightCircle_ae_offCut_and_rays (T := T)
  let η := min δM (min δC (min δA δE))
  have hη : 0<η := lt_min hδM (lt_min hδC (lt_min hδA hδE))
  refine ⟨η,hη,(min_le_left _ _).trans hδHalf,fun r hr hrη => ?_⟩
  have hrM : r<δM := hrη.trans_le (min_le_left _ _)
  have hrC : r<δC := hrη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrA : r<δA := hrη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrE : r<δE := hrη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨N₁,B,hB,hMatch⟩ := hMatch r hr hrM.le
  let N₀ := max 1 N₁
  have hN₀ : 0<N₀ := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hNorm (t : AddCircle T) : ‖jacobiRightCirclePoint r t-1‖=r := by
    rw [norm_jacobiRightCirclePoint_sub_one,abs_of_pos hr]
  have hCoord (N : ℕ) (t : AddCircle T) :
      AnalyticAt ℂ (jacobiRightCoordinate N) (jacobiRightCirclePoint r t) :=
    analyticAt_const.mul (hCoordinate (by rw [dist_eq_norm,hNorm]; exact hrC))
  have hRe (t : AddCircle T) : 0<(jacobiRightCirclePoint r t).re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (jacobiRightCirclePoint r t-1))).1
    simp only [Complex.sub_re,Complex.one_re,hNorm] at h
    linarith [hrM.trans_le hδHalf]
  have hSide (t : AddCircle T) (ht : jacobiRightCirclePoint r t∈jacobiOuterDomain) :
      (jacobiRightCirclePoint r t).im≠0 ∨ 1<(jacobiRightCirclePoint r t).re := by
    rcases ht with h | h | h
    · exact Or.inl h
    · exact False.elim (by linarith [hRe t])
    · exact Or.inr h
  have hPositive (N : ℕ) (hN : N₀≤N) : 0<N := hN₀.trans_le hN
  have hMeas (N : ℕ) (hN : N₀≤N) : Measurable (jacobiRightCircleDefect (T := T) r N a b) := by
    let G := jacobiRightCircleRegular (T := T) r N
    let Z := jacobiRightCirclePoint (T := T) r
    have hZ : Continuous Z := continuous_jacobiRightCirclePoint r
    have hG : IsOpen G := by
      have hCN : Continuous (jacobiRightCoordinate N ∘ Z) :=
        continuous_iff_continuousAt.mpr fun t => (hCoord N t).continuousAt.comp hZ.continuousAt
      exact (rightCircle_isOpen_outerDomain.preimage hZ).inter (isOpen_rhDomain.preimage hCN)
    let F (z : ℂ) := jacobiRightLocalParametrix a b N z * (jacobiOuterParametrix a b z).adjugate-1
    have hF : ContinuousOn (F ∘ Z) G := by
      intro t ht
      have hP := (hAnalytic (by rw [dist_eq_norm,hNorm]; exact hrA) N (hPositive N hN)
        (hSide t ht.1) ht.2).continuousAt
      have hO := (analyticAt_jacobiOuterParametrix a b ht.1).continuousAt
      have hc : ContinuousAt F (Z t) := (hP.mul
        (continuous_id.matrix_adjugate.continuousAt.comp hO)).sub continuousAt_const
      exact (hc.comp hZ.continuousAt).continuousWithinAt
    convert hF.measurable_piecewise (g := fun _ => (0:RHMatrix)) continuousOn_const hG.measurableSet using 1
    funext t
    by_cases ht : t∈G
    · have hDet := det_jacobiOuterParametrix a b ht.1
      simp only [Set.piecewise,ite_eq_left ht,Function.comp_apply]
      simp [jacobiRightCircleDefect,show t∈jacobiRightCircleRegular r N from ht,F,Z,Matrix.inv_def,hDet]
    · simp only [Set.piecewise,ite_eq_right ht,Function.comp_apply]
      simp [jacobiRightCircleDefect,show t∉jacobiRightCircleRegular r N from ht]
  have hBound (N : ℕ) (hN : N₀≤N) (t : AddCircle T) :
      ‖jacobiRightCircleDefect r N a b t‖≤B/(N:ℝ) := by
    by_cases ht : t∈jacobiRightCircleRegular r N
    · simp only [jacobiRightCircleDefect,ite_eq_left ht]
      exact hMatch N ((le_max_right _ _).trans hN) _ ht.1 (hNorm t) ht.2
    · simp only [jacobiRightCircleDefect,ite_eq_right ht,norm_zero]
      exact div_nonneg hB.le (Nat.cast_nonneg N)
  have hLift (N : ℕ) (hN : N₀≤N) :
      ∃ Δ : MatrixCircleLInf (Fin 2) T, ‖Δ‖≤B/(N:ℝ) ∧ ∀ i j,
        (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          (fun t => jacobiRightCircleDefect r N a b t i j) :=
    rightCircle_exists_LInf_of_bound (div_nonneg hB.le (Nat.cast_nonneg N)) (hMeas N hN) (hBound N hN)
  let D (N : ℕ) (_x : ℝ) : MatrixCircleLInf (Fin 2) T :=
    if hN : N₀≤N then Classical.choose (hLift N hN) else 0
  have hD (N : ℕ) (hN : N₀≤N) (x : ℝ) :
      ‖D N x‖≤B/(N:ℝ) ∧ ∀ i j,
        (D N x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
          (fun t => jacobiRightCircleDefect r N a b t i j) := by
    simpa only [D,dite_eq_left hN] using Classical.choose_spec (hLift N hN)
  refine ⟨N₀,hN₀,B,hB,D,fun N => contDiff_const,?_,fun N hN x => (hD N hN x).1,?_⟩
  · intro N hN x i j
    filter_upwards [(hD N hN x).2 i j,hAE r hr hrE N (hPositive N hN)] with t ht hRegular
    rw [ht]
    simp only [jacobiRightCircleDefect,ite_eq_left (show t∈jacobiRightCircleRegular r N from hRegular)]
  · intro N k hk x
    simp only [D,iteratedDeriv_const,ite_eq_right hk.ne']

end PainleveOrthogonalSymplectic
