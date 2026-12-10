import PainleveOrthogonalSymplectic.JacobiMatchingRayGerms
import PainleveOrthogonalSymplectic.JacobiPhysicalCircleValues
import PainleveOrthogonalSymplectic.RHOriginJump
import PainleveOrthogonalSymplectic.JacobiLeftLensSectorGeometry
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Actual one-sided angular germs at nonreal matching-circle ray intersections. -/
open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
attribute [local instance] Classical.propDecidable
namespace PainleveOrthogonalSymplectic
open private rotated_rhRay_im from PainleveOrthogonalSymplectic.RHOriginJump
open private jacobiLocalCoordinate_arg_eq_phase jacobiLocalCoordinate_eq_real_mul circleMap_zero_im_eq
  circleMap_arg_eq_of_mem_sphere arg_mem_upper_arc arg_mem_lower_arc
  from PainleveOrthogonalSymplectic.JacobiLeftLensSectorGeometry
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- An increasing model argument selects the inward ray's plus side on
smaller angular parameters, and its minus side on larger ones. -/
theorem tendsto_rhSide_of_strictMono_arg {f : ℝ → ℂ} {A B θ : ℝ} {j : Fin 3}
    (hf : ContinuousAt f θ) (hMono : StrictMonoOn (fun s => (f s).arg) (Ioo A B))
    (hθ : θ∈Ioo A B) (hRay : f θ∈rhRay j) (hSlit : f θ∈Complex.slitPlane) (side : Bool) :
    Tendsto f (𝓝[if side then Iio θ else Ioi θ] θ) (𝓝[rhSide j (f θ) side] (f θ)) := by
  obtain ⟨U,hU,hθU,hDomain⟩ := rhRay_local_line hRay
  have hArg := rhRay_arg hRay
  have hNorm : f θ≠0 := by
    obtain ⟨s,hs,he⟩ := hRay
    rw [he]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Complex.exp_ne_zero _)
  have hNear : ∀ᶠ s in 𝓝 θ, (f s).arg∈Ioo (rhRayAngle j-Real.pi) (rhRayAngle j+Real.pi) :=
    ((Complex.continuousAt_arg hSlit).tendsto.comp hf.tendsto).eventually
      (by rw [hArg]; exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hT := hf.tendsto.mono_left (show 𝓝[if side then Iio θ else Ioi θ] θ≤𝓝 θ from nhdsWithin_le_nhds)
  refine tendsto_nhdsWithin_iff.mpr ⟨hT,?_⟩
  filter_upwards [hT.eventually (hU.mem_nhds hθU),hT.eventually (isOpen_ne.mem_nhds hNorm),
    hNear.filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ s : ℝ in 𝓝 θ, s∈Ioo A B from isOpen_Ioo.mem_nhds hθ).filter_mono nhdsWithin_le_nhds,
    hT.eventually (eventually_rhSide_iff_arg_inequality hRay hSlit side),self_mem_nhdsWithin]
    with s hsU hs0 hsNear hsInt hsIff hsSide
  have hAng : if side then (f s).arg<rhRayAngle j else rhRayAngle j<(f s).arg := by
    rw [← hArg]
    cases side
    · exact hMono hθ hsInt hsSide
    · exact hMono hsInt hθ hsSide
  have hRot : (star (rhRayDir j)*(f s-f θ)).im = ‖f s‖*Real.sin ((f s).arg-rhRayAngle j) := by
    rw [mul_sub,Complex.sub_im,rotated_rhRay_im,rhRay_im_eq_zero hRay,sub_zero]
  have hSin : Real.sin ((f s).arg-rhRayAngle j)≠0 := by
    cases side
    · exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hAng) (by linarith [hsNear.2])).ne'
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hAng) (by linarith [hsNear.1])).ne
  have hLine : ((f s-f θ)/rhRayDir j).im≠0 := by
    rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right (rhRayDir_mul_star j),mul_comm,hRot]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hs0) hSin
  exact hsIff.mpr ⟨hDomain _ hsU hLine,hAng⟩

private theorem model_sector_flags_on_side {c : ℂ → ℂ} {p : ℂ} {j : Fin 3}
    (hc : ContinuousAt c p) (hRay : c p∈rhRay j) (hj : j=0 ∨ j=2) (side : Bool) :
    ∀ᶠ z in 𝓝[c ⁻¹' rhSide j (c p) side] p,
      decide (c z∈rhDomain ∧ (c z).arg< -2*Real.pi/3) = (if j=2 then side else false) ∧
      decide (c z∈rhDomain ∧ 2*Real.pi/3<(c z).arg) = (if j=0 then !side else false) := by
  have hSlit : c p∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff_arg.mpr
    have h0 : c p≠0 := by
      obtain ⟨s,hs,he⟩ := hRay
      rw [he]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Complex.exp_ne_zero _)
    refine ⟨?_,h0⟩
    rw [rhRay_arg hRay]
    rcases hj with rfl|rfl <;> simp [rhRayAngle] <;> linarith [Real.pi_pos]
  have hT : Tendsto c (𝓝[c ⁻¹' rhSide j (c p) side] p) (𝓝[rhSide j (c p) side] (c p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  have hArg := (Complex.continuousAt_arg hSlit).tendsto.comp hc.tendsto
  have hAng : ∀ᶠ z in 𝓝[c ⁻¹' rhSide j (c p) side] p,
      c z∈rhDomain ∧ (if side then (c z).arg<rhRayAngle j else rhRayAngle j<(c z).arg) := by
    filter_upwards [hc.tendsto.eventually (eventually_rhSide_iff_arg_inequality hRay hSlit side)
      |>.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hIff hz
    exact hIff.mp hz
  rcases hj with rfl|rfl
  · have hNear : ∀ᶠ z in 𝓝 p, -2*Real.pi/3<(c z).arg :=
      hArg.eventually (Ioi_mem_nhds (by rw [rhRay_arg hRay]; simp [rhRayAngle]; linarith [Real.pi_pos]))
    filter_upwards [hAng,hNear.filter_mono nhdsWithin_le_nhds] with z hz hNear
    cases side <;> simp [rhRayAngle] at hz ⊢ <;>
      simp [hz.1,hz.2] <;> (try constructor) <;> linarith
  · have hNear : ∀ᶠ z in 𝓝 p, (c z).arg<2*Real.pi/3 :=
      hArg.eventually (Iio_mem_nhds (by rw [rhRay_arg hRay]; simp [rhRayAngle]; linarith [Real.pi_pos]))
    filter_upwards [hAng,hNear.filter_mono nhdsWithin_le_nhds] with z hz hNear
    cases side <;> simp [rhRayAngle] at hz ⊢ <;>
      simp [hz.1,hz.2] <;> (try constructor) <;> linarith

/-- The local model coordinate corresponding to either matching circle. -/
def jacobiMatchingCircleCoordinate (N : ℕ) (q : Fin 2) (z : ℂ) : ℂ :=
  if q=0 then jacobiLocalCoordinate N z else jacobiRightCoordinate N z

@[simp] theorem jacobiMatchingCircleCoordinate_zero (N : ℕ) :
    jacobiMatchingCircleCoordinate N 0=jacobiLocalCoordinate N := by
  funext z
  simp [jacobiMatchingCircleCoordinate]

@[simp] theorem jacobiMatchingCircleCoordinate_one (N : ℕ) :
    jacobiMatchingCircleCoordinate N 1=jacobiRightCoordinate N := by
  funext z
  simp [jacobiMatchingCircleCoordinate]

private theorem circleMap_shift_pi (r θ : ℝ) :
    circleMap 0 r (θ+Real.pi) = -circleMap 0 r θ ∧
      circleMap 0 r (θ-Real.pi) = -circleMap 0 r θ := by
  constructor
  · simp only [circleMap,zero_add,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
    ring
  · simp only [circleMap,zero_add,Complex.ofReal_sub,sub_mul,Complex.exp_sub,Complex.exp_pi_mul_I,
      div_neg,div_one]
    ring

/-- On either nonreal angular semicircle, both physical matching coordinates
have strictly increasing model argument, uniformly over all positive ranks. -/
theorem exists_jacobiMatchingCircle_arg_strictMono :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ {N : ℕ}, 0<N → ∀ q : Fin 2,
      StrictMonoOn (fun θ : ℝ => (jacobiMatchingCircleCoordinate N q
        (JacobiExteriorContour.center q+circleMap 0 r θ)).arg) (Ioo 0 Real.pi) ∧
      StrictMonoOn (fun θ : ℝ => (jacobiMatchingCircleCoordinate N q
        (JacobiExteriorContour.center q+circleMap 0 r θ)).arg) (Ioo (-Real.pi) 0) := by
  obtain ⟨δ,hδ,hMono⟩ := exists_jacobiLeftCircle_arg_strictMono
  refine ⟨δ,hδ,fun r hr N hN q => ?_⟩
  obtain ⟨hUp,hLow⟩ := hMono r hr
  fin_cases q
  · simpa [jacobiMatchingCircleCoordinate,JacobiExteriorContour.center,
      jacobiLocalCoordinate_arg_eq_phase hN] using And.intro hUp hLow
  · constructor
    · intro t ht s hs hts
      have ht' : t-Real.pi∈Ioo (-Real.pi) 0 := by constructor <;> linarith [ht.1,ht.2]
      have hs' : s-Real.pi∈Ioo (-Real.pi) 0 := by constructor <;> linarith [hs.1,hs.2]
      have h := hLow ht' hs' (sub_lt_sub_right hts Real.pi)
      have he (v : ℝ) : jacobiMatchingCircleCoordinate N 1
          (JacobiExteriorContour.center 1+circleMap 0 r v)=
          jacobiLocalCoordinate N (circleMap 0 r (v-Real.pi)) := by
        simp only [jacobiMatchingCircleCoordinate,show (1:Fin 2)≠0 by decide,ite_false,
          JacobiExteriorContour.center_one,jacobiRightCoordinate_reflect,(circleMap_shift_pi r v).2]
        congr 1
        ring
      change (jacobiMatchingCircleCoordinate N 1 (JacobiExteriorContour.center 1+circleMap 0 r t)).arg<
        (jacobiMatchingCircleCoordinate N 1 (JacobiExteriorContour.center 1+circleMap 0 r s)).arg
      rw [he t,he s,jacobiLocalCoordinate_arg_eq_phase hN,jacobiLocalCoordinate_arg_eq_phase hN]
      exact h
    · intro t ht s hs hts
      have ht' : t+Real.pi∈Ioo (0:ℝ) Real.pi := by constructor <;> linarith [ht.1,ht.2]
      have hs' : s+Real.pi∈Ioo (0:ℝ) Real.pi := by constructor <;> linarith [hs.1,hs.2]
      have h := hUp ht' hs' (by linarith)
      have he (v : ℝ) : jacobiMatchingCircleCoordinate N 1
          (JacobiExteriorContour.center 1+circleMap 0 r v)=
          jacobiLocalCoordinate N (circleMap 0 r (v+Real.pi)) := by
        simp only [jacobiMatchingCircleCoordinate,show (1:Fin 2)≠0 by decide,ite_false,
          JacobiExteriorContour.center_one,jacobiRightCoordinate_reflect,(circleMap_shift_pi r v).1]
        congr 1
        ring
      change (jacobiMatchingCircleCoordinate N 1 (JacobiExteriorContour.center 1+circleMap 0 r t)).arg<
        (jacobiMatchingCircleCoordinate N 1 (JacobiExteriorContour.center 1+circleMap 0 r s)).arg
      rw [he t,he s,jacobiLocalCoordinate_arg_eq_phase hN,jacobiLocalCoordinate_arg_eq_phase hN]
      exact h

private theorem exists_small_matching_coordinate_data :
    ∃ δ>(0:ℝ), ∀ {N : ℕ}, 0<N → ∀ q : Fin 2, ∀ p : ℂ,
      dist p (JacobiExteriorContour.center q)<δ → p.im≠0 →
      ContinuousAt (jacobiMatchingCircleCoordinate N q) p ∧
      (jacobiMatchingCircleCoordinate N q p).im≠0 ∧
      ∀ᶠ z in 𝓝 p, jacobiMatchingCircleCoordinate N q z∈rhDomain →
        jacobiMatchingCircleUpperFlag N q z = (if q=0 then
          decide ((jacobiMatchingCircleCoordinate N q z).arg< -2*Real.pi/3)
          else decide (2*Real.pi/3<(jacobiMatchingCircleCoordinate N q z).arg)) ∧
        jacobiMatchingCircleLowerFlag N q z = (if q=0 then
          decide (2*Real.pi/3<(jacobiMatchingCircleCoordinate N q z).arg)
          else decide ((jacobiMatchingCircleCoordinate N q z).arg< -2*Real.pi/3)) := by
  obtain ⟨dL,hdL,hLeft⟩ := exists_ball_jacobiLocalCoordinate_side_reversal (N := 1) (by decide)
  have hAL := analyticAt_jacobiConformalPhase.eventually_analyticAt
  have hAR := analyticAt_jacobiConformalPhaseRight.eventually_analyticAt
  have hL : ∀ᶠ p in 𝓝 (0:ℂ), AnalyticAt ℂ jacobiConformalPhase p ∧
      (0<p.im → (jacobiLocalCoordinate 1 p).im<0) ∧
      (p.im<0 → 0<(jacobiLocalCoordinate 1 p).im) := by
    filter_upwards [hAL,Metric.ball_mem_nhds (0:ℂ) hdL] with p hp hpB
    exact ⟨hp,hLeft p hpB⟩
  have hR : ∀ᶠ p in 𝓝 (1:ℂ), AnalyticAt ℂ jacobiConformalPhaseRight p ∧
      (∀ N : ℕ, 0<N → (0<p.im → 0<(jacobiRightCoordinate N p).im) ∧
        (p.im<0 → (jacobiRightCoordinate N p).im<0)) ∧
      ∀ᶠ z in 𝓝 p, ∀ N : ℕ, 0<N → z.im≠0 →
        (z∈jacobiRightUpperModelSector N ↔ 2*Real.pi/3<(jacobiRightCoordinate N z).arg) ∧
        (z∈jacobiRightLowerModelSector N ↔ (jacobiRightCoordinate N z).arg< -2*Real.pi/3) := by
    filter_upwards [hAR,eventually_jacobiRightCoordinate_sides,
      eventually_jacobiRightModelSector_physical.eventually_nhds] with p hp hs hPhys
    exact ⟨hp,hs,hPhys⟩
  obtain ⟨d₀,hd₀,h₀⟩ := Metric.eventually_nhds_iff.mp hL
  obtain ⟨d₁,hd₁,h₁⟩ := Metric.eventually_nhds_iff.mp hR
  refine ⟨min d₀ d₁,lt_min hd₀ hd₁,fun {N} hN q p hp hIm => ?_⟩
  fin_cases q
  · have hp₀ : dist p (0:ℂ)<d₀ := by
      simpa [JacobiExteriorContour.center] using hp.trans_le (min_le_left d₀ d₁)
    obtain ⟨hA,hPos,hNeg⟩ := h₀ hp₀
    have hCoord : ContinuousAt (jacobiMatchingCircleCoordinate N 0) p := by
      change ContinuousAt (fun z => (N:ℂ)^2*jacobiConformalPhase z) p
      exact continuousAt_const.mul hA.continuousAt
    refine ⟨hCoord,?_,?_⟩
    · change (jacobiLocalCoordinate N p).im≠0
      rw [jacobiLocalCoordinate_eq_real_mul N p,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero]
      apply mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne'))
      rcases lt_or_gt_of_ne hIm with hNeg'|hPos'
      · exact (hNeg hNeg').ne'
      · exact (hPos hPos').ne
    · apply Filter.Eventually.of_forall
      intro z hz
      change jacobiLocalCoordinate N z∈rhDomain at hz
      simp [jacobiMatchingCircleUpperFlag,jacobiMatchingCircleLowerFlag,jacobiLeftLensUpperSector,
        jacobiLeftLensLowerSector,jacobiMatchingCircleCoordinate,hz]
  · have hp₁ : dist p (1:ℂ)<d₁ := by
      simpa [JacobiExteriorContour.center] using hp.trans_le (min_le_right d₀ d₁)
    obtain ⟨hA,hSides,hPhys⟩ := h₁ hp₁
    have hCoord : ContinuousAt (jacobiMatchingCircleCoordinate N 1) p := by
      change ContinuousAt (fun z => (N:ℂ)^2*jacobiConformalPhaseRight z) p
      exact continuousAt_const.mul hA.continuousAt
    refine ⟨hCoord,?_,?_⟩
    · change (jacobiRightCoordinate N p).im≠0
      rcases lt_or_gt_of_ne hIm with hNeg|hPos
      · exact ((hSides N hN).2 hNeg).ne
      · exact ((hSides N hN).1 hPos).ne'
    · filter_upwards [hPhys,(isOpen_ne.preimage continuous_im).mem_nhds hIm] with z hz hzi _
      have hUpper := (hz N hN hzi).1
      have hLower := (hz N hN hzi).2
      simp [jacobiMatchingCircleUpperFlag,jacobiMatchingCircleLowerFlag,jacobiMatchingCircleCoordinate,
        hUpper,hLower]

private theorem actual_flags_on_side {N : ℕ} {q : Fin 2} {p : ℂ} {j : Fin 3}
    (hc : ContinuousAt (jacobiMatchingCircleCoordinate N q) p)
    (hRay : jacobiMatchingCircleCoordinate N q p∈rhRay j) (hj : j=0 ∨ j=2)
    (hFlags : ∀ᶠ z in 𝓝 p, jacobiMatchingCircleCoordinate N q z∈rhDomain →
      jacobiMatchingCircleUpperFlag N q z = (if q=0 then
        decide ((jacobiMatchingCircleCoordinate N q z).arg< -2*Real.pi/3)
        else decide (2*Real.pi/3<(jacobiMatchingCircleCoordinate N q z).arg)) ∧
      jacobiMatchingCircleLowerFlag N q z = (if q=0 then
        decide (2*Real.pi/3<(jacobiMatchingCircleCoordinate N q z).arg)
        else decide ((jacobiMatchingCircleCoordinate N q z).arg< -2*Real.pi/3))) (side : Bool) :
    ∀ᶠ z in 𝓝[(jacobiMatchingCircleCoordinate N q) ⁻¹'
      rhSide j (jacobiMatchingCircleCoordinate N q p) side] p,
      jacobiMatchingCircleUpperFlag N q z = (if q=0 then (if j=2 then side else false)
        else (if j=0 then !side else false)) ∧
      jacobiMatchingCircleLowerFlag N q z = (if q=0 then (if j=0 then !side else false)
        else (if j=2 then side else false)) := by
  filter_upwards [model_sector_flags_on_side hc hRay hj side,
    hFlags.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hm hf hz
  have hf' := hf hz.1
  simp only [hz.1,true_and] at hm
  fin_cases q <;> simpa only [ite_true,show (1:Fin 2)≠0 by decide,ite_false] using
    (by first | exact ⟨hf'.1.trans hm.1,hf'.2.trans hm.2⟩
              | exact ⟨hf'.1.trans hm.2,hf'.2.trans hm.1⟩)

/-- The actual density, with its actual sector-selected opening flags, has
analytic germs on both full model sides at every nonreal ray intersection. -/
theorem exists_jacobiMatchingCircleDensity_side_germs {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ {t x : ℝ} (ht : 0≤t) (n : ℕ)
      (Ψ : ℂ → RHMatrix) (C : RHMatrix), ModelRH a x Ψ C →
      ∀ (q : Fin 2) (p : ℂ) (j : Fin 3), ‖p-JacobiExteriorContour.center q‖=r → p.im≠0 →
        jacobiMatchingCircleCoordinate (n+1) q p∈rhRay j →
        ContinuousAt (jacobiMatchingCircleCoordinate (n+1) q) p ∧
        (jacobiMatchingCircleCoordinate (n+1) q p).im≠0 ∧
        ∀ side : Bool, ∃ H : ℂ → RHMatrix, AnalyticAt ℂ H p ∧
          H =ᶠ[𝓝[(jacobiMatchingCircleCoordinate (n+1) q) ⁻¹'
            rhSide j (jacobiMatchingCircleCoordinate (n+1) q p) side] p]
            jacobiMatchingCircleDensity ha hb ht n Ψ q := by
  obtain ⟨dL,hdL,hL⟩ := exists_jacobiLeftCircleDensity_germs_at_model_ray ha hb
  obtain ⟨dR,hdR,hR⟩ := exists_jacobiRightCircleDensity_germs_at_model_ray ha hb
  obtain ⟨dD,hdD,hData⟩ := exists_small_matching_coordinate_data
  let δ := min dL (min dR dD)
  refine ⟨δ,by dsimp [δ]; positivity,?_⟩
  intro r hr t x ht n Ψ C hModel q p j hp hIm hRay
  have hr' : r<dL ∧ r<dR ∧ r<dD := by simpa only [δ,lt_min_iff] using hr.2
  have hpD : dist p (JacobiExteriorContour.center q)<dD := by rw [dist_eq_norm,hp]; exact hr'.2.2
  obtain ⟨hc,hi,hFlags⟩ := hData (Nat.succ_pos n) q p hpD hIm
  have hj : j=0 ∨ j=2 := by
    fin_cases j
    · exact Or.inl rfl
    · exfalso
      apply hi
      obtain ⟨s,hs,he⟩ := hRay
      rw [he]
      change ((s:ℂ)*rhRayDir 1).im=0
      rw [rhRayDir_middle]
      simp
    · exact Or.inr rfl
  refine ⟨hc,hi,fun side => ?_⟩
  let u := if q=0 then (if j=2 then side else false) else (if j=0 then !side else false)
  let l := if q=0 then (if j=0 then !side else false) else (if j=2 then side else false)
  have hFlag := actual_flags_on_side hc hRay hj hFlags side
  have hFixed : ∃ H : ℂ → RHMatrix, AnalyticAt ℂ H p ∧
      H =ᶠ[𝓝[(jacobiMatchingCircleCoordinate (n+1) q) ⁻¹'
        rhSide j (jacobiMatchingCircleCoordinate (n+1) q p) side] p]
        jacobiPhysicalCircleDensity ha hb ht n u l (jacobiMatchingCircleLocal a b (n+1) Ψ q) := by
    fin_cases q
    · have hpL : ‖p‖=r := by simpa [JacobiExteriorContour.center] using hp
      have hRayL : jacobiLocalCoordinate (n+1) p∈rhRay j := by
        simpa [jacobiMatchingCircleCoordinate] using hRay
      simpa [jacobiMatchingCircleLocal] using
        hL r ⟨hr.1,hr'.1⟩ ht n Ψ C hModel hpL hIm hRayL u l side
    · have hpR : ‖p-1‖=r := by simpa [JacobiExteriorContour.center] using hp
      have hRayR : jacobiRightCoordinate (n+1) p∈rhRay j := by
        simpa [jacobiMatchingCircleCoordinate] using hRay
      simpa [jacobiMatchingCircleLocal] using
        hR r ⟨hr.1,hr'.2.1⟩ ht n hpR hIm hRayR u l side
  obtain ⟨H,hH,hEq⟩ := hFixed
  refine ⟨H,hH,?_⟩
  filter_upwards [hEq,hFlag] with z hz hFlag
  rw [hz]
  unfold jacobiMatchingCircleDensity
  rw [hFlag.1,hFlag.2]

/-- At every nonreal angular model-ray crossing, the actual matching-circle
density equals analytic matrix germs on two genuine angular intervals.
The germs use coordinates relative to the matching circle's center. -/
theorem exists_jacobiMatchingCircleDensity_angular_germs {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ {t x : ℝ} (ht : 0≤t) (n : ℕ)
      (Ψ : ℂ → RHMatrix) (C : RHMatrix), ModelRH a x Ψ C →
      ∀ (q : Fin 2) (θ : ℝ), θ∈Ioo (0:ℝ) Real.pi ∨ θ∈Ioo (-Real.pi) 0 →
      ∀ j : Fin 3, jacobiMatchingCircleCoordinate (n+1) q
        (JacobiExteriorContour.center q+circleMap 0 r θ)∈rhRay j →
      ∃ e>(0:ℝ), ∃ H₁ H₂ : ℂ → RHMatrix,
        AnalyticAt ℂ H₁ (circleMap 0 r θ) ∧ AnalyticAt ℂ H₂ (circleMap 0 r θ) ∧
        (∀ s∈Ioo (θ-e) θ, jacobiMatchingCircleDensity ha hb ht n Ψ q
          (JacobiExteriorContour.center q+circleMap 0 r s)=H₁ (circleMap 0 r s)) ∧
        (∀ s∈Ioo θ (θ+e), jacobiMatchingCircleDensity ha hb ht n Ψ q
          (JacobiExteriorContour.center q+circleMap 0 r s)=H₂ (circleMap 0 r s)) := by
  obtain ⟨dG,hdG,hG⟩ := exists_jacobiMatchingCircleDensity_side_germs ha hb
  obtain ⟨dM,hdM,hM⟩ := exists_jacobiMatchingCircle_arg_strictMono
  refine ⟨min dG dM,lt_min hdG hdM,?_⟩
  intro r hr t x ht n Ψ C hModel q θ hθ j hRay
  let γ : ℝ → ℂ := fun s => JacobiExteriorContour.center q+circleMap 0 r s
  let p := γ θ
  have hp : ‖p-JacobiExteriorContour.center q‖=r := by
    simp only [p,γ,add_sub_cancel_left,norm_circleMap_zero,abs_of_pos hr.1]
  have hIm : p.im≠0 := by
    have hc : (JacobiExteriorContour.center q).im=0 := by fin_cases q <;> simp [JacobiExteriorContour.center]
    change (JacobiExteriorContour.center q+circleMap 0 r θ).im≠0
    rw [Complex.add_im,hc,zero_add,circleMap_zero_im_eq]
    apply mul_ne_zero hr.1.ne'
    rcases hθ with hθ|hθ
    · exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1).ne
  obtain ⟨hc,hi,hSide⟩ := hG r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ ht n Ψ C hModel q p j hp hIm hRay
  have hγ : Continuous γ := continuous_const.add (continuous_circleMap 0 r)
  have hPath : ContinuousAt (fun s => jacobiMatchingCircleCoordinate (n+1) q (γ s)) θ :=
    ContinuousAt.comp (f := γ) (x := θ) hc hγ.continuousAt
  have hSlit : jacobiMatchingCircleCoordinate (n+1) q p∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hi)
  obtain ⟨hUp,hLow⟩ := hM r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ (Nat.succ_pos n) q
  have hMap (side : Bool) : Tendsto γ (𝓝[if side then Iio θ else Ioi θ] θ)
      (𝓝[(jacobiMatchingCircleCoordinate (n+1) q) ⁻¹'
        rhSide j (jacobiMatchingCircleCoordinate (n+1) q p) side] p) := by
    have hCoord : Tendsto (fun s => jacobiMatchingCircleCoordinate (n+1) q (γ s))
        (𝓝[if side then Iio θ else Ioi θ] θ)
        (𝓝[rhSide j (jacobiMatchingCircleCoordinate (n+1) q p) side]
          (jacobiMatchingCircleCoordinate (n+1) q p)) := by
      rcases hθ with hθ|hθ
      · exact tendsto_rhSide_of_strictMono_arg hPath hUp hθ hRay hSlit side
      · exact tendsto_rhSide_of_strictMono_arg hPath hLow hθ hRay hSlit side
    exact tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hCoord.eventually self_mem_nhdsWithin⟩
  obtain ⟨H₁,hA₁,hEq₁⟩ := hSide true
  obtain ⟨H₂,hA₂,hEq₂⟩ := hSide false
  have hE₁ : ∀ᶠ s in 𝓝[<] θ, H₁ (γ s)=jacobiMatchingCircleDensity ha hb ht n Ψ q (γ s) :=
    (hMap true).eventually hEq₁
  have hE₂ : ∀ᶠ s in 𝓝[>] θ, H₂ (γ s)=jacobiMatchingCircleDensity ha hb ht n Ψ q (γ s) :=
    (hMap false).eventually hEq₂
  obtain ⟨e₁,he₁,h₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hE₁)
  obtain ⟨e₂,he₂,h₂⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hE₂)
  let e := min e₁ e₂
  refine ⟨e,lt_min he₁ he₂,fun w => H₁ (JacobiExteriorContour.center q+w),
    fun w => H₂ (JacobiExteriorContour.center q+w),?_,?_,?_,?_⟩
  · exact AnalyticAt.comp (f := fun w : ℂ => JacobiExteriorContour.center q+w)
      (x := circleMap 0 r θ) hA₁ (analyticAt_const.add analyticAt_id)
  · exact AnalyticAt.comp (f := fun w : ℂ => JacobiExteriorContour.center q+w)
      (x := circleMap 0 r θ) hA₂ (analyticAt_const.add analyticAt_id)
  · intro s hs
    apply (h₁ ?_ hs.2).symm
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hs.2)]
    have hm : e≤e₁ := min_le_left _ _
    linarith [hs.1]
  · intro s hs
    apply (h₂ ?_ hs.1).symm
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hs.1)]
    have hm : e≤e₂ := min_le_right _ _
    linarith [hs.2]

/-- Point-based scalar form of the actual nonreal angular germs, directly
matching the circle-vertex Cauchy growth interface. -/
theorem exists_jacobiMatchingCircleDensity_nonreal_ray_entry_germs {a b : ℝ}
    (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ {t x : ℝ} (ht : 0≤t) (n : ℕ)
      (Ψ : ℂ → RHMatrix) (C : RHMatrix), ModelRH a x Ψ C →
      ∀ (q : Fin 2) (p : ℂ) (j : Fin 3), ‖p-JacobiExteriorContour.center q‖=r → p.im≠0 →
        jacobiMatchingCircleCoordinate (n+1) q p∈rhRay j → ∀ i l : Fin 2,
        ∃ θ e : ℝ, ∃ H₁ H₂ : ℂ → ℂ,
          p-JacobiExteriorContour.center q=circleMap 0 r θ ∧ 0<e ∧
          AnalyticAt ℂ H₁ (p-JacobiExteriorContour.center q) ∧
          AnalyticAt ℂ H₂ (p-JacobiExteriorContour.center q) ∧
          (∀ s∈Ioo (θ-e) θ, jacobiMatchingCircleDensity ha hb ht n Ψ q
            (JacobiExteriorContour.center q+circleMap 0 r s) i l=H₁ (circleMap 0 r s)) ∧
          (∀ s∈Ioo θ (θ+e), jacobiMatchingCircleDensity ha hb ht n Ψ q
            (JacobiExteriorContour.center q+circleMap 0 r s) i l=H₂ (circleMap 0 r s)) := by
  obtain ⟨δ,hδ,hG⟩ := exists_jacobiMatchingCircleDensity_angular_germs ha hb
  refine ⟨δ,hδ,?_⟩
  intro r hr t x ht n Ψ C hModel q p j hp hIm hRay i l
  let z := p-JacobiExteriorContour.center q
  let θ := z.arg
  have hzI : z.im≠0 := by
    fin_cases q <;> simpa [z,JacobiExteriorContour.center] using hIm
  have hθ : θ∈Ioo (0:ℝ) Real.pi ∨ θ∈Ioo (-Real.pi) 0 := by
    rcases lt_or_gt_of_ne hzI with hNeg|hPos
    · exact Or.inr (arg_mem_lower_arc hNeg)
    · exact Or.inl (arg_mem_upper_arc hPos)
  have hzS : z∈Metric.sphere (0:ℂ) r := by
    simpa only [Metric.mem_sphere,dist_eq_norm,sub_zero,z] using hp
  have hPoint : circleMap 0 r θ=z := circleMap_arg_eq_of_mem_sphere hzS
  have hP : JacobiExteriorContour.center q+circleMap 0 r θ=p := by
    rw [hPoint]
    dsimp [z]
    ring
  have hRay' : jacobiMatchingCircleCoordinate (n+1) q
      (JacobiExteriorContour.center q+circleMap 0 r θ)∈rhRay j := by rw [hP]; exact hRay
  obtain ⟨e,he,H₁,H₂,hA₁,hA₂,hE₁,hE₂⟩ := hG r hr ht n Ψ C hModel q θ hθ j hRay'
  refine ⟨θ,e,fun w => H₁ w i l,fun w => H₂ w i l,hPoint.symm,he,?_,?_,?_,?_⟩
  · change AnalyticAt ℂ (fun w => H₁ w i l) z
    rw [← hPoint]
    exact ((rhEntryCLM i l).analyticAt _).comp hA₁
  · change AnalyticAt ℂ (fun w => H₂ w i l) z
    rw [← hPoint]
    exact ((rhEntryCLM i l).analyticAt _).comp hA₂
  · intro s hs
    exact congrFun (congrFun (hE₁ s hs) i) l
  · intro s hs
    exact congrFun (congrFun (hE₂ s hs) i) l

end PainleveOrthogonalSymplectic
