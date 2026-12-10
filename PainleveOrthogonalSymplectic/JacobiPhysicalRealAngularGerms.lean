import PainleveOrthogonalSymplectic.JacobiPhysicalRealCircleDensityGerms
import Mathlib.Tactic

/-! Scalar one-sided angular witnesses at every real intersection of the two
matching circles, in the exact interface used by Cauchy reconstruction. -/
open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
namespace PainleveOrthogonalSymplectic
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem JacobiRealAnalyticGerm.of_analyticAt {f : ℂ → RHMatrix} {z : ℂ}
    (hz : z.im=0) (hf : AnalyticAt ℂ f z) : JacobiRealAnalyticGerm f z.re := by
  have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hz.symm)
  obtain ⟨ε,hε,hA⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  refine ⟨ε,hε,f,?_,fun _ _ _ => rfl⟩
  intro w hw
  exact hA (by simpa only [Metric.mem_ball,he] using hw)

/-- A real point on a circle with real center is one of its two real
intersections. -/
theorem jacobiRealCircle_point_cases {c p : ℂ} {r : ℝ} (_hr : 0<r)
    (hc : c.im=0) (hp : p.im=0) (hNorm : ‖p-c‖=r) :
    p=c+(r:ℂ) ∨ p=c-(r:ℂ) := by
  have hi : (p-c).im=0 := by simp [hp,hc]
  have he : p-c=(((p-c).re:ℝ):ℂ) := Complex.ext rfl (by simpa using hi)
  have hn : ‖(((p-c).re:ℝ):ℂ)‖=r := by rw [←he]; exact hNorm
  have hAbs : |(p-c).re|=r := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hn
  rcases eq_or_eq_neg_of_abs_eq hAbs with h|h
  · left
    have hh : p-c=(r:ℂ) := by rw [he,h]
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
  · right
    have hh : p-c= -(r:ℂ) := by rw [he,h,Complex.ofReal_neg]
    have hh' := sub_eq_iff_eq_add.mp hh
    rw [hh']
    ring

/-- A real density germ supplies exactly the scalar angular witnesses
needed at a circle vertex. Punctured angles near zero or pi are nonreal,
so the germ's agreement off the real line suffices. -/
theorem JacobiRealAnalyticGerm.circle_entry_germs {f : ℂ → RHMatrix} {p c : ℂ} {r : ℝ}
    (hr : 0<r) (hc : c.im=0) (hp : p.im=0) (hNorm : ‖p-c‖=r)
    (hf : JacobiRealAnalyticGerm f p.re) (i j : Fin 2) :
    ∃ θ e : ℝ, ∃ H₁ H₂ : ℂ → ℂ,
      p-c=circleMap 0 r θ ∧ 0<e ∧
      AnalyticAt ℂ H₁ (p-c) ∧ AnalyticAt ℂ H₂ (p-c) ∧
      (∀ s∈Ioo (θ-e) θ, f (c+circleMap 0 r s) i j=H₁ (circleMap 0 r s)) ∧
      (∀ s∈Ioo θ (θ+e), f (c+circleMap 0 r s) i j=H₂ (circleMap 0 r s)) := by
  have hcast : (p.re:ℂ)=p := Complex.ext rfl (by simpa using hp.symm)
  obtain ⟨ε,hε,G,hGa,hGe⟩ := hf
  rw [hcast] at hGa hGe
  have hθ : ∃ θ : ℝ, (θ=0 ∨ θ=Real.pi) ∧ p-c=circleMap 0 r θ := by
    rcases jacobiRealCircle_point_cases hr hc hp hNorm with h|h
    · refine ⟨0,Or.inl rfl,?_⟩
      simp [h,circleMap]
    · refine ⟨Real.pi,Or.inr rfl,?_⟩
      simp [h,circleMap,Complex.exp_pi_mul_I]
  obtain ⟨θ,hθ,hPoint⟩ := hθ
  let γ : ℝ → ℂ := fun s => c+circleMap 0 r s
  have hγ : Continuous γ := continuous_const.add (continuous_circleMap 0 r)
  have hγθ : γ θ=p := by dsimp [γ]; rw [←hPoint]; ring
  have hNear : ∀ᶠ s in 𝓝 θ, γ s∈Metric.ball p ε := by
    have hAt : Tendsto γ (𝓝 θ) (𝓝 p) := by simpa only [hγθ] using hγ.tendsto θ
    exact hAt.eventually (Metric.ball_mem_nhds p hε)
  obtain ⟨η,hη,hE⟩ := Metric.eventually_nhds_iff.mp hNear
  let e := min η Real.pi
  have he : 0<e := lt_min hη Real.pi_pos
  have heπ : e≤Real.pi := min_le_right _ _
  have hNonreal (s : ℝ) (hs : s∈Ioo (θ-e) θ ∨ s∈Ioo θ (θ+e)) : (γ s).im≠0 := by
    have hSin : Real.sin s≠0 := by
      rcases hθ with rfl|rfl
      · rcases hs with hs|hs
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2]) (by linarith [hs.1])).ne
        · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])).ne'
      · rcases hs with hs|hs
        · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) hs.2).ne'
        · have hPos := Real.sin_pos_of_pos_of_lt_pi (show 0<s-Real.pi by linarith [hs.1])
            (show s-Real.pi<Real.pi by linarith [hs.2])
          have hEq : Real.sin s= -Real.sin (s-Real.pi) := by
            simpa only [sub_add_cancel] using Real.sin_add_pi (s-Real.pi)
          rw [hEq]
          exact neg_ne_zero.mpr hPos.ne'
    dsimp [γ]
    rw [hc,zero_add,circleMap_zero_im]
    exact mul_ne_zero hr.ne' hSin
  have hShift : c+(p-c)=p := by ring
  have hGM : AnalyticAt ℂ (fun w : ℂ => G (c+w)) (p-c) := by
    apply AnalyticAt.comp (f:=fun w : ℂ => c+w) (x:=p-c)
    · rw [hShift]
      exact hGa p (Metric.mem_ball_self hε)
    · exact analyticAt_const.add analyticAt_id
  have hEntry : AnalyticAt ℂ (fun w : ℂ => G (c+w) i j) (p-c) :=
    ((rhEntryCLM i j).analyticAt _).comp hGM
  refine ⟨θ,e,fun w => G (c+w) i j,fun w => G (c+w) i j,hPoint,he,hEntry,hEntry,?_,?_⟩
  · intro s hs
    have hDist : dist s θ<η := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hs.2)]
      have hm : e≤η := min_le_left _ _
      linarith [hs.1]
    exact (congrFun (congrFun (hGe (γ s) (hE hDist) (hNonreal s (Or.inl hs))) i) j).symm
  · intro s hs
    have hDist : dist s θ<η := by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hs.1)]
      have hm : e≤η := min_le_left _ _
      linarith [hs.2]
    exact (congrFun (congrFun (hGe (γ s) (hE hDist) (hNonreal s (Or.inr hs))) i) j).symm

/-- One uniform radius interval provides analytic density germs at all four
real circle intersections simultaneously. -/
theorem exists_uniform_jacobiMatchingCircleDensity_real_germs {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), δ≤1/2 ∧ ∀ r∈Ioo (0:ℝ) δ, ∀ {t x : ℝ} (ht : 0≤t) (n : ℕ)
      (Ψ : ℂ → RHMatrix) (C : RHMatrix), ModelRH a x Ψ C →
      ∀ (q : Fin 2) (p : ℂ), ‖p-JacobiExteriorContour.center q‖=r → p.im=0 →
        JacobiRealAnalyticGerm (jacobiMatchingCircleDensity ha hb ht n Ψ q) p.re := by
  obtain ⟨δLC,hδLC,hHLC,hLC⟩ := exists_uniform_jacobiMatchingLeft_cut_density_germ ha hb
  obtain ⟨δRC,hδRC,hHRC,hRC⟩ := exists_uniform_jacobiMatchingRight_cut_density_germ ha hb
  obtain ⟨δLE,hδLE,hHLE,hLE⟩ := exists_uniform_jacobiMatchingLeft_exterior_density_analytic ha hb
  obtain ⟨δRE,hδRE,hHRE,hRE⟩ := exists_uniform_jacobiMatchingRight_exterior_density_analytic ha hb
  let δ := min δLC (min δRC (min δLE δRE))
  refine ⟨δ,lt_min hδLC (lt_min hδRC (lt_min hδLE hδRE)),(min_le_left _ _).trans hHLC,?_⟩
  intro r hr t x ht n Ψ C hModel q p hNorm hp
  have hrLC : r∈Ioo (0:ℝ) δLC := ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
  have hrRC : r∈Ioo (0:ℝ) δRC := ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hrLE : r∈Ioo (0:ℝ) δLE := ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hrRE : r∈Ioo (0:ℝ) δRE := ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hc : (JacobiExteriorContour.center q).im=0 := by fin_cases q <;> simp [JacobiExteriorContour.center]
  rcases jacobiRealCircle_point_cases hr.1 hc hp hNorm with hPos|hNeg
  · fin_cases q
    · rw [hPos]
      simpa [JacobiExteriorContour.center] using hLC r hrLC n ht hModel
    · rw [hPos]
      have hG := JacobiRealAnalyticGerm.of_analyticAt (by simp : (1+(r:ℂ)).im=0) (hRE r hrRE n ht Ψ)
      simpa [JacobiExteriorContour.center] using hG
  · fin_cases q
    · rw [hNeg]
      have hG := JacobiRealAnalyticGerm.of_analyticAt (by simp : (-(r:ℂ)).im=0) (hLE r hrLE n ht hModel)
      simpa [JacobiExteriorContour.center] using hG
    · rw [hNeg]
      simpa [JacobiExteriorContour.center] using hRC r hrRC n ht Ψ

/-- Exact real-point scalar interface for `hCircleVertex` in
`eqOn_one_add_literalCauchy_of_analytic_density`. The radius is selected
before rank and both finite/model times. -/
theorem exists_jacobiMatchingCircleDensity_real_entry_germs {a b : ℝ} (ha : -1<a) (hb : -1<b) :
    ∃ δ>(0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∀ {t x : ℝ} (ht : 0≤t) (n : ℕ)
      (Ψ : ℂ → RHMatrix) (C : RHMatrix), ModelRH a x Ψ C →
      ∀ (q : Fin 2) (p : ℂ), ‖p-JacobiExteriorContour.center q‖=r → p.im=0 → ∀ i j : Fin 2,
        ∃ θ e : ℝ, ∃ H₁ H₂ : ℂ → ℂ,
          p-JacobiExteriorContour.center q=circleMap 0 r θ ∧ 0<e ∧
          AnalyticAt ℂ H₁ (p-JacobiExteriorContour.center q) ∧
          AnalyticAt ℂ H₂ (p-JacobiExteriorContour.center q) ∧
          (∀ s∈Ioo (θ-e) θ, jacobiMatchingCircleDensity ha hb ht n Ψ q
            (JacobiExteriorContour.center q+circleMap 0 r s) i j=H₁ (circleMap 0 r s)) ∧
          (∀ s∈Ioo θ (θ+e), jacobiMatchingCircleDensity ha hb ht n Ψ q
            (JacobiExteriorContour.center q+circleMap 0 r s) i j=H₂ (circleMap 0 r s)) := by
  obtain ⟨δ,hδ,hHalf,hG⟩ := exists_uniform_jacobiMatchingCircleDensity_real_germs ha hb
  refine ⟨δ,hδ,?_⟩
  intro r hr t x ht n Ψ C hModel q p hNorm hp i j
  have hc : (JacobiExteriorContour.center q).im=0 := by fin_cases q <;> simp [JacobiExteriorContour.center]
  exact (hG r hr ht n Ψ C hModel q p hNorm hp).circle_entry_germs hr.1 hc hp hNorm i j

end PainleveOrthogonalSymplectic
