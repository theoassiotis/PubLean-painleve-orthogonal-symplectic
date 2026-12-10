module

public import PainleveOrthogonalSymplectic.JacobiLeftParametrixUniform
public import PainleveOrthogonalSymplectic.RHLInfPointwiseJets
import PainleveOrthogonalSymplectic.MomentMajorants
import Mathlib.Tactic

/-! The pointwise differentiated left matching estimates give actual
operator-norm symbol derivatives on a fixed physical circle. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff Matrix Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]

private theorem continuousOn_rho_positive (a : ℝ) (k : ℕ) : ContinuousOn (rho a k) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold rho
  split_ifs
  · exact continuousAt_const.add ((continuousAt_id.rpow_const (Or.inl hx.ne')).mul
      (Real.continuousAt_log hx.ne').abs)
  · exact continuousAt_const.add ((continuousAt_id.rpow_const (Or.inl hx.ne')).mul continuousAt_const)

private theorem isOpen_jacobiOuterDomain_symbol : IsOpen jacobiOuterDomain :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re))

private theorem leftCircle_slit {z : ℂ} (hz : z ∈ jacobiOuterDomain) (hn : ‖z‖ < 1/2) :
    -z ∈ Complex.slitPlane ∧ 1-z ∈ Complex.slitPlane := by
  have hzr := Complex.re_le_norm z
  refine ⟨?_, Or.inl (by simp; linarith)⟩
  rcases hz with hi | hr | hr
  · exact Or.inr (by simpa only [Complex.neg_im, neg_ne_zero] using hi)
  · exact Or.inl (by simpa only [Complex.neg_re, neg_pos] using hr)
  · linarith

/-- Angular charts on the left circle away from the model rays and the
physical cut. The jump is defined as zero at the omitted angles. -/
def jacobiLeftCircleRegular (r : ℝ) (N : ℕ) : Set (AddCircle T) :=
  {t | circleRadialPoint r t ∈ jacobiOuterDomain ∧
    jacobiLocalCoordinate N (circleRadialPoint r t) ∈ rhDomain}

/-- The actual left error-circle defect, using a zero value at the
intersection angles excluded from both side formulas. -/
def jacobiLeftCircleDefect (r : ℝ) (N : ℕ) (a b : ℝ) (Ψ : ℝ → ℂ → RHMatrix)
    (t : AddCircle T) (x : ℝ) : RHMatrix := by
  classical
  exact if t ∈ jacobiLeftCircleRegular r N then
    jacobiLocalParametrix N a b (Ψ x) (circleRadialPoint r t) *
      (jacobiOuterParametrix a b (circleRadialPoint r t))⁻¹ - 1
    else 0

/-- The finite-rank left symbol has all norm derivatives with the precise
`ρ/N` scale. The representative is the physical local/outer quotient. -/
theorem exists_jacobiLeftCircleDefectLInf_jets {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ ε > (0 : ℝ), ∀ b : ℝ, ∃ η > (0 : ℝ),
      ∀ r : ℝ, 0 < r → r < η →
        ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ D : ℕ → ℝ → MatrixCircleLInf (Fin 2) T,
          (∀ N ≥ N₀, ContDiffOn ℝ ∞ (D N) (Ioo 0 ε)) ∧
          (∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε, ∀ i j,
            (D N x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
              fun t => jacobiLeftCircleDefect r N a b Ψ t x i j) ∧
          ∀ k : ℕ, ∃ B > (0 : ℝ), ∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε,
            ‖iteratedDeriv k (D N) x‖ ≤ B * rho a k x / (N : ℝ) := by
  classical
  obtain ⟨ε, η₀, hε, hη₀, hJets⟩ := jacobiLeftMatchingJump_time_jets ha hModel
  refine ⟨ε, hε, fun b => ?_⟩
  obtain ⟨δ, hδ, hδhalf, hPrefactor⟩ := exists_uniform_ball_jacobiLeftPrefactor a b
  obtain ⟨δM, hδM, hMatch⟩ := exists_uniform_ball_jacobiLeftMatching a b
  obtain ⟨δS, hδS, hScale⟩ := exists_jacobiLocalCoordinate_matching_circle
  obtain ⟨δC, hδC, hCoordinate⟩ := Metric.eventually_nhds_iff.mp
    analyticAt_jacobiConformalPhase.eventually_analyticAt
  let η := min η₀ (min δ (min δM (min δS δC)))
  refine ⟨η, lt_min hη₀ (lt_min hδ (lt_min hδM (lt_min hδS hδC))),
    fun r hr hrη => ?_⟩
  have hr₀ : r < η₀ := hrη.trans_le (min_le_left _ _)
  have hrδ : r < δ := hrη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrM : r < δM := hrη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hrS : r < δS := hrη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hrC : r < δC := hrη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨N₁, hN₁, hB⟩ := hJets r hr hr₀
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (2*r))
  let N₀ := max N₁ N₂
  have hN₀ : 0 < N₀ := hN₁.trans_le (le_max_left _ _)
  have hNorm (t : AddCircle T) : ‖circleRadialPoint r t‖ = r := by
    rw [norm_circleRadialPoint, abs_of_pos hr]
  have hSphere (t : AddCircle T) : circleRadialPoint r t ∈ Metric.sphere (0 : ℂ) r := by
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hNorm t
  have hA (N : ℕ) (t : AddCircle T) :
      AnalyticAt ℂ (jacobiLocalCoordinate N) (circleRadialPoint r t) :=
    analyticAt_const.mul (hCoordinate (by simpa only [dist_eq_norm, sub_zero, hNorm] using hrC))
  have hSlit (t : AddCircle T) (ht : circleRadialPoint r t ∈ jacobiOuterDomain) :=
    leftCircle_slit ht ((hNorm t).trans_lt (hrδ.trans_le hδhalf))
  have hExterior (N : ℕ) (hN : N₀ ≤ N) (t : AddCircle T) :
      1/2 < ‖jacobiLocalCoordinate N (circleRadialPoint r t)‖ := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt (hN₀.trans_le hN))
    have hn₂ : (N₂ : ℝ) ≤ N := by exact_mod_cast ((le_max_right N₁ N₂).trans hN)
    have hmul := (div_lt_iff₀ (show 0 < 2*r by positivity)).mp (hN₂.trans_le hn₂)
    have hsq : (N : ℝ) ≤ (N : ℝ)^2 := by nlinarith
    have h := (hScale r hr hrS N _ (hSphere t)).1
    linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*r by positivity)]
  let f (N : ℕ) (t : AddCircle T) (x : ℝ) := jacobiLeftCircleDefect r N a b Ψ t x
  have hEq (N : ℕ) (hN : N₀ ≤ N) (t : AddCircle T)
      (ht : t ∈ jacobiLeftCircleRegular r N) :
      f N t = fun x => jacobiLeftMatchingJump N a b Ψ x (circleRadialPoint r t) - 1 := by
    funext x
    simp only [f, jacobiLeftCircleDefect, if_pos ht]
    rw [hMatch N (hN₀.trans_le hN) Ψ x _ ⟨by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, hNorm] using hrM, (hSlit t ht.1).1⟩]
  have hDiff (N : ℕ) (hN : N₀ ≤ N) (t : AddCircle T) (x : ℝ) (hx : x ∈ Ioo 0 ε) :
      ContDiffAt ℝ ∞ (f N t) x := by
    by_cases ht : t ∈ jacobiLeftCircleRegular r N
    · rw [hEq N hN t ht]
      have heq : (fun y => jacobiLeftMatchingJump N a b Ψ y (circleRadialPoint r t) - 1) =
          jacobiLeftMatchingPerturbation
            (jacobiLocalPrincipalPrefactor N a b (circleRadialPoint r t)) Ψ
            (jacobiLocalCoordinate N (circleRadialPoint r t)) := by
        funext y
        exact jacobiLeftMatchingJump_sub_one N a b Ψ y ht.1 ht.2.1
      rw [heq]
      exact (contDiffAt_const.mul
        (contDiffAt_modelRH_normalized_exterior ha hModel ht.2 (hExterior N hN t) hx.1)).mul
        contDiffAt_const
    · simpa only [f, jacobiLeftCircleDefect, if_neg ht] using
        (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : RHMatrix)) x)
  have hBound (k : ℕ) : ∃ B > (0 : ℝ), ∀ N ≥ N₀, ∀ x ∈ Ioo 0 ε, ∀ t : AddCircle T,
      ‖iteratedDeriv k (f N t) x‖ ≤ B * rho a k x / (N : ℝ) := by
    obtain ⟨B, hBpos, hJB⟩ := hB b k
    refine ⟨B, hBpos, fun N hN x hx t => ?_⟩
    by_cases ht : t ∈ jacobiLeftCircleRegular r N
    · rw [hEq N hN t ht]
      exact hJB N ((le_max_left N₁ N₂).trans hN) _ (hSphere t) ht.1 ht.2 x ⟨hx.1, hx.2.le⟩
    · simp only [f, jacobiLeftCircleDefect, if_neg ht]
      rw [show iteratedDeriv k (fun _ : ℝ => (0 : RHMatrix)) x = 0 by
        cases k <;> simp, norm_zero]
      exact div_nonneg (mul_nonneg hBpos.le (rho_nonneg a k hx.1.le)) (Nat.cast_nonneg N)
  have hMeas (N : ℕ) (hN : N₀ ≤ N) (x : ℝ) (hx : x ∈ Ioo 0 ε) :
      Measurable (fun t => f N t x) := by
    let G := jacobiLeftCircleRegular (T := T) r N
    let Z (t : AddCircle T) := circleRadialPoint r t
    have hZ : Continuous Z := continuous_circleRadialPoint r
    have hG : IsOpen G := by
      have hCN : Continuous (jacobiLocalCoordinate N ∘ Z) :=
        continuous_iff_continuousAt.mpr fun t => (hA N t).continuousAt.comp hZ.continuousAt
      exact (isOpen_jacobiOuterDomain_symbol.preimage hZ).inter (isOpen_rhDomain.preimage hCN)
    let F z := jacobiLocalParametrix N a b (Ψ x) z * (jacobiOuterParametrix a b z).adjugate - 1
    have hF : ContinuousOn (F ∘ Z) G := by
      intro t ht
      have hA' := (hPrefactor N (hN₀.trans_le hN)).1 (Z t)
        (by simpa only [Z, Metric.mem_ball, dist_eq_norm, sub_zero, hNorm] using hrδ)
      have hΨ := ((hModel x hx.1).analytic _ ht.2).comp (hA N t)
      have hSl := hSlit t ht.1
      have hG' := analyticAt_jacobiLocalPhysicalGauge_left N a b hSl.1 hSl.2
      have hO := (analyticAt_jacobiOuterParametrix a b ht.1).continuousAt
      have hP : ContinuousAt (jacobiLocalParametrix N a b (Ψ x)) (Z t) :=
        ((hA'.mul hΨ).mul hG').continuousAt
      have h : ContinuousAt F (Z t) := (hP.mul
        (continuous_id.matrix_adjugate.continuousAt.comp hO)).sub
          (continuousAt_const (y := (1 : RHMatrix)))
      exact (h.comp hZ.continuousAt).continuousWithinAt
    convert hF.measurable_piecewise (g := fun _ => (0 : RHMatrix))
      continuousOn_const hG.measurableSet using 1
    funext t
    by_cases ht : t ∈ G
    · have hDet := det_jacobiOuterParametrix a b ht.1
      simp only [Set.piecewise, if_pos ht, Function.comp_apply]
      simp [f, jacobiLeftCircleDefect, show t ∈ jacobiLeftCircleRegular r N from ht,
        F, Z, Matrix.inv_def, hDet]
    · simp only [Set.piecewise, if_neg ht, Function.comp_apply]
      simp [f, jacobiLeftCircleDefect, show t ∉ jacobiLeftCircleRegular r N from ht]
  have hEntry (N : ℕ) (hN : N₀ ≤ N) (t : AddCircle T) (k : ℕ)
      (x : ℝ) (hx : x ∈ Ioo 0 ε) (i j : Fin 2) :
      ‖iteratedDeriv k (fun y => f N t y i j) x‖ ≤ ‖rhEntryCLM i j‖ * ‖iteratedDeriv k (f N t) x‖ := by
    let L := (rhEntryCLM i j).restrictScalars ℝ
    change ‖iteratedDeriv k (fun y => L (f N t y)) x‖ ≤ _
    have hs : ContDiffAt ℝ k (f N t) x := (hDiff N hN t x hx).of_le (by simp)
    have hL : iteratedDeriv k (fun y => L (f N t y)) x = L (iteratedDeriv k (f N t) x) := by
      change iteratedDeriv k (L ∘ f N t) x = _
      simp only [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hs le_rfl,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    rw [hL]
    exact L.le_opNorm _
  let E := (Finset.univ : Finset (Fin 2 × Fin 2)).sup
    (fun ij => ‖rhEntryCLM ij.1 ij.2‖₊)
  have hE (i j : Fin 2) : ‖rhEntryCLM i j‖ ≤ (E : ℝ) :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 =>
      ‖rhEntryCLM ij.1 ij.2‖₊) (Finset.mem_univ (i,j)))
  have hLift (N : ℕ) (hN : N₀ ≤ N) :
      ∃ F : ℝ → MatrixCircleLInf (Fin 2) T, ContDiffOn ℝ ∞ F (Ioo 0 ε) ∧
        ∀ k x, x ∈ Ioo 0 ε → ∀ i j,
          (iteratedDeriv k F x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
            fun t => iteratedDeriv k (fun y => f N t y i j) x := by
    apply exists_matrixCircleLInf_pointwise_time_jets isOpen_Ioo (fun t x i j => f N t x i j)
    · intro t x hx i j
      exact ((rhEntryCLM i j).restrictScalars ℝ).contDiff.contDiffAt.comp x (hDiff N hN t x hx)
    · intro x hx i j
      exact ((rhEntryCLM i j).continuous.measurable.comp (hMeas N hN x hx)).aestronglyMeasurable
    · intro x hx k
      let l := x / 2
      let u := (x + ε) / 2
      have hl : l < x := half_lt_self hx.1
      have hu : x < u := by dsimp [u]; linarith [hx.2]
      have hs : Icc l u ⊆ Ioo 0 ε := by
        intro y hy
        exact ⟨(half_pos hx.1).trans_le hy.1, hy.2.trans_lt (by dsimp [u]; linarith [hx.2])⟩
      obtain ⟨B, hBpos, hB'⟩ := hBound k
      have hc : ContinuousOn (rho a k) (Icc l u) :=
        (continuousOn_rho_positive a k).mono (fun y hy => (hs hy).1)
      obtain ⟨A, hA'⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      let K := (E : ℝ) * B * max A 1 / (N : ℝ)
      refine ⟨l, u, K, hl, hu, hs, by positivity, fun y hy t i j => ?_⟩
      have hA'' : rho a k y ≤ max A 1 := (le_abs_self _).trans
        (((Real.norm_eq_abs _).symm ▸ hA' y hy).trans (le_max_left _ _))
      calc
        _ ≤ ‖rhEntryCLM i j‖ * ‖iteratedDeriv k (f N t) y‖ := hEntry N hN t k y (hs hy) i j
        _ ≤ (E : ℝ) * (B * rho a k y / (N : ℝ)) := mul_le_mul (hE i j) (hB' N hN y (hs hy) t) (norm_nonneg _) (by positivity)
        _ ≤ K := by dsimp [K]; rw [← mul_div_assoc, ← mul_assoc]; gcongr
  let D (N : ℕ) := if hN : N₀ ≤ N then Classical.choose (hLift N hN) else 0
  have hD (N : ℕ) (hN : N₀ ≤ N) :
      ContDiffOn ℝ ∞ (D N) (Ioo 0 ε) ∧
        ∀ k x, x ∈ Ioo 0 ε → ∀ i j,
          (iteratedDeriv k (D N) x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
            fun t => iteratedDeriv k (fun y => f N t y i j) x := by
    simpa only [D, dite_eq_left hN] using Classical.choose_spec (hLift N hN)
  refine ⟨N₀, hN₀, D, fun N hN => (hD N hN).1, ?_, ?_⟩
  · intro N hN x hx i j
    simpa only [iteratedDeriv_zero, f] using (hD N hN).2 0 x hx i j
  · intro k
    obtain ⟨B, hBpos, hB'⟩ := hBound k
    refine ⟨((E : ℝ)+1)*B, by positivity, fun N hN x hx => ?_⟩
    apply norm_matrixCircleLInf_le_of_ae_bound
      (div_nonneg (mul_nonneg (by positivity) (rho_nonneg a k hx.1.le)) (Nat.cast_nonneg N))
    intro i j
    filter_upwards [(hD N hN).2 k x hx i j] with t ht
    rw [ht]
    calc
      _ ≤ ‖rhEntryCLM i j‖ * ‖iteratedDeriv k (f N t) x‖ := hEntry N hN t k x hx i j
      _ ≤ (E : ℝ) * (B * rho a k x / (N : ℝ)) := mul_le_mul (hE i j) (hB' N hN x hx t) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc, ← mul_assoc]
        gcongr
        exact rho_nonneg a k hx.1.le
        linarith

end PainleveOrthogonalSymplectic
