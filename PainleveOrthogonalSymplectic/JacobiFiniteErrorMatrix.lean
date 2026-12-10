import PainleveOrthogonalSymplectic.JacobiLensOpening
import PainleveOrthogonalSymplectic.JacobiLocalParametrix
import PainleveOrthogonalSymplectic.JacobiRightBesselParametrix

/-! The actual finite Jacobi error matrix and its side-trace algebra.
The circle orientation is clockwise. Its plus side is the exterior. -/

open Filter Set Complex SymplecticOrthogonal
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

open private continuous_rhLower analyticAt_jacobiLensWeight
  from PainleveOrthogonalSymplectic.JacobiLensOpening

/-- The local matrix used to divide the opened Jacobi matrix in (68). -/
def jacobiFiniteErrorParametrix (a b r : ℝ) (N : ℕ)
    (Ψ : ℂ → RHMatrix) (z : ℂ) : RHMatrix := by
  classical
  exact if z ∈ Metric.ball (0 : ℂ) r then jacobiLocalParametrix N a b Ψ z
  else if z ∈ Metric.ball (1 : ℂ) r then jacobiRightLocalParametrix a b N z
  else jacobiOuterParametrix a b z

/-- The exact finite error matrix (68) off the jump contour. Here the
polynomial index is `n` and the ensemble rank is `n+1`. -/
def jacobiFiniteErrorMatrix {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (r : ℝ) (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ) (z : ℂ) : RHMatrix :=
  jacobiLensS ha hb ht n upper lower z * (jacobiFiniteErrorParametrix a b r (n+1) Ψ z)⁻¹

private theorem matrix_inv_eq_adjugate_of_det_one {P : RHMatrix} (h : P.det = 1) :
    P⁻¹ = P.adjugate := by
  simp [Matrix.inv_def, h]

private theorem tendsto_matrix_inv_of_det_one {l : Filter ℂ} {P : ℂ → RHMatrix} {A : RHMatrix}
    (hP : Tendsto P l (𝓝 A)) (hdet : ∀ᶠ z in l, (P z).det = 1) (hA : A.det = 1) :
    Tendsto (fun z => (P z)⁻¹) l (𝓝 A⁻¹) := by
  rw [matrix_inv_eq_adjugate_of_det_one hA]
  apply (continuous_id.matrix_adjugate.tendsto A |>.comp hP).congr'
  filter_upwards [hdet] with z hz
  exact (matrix_inv_eq_adjugate_of_det_one hz).symm

/-- Dividing two solutions with the same jump cancels the
jump, including the nonconstant weight on the Jacobi interval. -/
theorem jacobiFiniteError_common_jump {S P J : RHMatrix}
    (hJ : IsUnit J.det) : (S * J) * (P * J)⁻¹ = S * P⁻¹ := by
  rw [Matrix.mul_inv_rev, mul_assoc, ← mul_assoc J J⁻¹, Matrix.mul_nonsing_inv _ hJ, one_mul]

theorem jacobiOuterJump_det_one {w : ℂ} (hw : w ≠ 0) :
    (jacobiOuterJump w).det = 1 := by
  simp [jacobiOuterJump, Matrix.det_fin_two, hw]

/-- A clockwise error-circle jump is the local matrix times the inverse
outer matrix, with no reversal of the two sides. -/
theorem jacobiFiniteError_circle_jump {S P O : RHMatrix} (hP : P.det = 1) :
    S * O⁻¹ = (S * P⁻¹) * (P * O⁻¹) := by
  rw [mul_assoc, ← mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ (hP ▸ isUnit_one), one_mul]

/-- The actual error has the clockwise jump wherever the two side filters
select the corresponding parametrix pieces and have their ordinary traces. -/
theorem jacobiFiniteError_circle_traces {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (r : ℝ) (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ)
    {inside outside : Filter ℂ} {S P O : RHMatrix} {Plocal Pouter : ℂ → RHMatrix}
    (hInside : jacobiFiniteErrorParametrix a b r (n+1) Ψ =ᶠ[inside] Plocal)
    (hOutside : jacobiFiniteErrorParametrix a b r (n+1) Ψ =ᶠ[outside] Pouter)
    (hSin : Tendsto (jacobiLensS ha hb ht n upper lower) inside (𝓝 S))
    (hSout : Tendsto (jacobiLensS ha hb ht n upper lower) outside (𝓝 S))
    (hPin : Tendsto Plocal inside (𝓝 P)) (hOout : Tendsto Pouter outside (𝓝 O))
    (hPdet : ∀ᶠ z in inside, (Plocal z).det = 1)
    (hOdet : ∀ᶠ z in outside, (Pouter z).det = 1)
    (hP : P.det = 1) (hO : O.det = 1) :
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower) inside (𝓝 (S * P⁻¹)) ∧
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower) outside (𝓝 (S * O⁻¹)) ∧
    S * O⁻¹ = (S * P⁻¹) * (P * O⁻¹) := by
  refine ⟨?_, ?_, jacobiFiniteError_circle_jump hP⟩
  · apply (hSin.mul (tendsto_matrix_inv_of_det_one hPin hPdet hP)).congr'
    filter_upwards [hInside] with z hz
    simp [jacobiFiniteErrorMatrix, hz]
  · apply (hSout.mul (tendsto_matrix_inv_of_det_one hOout hOdet hO)).congr'
    filter_upwards [hOutside] with z hz
    simp [jacobiFiniteErrorMatrix, hz]

/-- The exterior lens jump for the actual finite error matrix. The upper
and lower exterior lips carry the same oriented lower triangular entry. -/
def jacobiFiniteErrorLensJump (N : ℕ) (a b : ℝ) (z : ℂ) : RHMatrix :=
  jacobiOuterParametrix a b z * rhLower (jacobiLensDecay N a b z) *
    (jacobiOuterParametrix a b z)⁻¹

theorem jacobiFiniteError_lens_jump {T O : RHMatrix} (hO : O.det = 1) (d : ℂ) :
    (T * rhLower (-d) * O⁻¹) * (O * rhLower d * O⁻¹) = T * O⁻¹ ∧
    (T * O⁻¹) * (O * rhLower d * O⁻¹) = T * rhLower d * O⁻¹ := by
  have hOO := Matrix.nonsing_inv_mul O (hO ▸ isUnit_one)
  have hL : rhLower (-d) * rhLower d = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rhLower, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · simp only [← mul_assoc, mul_assoc (T * rhLower (-d)) O⁻¹ O, hOO, mul_one,
      mul_assoc T (rhLower (-d)) (rhLower d), hL]
  · simp only [← mul_assoc, mul_assoc T O⁻¹ O, hOO, mul_one]

/-- The actual exterior lens traces give (70) with the stated orientation:
upper interior to upper exterior, and lower exterior to lower interior. -/
theorem jacobiFiniteError_exterior_lens_traces {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (r : ℝ) (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ) {ζ : ℂ}
    (hζ : ζ ∈ jacobiOuterDomain) (hζ₀ : ζ ∈ slitPlane) (hζ₁ : 1-ζ ∈ slitPlane)
    {lin lout : Filter ℂ} (hin : lin ≤ 𝓝 ζ) (hout : lout ≤ 𝓝 ζ) (isUpper : Bool)
    (hinSet : ∀ᶠ z in lin, if isUpper then z ∈ upper else z ∉ upper ∧ z ∈ lower)
    (houtSet : ∀ᶠ z in lout, z ∉ upper ∧ z ∉ lower)
    (hOin : ∀ᶠ z in lin, z ∈ jacobiOuterDomain ∧
      z ∉ Metric.ball (0 : ℂ) r ∧ z ∉ Metric.ball (1 : ℂ) r)
    (hOout : ∀ᶠ z in lout, z ∈ jacobiOuterDomain ∧
      z ∉ Metric.ball (0 : ℂ) r ∧ z ∉ Metric.ball (1 : ℂ) r) :
    let T := jacobiLensT ha hb ht n ζ
    let O := jacobiOuterParametrix a b ζ
    let d := jacobiLensDecay (n+1) a b ζ
    let Rin := T * rhLower (if isUpper then -d else d) * O⁻¹
    let Rout := T * O⁻¹
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower) lin (𝓝 Rin) ∧
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower) lout (𝓝 Rout) ∧
    (if isUpper then Rout = Rin * jacobiFiniteErrorLensJump (n+1) a b ζ
      else Rin = Rout * jacobiFiniteErrorLensJump (n+1) a b ζ) := by
  let O := jacobiOuterParametrix a b
  have hDet : (O ζ).det = 1 := det_jacobiOuterParametrix a b hζ
  have hOc := (analyticAt_jacobiOuterParametrix a b hζ).continuousAt.tendsto
  have hTc := (analyticOnNhd_jacobiLensT ha hb ht n ζ hζ).continuousAt.tendsto
  have hDc : ContinuousAt (jacobiLensDecay (n+1) a b) ζ := by
    apply ContinuousAt.div
    · exact ((analyticOnNhd_jacobiLensPhase ζ hζ).continuousAt.pow _).inv₀
        (pow_ne_zero _ (jacobiLensPhase_ne_zero hζ))
    · exact (analyticAt_jacobiLensWeight a b hζ₀ hζ₁).continuousAt
    · exact jacobiLensWeight_ne_zero a b hζ
  have hInInv := tendsto_matrix_inv_of_det_one (hOc.mono_left hin)
    (hOin.mono fun z hz => det_jacobiOuterParametrix a b hz.1) hDet
  have hOutInv := tendsto_matrix_inv_of_det_one (hOc.mono_left hout)
    (hOout.mono fun z hz => det_jacobiOuterParametrix a b hz.1) hDet
  have hOut : Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower) lout
      (𝓝 (jacobiLensT ha hb ht n ζ * (O ζ)⁻¹)) := by
    apply ((hTc.mono_left hout).mul hOutInv).congr'
    filter_upwards [houtSet, hOout] with z hA hB
    simp [jacobiFiniteErrorMatrix, jacobiFiniteErrorParametrix, jacobiLensS, hA.1, hA.2,
      hB.2.1, hB.2.2]
  have hAlg := jacobiFiniteError_lens_jump (T := jacobiLensT ha hb ht n ζ) hDet
    (jacobiLensDecay (n+1) a b ζ)
  cases isUpper
  · refine ⟨?_, hOut, hAlg.2.symm⟩
    have hL := continuous_rhLower.continuousAt.tendsto.comp (hDc.tendsto.mono_left hin)
    apply (((hTc.mono_left hin).mul hL).mul hInInv).congr'
    filter_upwards [hinSet, hOin] with z hA hB
    simp only [Bool.false_eq_true, ite_false] at hA
    simp [jacobiFiniteErrorMatrix, jacobiFiniteErrorParametrix, jacobiLensS, hA.1, hA.2,
      hB.2.1, hB.2.2, O, Function.comp_def]
  · refine ⟨?_, hOut, hAlg.1.symm⟩
    have hL := continuous_rhLower.continuousAt.tendsto.comp (hDc.tendsto.mono_left hin).neg
    apply (((hTc.mono_left hin).mul hL).mul hInInv).congr'
    filter_upwards [hinSet, hOin] with z hA hB
    simp only [ite_true] at hA
    simp [jacobiFiniteErrorMatrix, jacobiFiniteErrorParametrix, jacobiLensS, hA,
      hB.2.1, hB.2.2, O, Function.comp_def]

/-- Normalization of the actual finite error. At infinity all regions use
the exterior formulas for the opened matrix and the outer parametrix. -/
theorem tendsto_jacobiFiniteErrorMatrix_cocompact {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (r : ℝ) (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ)
    (hExterior : ∀ᶠ z in cocompact ℂ, z ∈ jacobiOuterDomain ∧
      z ∉ upper ∧ z ∉ lower ∧ z ∉ Metric.ball (0 : ℂ) r ∧ z ∉ Metric.ball (1 : ℂ) r) :
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower) (cocompact ℂ) (𝓝 1) := by
  have hO := tendsto_matrix_inv_of_det_one (tendsto_jacobiOuterParametrix_cocompact a b)
    (hExterior.mono fun z hz => det_jacobiOuterParametrix a b hz.1) (Matrix.det_one)
  have hMul := (tendsto_jacobiLensT_cocompact ha hb ht n).mul hO
  have h := hMul.congr' (f₂ := jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower) (by
    filter_upwards [hExterior] with z hz
    simp [jacobiFiniteErrorMatrix, jacobiFiniteErrorParametrix, jacobiLensS, hz.2.1, hz.2.2.1,
      hz.2.2.2.1, hz.2.2.2.2])
  simpa using h

/-- Any bounded pair of lens regions gives the required exterior
normalization of the actual finite error. -/
theorem tendsto_jacobiFiniteErrorMatrix_cocompact_of_boundedLens {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ)
    (r : ℝ) (Ψ : ℂ → RHMatrix) (upper lower : Set ℂ)
    (hU : Bornology.IsBounded upper) (hL : Bornology.IsBounded lower) :
    Tendsto (jacobiFiniteErrorMatrix ha hb ht n r Ψ upper lower) (cocompact ℂ) (𝓝 1) := by
  apply tendsto_jacobiFiniteErrorMatrix_cocompact
  have hOut (s : Set ℂ) (hs : Bornology.IsBounded s) :
      ∀ᶠ z in cocompact ℂ, z ∉ s := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Bornology.isBounded_def.mp hs
  filter_upwards [(isCompact_closedBall (0 : ℂ) 2).compl_mem_cocompact, hOut upper hU,
    hOut lower hL, hOut _ Metric.isBounded_ball, hOut _ Metric.isBounded_ball] with z hz hu hl h0 h1
  refine ⟨?_, hu, hl, h0, h1⟩
  have hz' : 2 < ‖z‖ := by
    exact lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
  by_contra hc
  have hh : z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 := by
    simpa only [jacobiOuterDomain, mem_setOf_eq, not_or, not_ne_iff, not_lt] using hc
  have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hh.1)
  rw [he, Complex.norm_real, Real.norm_of_nonneg hh.2.1] at hz'
  linarith [hh.2.2]

private theorem norm_rhLower_sub_one (d : ℂ) : ‖rhLower d - 1‖ = ‖d‖ := by
  rw [Matrix.linfty_opNorm_def, Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton]
  simp [rhLower, Matrix.one_apply]

/-- The time-independent exterior error symbol differs from the identity
by an exponentially small quantity on any compact deformed lens portion. -/
theorem exists_jacobiFiniteErrorLensJump_norm_sub_one_le {K : Set ℂ}
    (hK : IsCompact K) (hD : K ⊆ jacobiOuterDomain) (h₀ : ∀ z ∈ K, z ∈ slitPlane)
    (h₁ : ∀ z ∈ K, 1 - z ∈ slitPlane) (a b : ℝ) :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 < C ∧
      ∀ N : ℕ, ∀ z ∈ K, ‖jacobiFiniteErrorLensJump N a b z - 1‖ ≤ C * q ^ N := by
  obtain ⟨B, hB, q, ⟨hq, hq₁⟩, hd⟩ := exists_jacobiLensDecay_uniform hK hD h₀ h₁ a b
  let P := jacobiOuterParametrix a b
  have hP : ContinuousOn P K := fun z hz => (analyticAt_jacobiOuterParametrix a b (hD hz)).continuousAt.continuousWithinAt
  have ha : ContinuousOn (fun z => (P z).adjugate) K := continuous_id.matrix_adjugate.comp_continuousOn hP
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hP
  obtain ⟨D, hD'⟩ := hK.exists_bound_of_continuousOn ha
  let C₀ := max C 1
  let D₀ := max D 1
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD₀ : 0 < D₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨q, C₀ * D₀ * B, hq, hq₁, by positivity, fun N z hz => ?_⟩
  have hdet : (P z).det = 1 := det_jacobiOuterParametrix a b (hD hz)
  have heq : jacobiFiniteErrorLensJump N a b z - 1 =
      P z * (rhLower (jacobiLensDecay N a b z) - 1) * (P z)⁻¹ := by
    unfold jacobiFiniteErrorLensJump
    rw [mul_sub, mul_one, sub_mul, Matrix.mul_nonsing_inv _ (hdet ▸ isUnit_one)]
  have hp : ‖P z‖ ≤ C₀ := (hC z hz).trans (le_max_left _ _)
  have hpinv : ‖(P z)⁻¹‖ ≤ D₀ := by
    rw [matrix_inv_eq_adjugate_of_det_one hdet]
    exact (hD' z hz).trans (le_max_left _ _)
  rw [heq]
  calc
    _ ≤ ‖P z‖ * ‖rhLower (jacobiLensDecay N a b z) - 1‖ * ‖(P z)⁻¹‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖P z‖ * ‖jacobiLensDecay N a b z‖ * ‖(P z)⁻¹‖ := by rw [norm_rhLower_sub_one]
    _ ≤ C₀ * (B * q ^ N) * D₀ := by
      gcongr
      exact hd N z hz
    _ = _ := by ring

end PainleveOrthogonalSymplectic
