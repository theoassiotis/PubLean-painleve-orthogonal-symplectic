import DistinguishedPainleve.Section2LaguerreParameter
import DistinguishedPainleve.Section2LaguerreLadder
import DistinguishedPainleve.Section2NormalFamily

/-! Extension of Proposition 2.3 from positive `α` using (50)–(51) of
arXiv:2009.04760v3. Clear the Hankel determinant denominators before applying
the identity theorem, then divide using positivity on the real axis. -/

open Filter Set
open scoped ContDiff Topology

namespace DistinguishedPainleve

/-- The positive-`α` instance of Proposition 2.3 that follows from the ladder identities. -/
def Proposition2_3PositiveAlpha : Prop :=
  ∀ (N : ℕ) (α tilt t : ℝ), 0 < N → 0 < α → 0 < t →
    let H := deformedLaguerreSigma N α tilt
    let p := deriv H t
    let u := t * p - H t
    (t * deriv (deriv H) t) ^ 2 =
      (u + p * (2 * (N : ℝ) + α + tilt) + (N : ℝ) * tilt) ^ 2 -
        4 * p * (u + (N : ℝ) * ((N : ℝ) + α + tilt)) * (p + tilt)

private def laguerreSigmaFirstNumerator {K : Type*} [CommRing K] (t a b c : K) : K :=
  a * b + t * (a * c - b ^ 2)

private def laguerreSigmaSecondNumerator {K : Type*} [CommRing K] (t a b c d : K) : K :=
  2 * a * (a * c - b ^ 2) + t * (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3)

private def clearedLaguerreSigma {K : Type*} [CommRing K]
    (N : ℕ) (α tilt t a b c d : K) : K :=
  let P := laguerreSigmaFirstNumerator t a b c
  let Q := laguerreSigmaSecondNumerator t a b c d
  let U := t * P - t * a * b
  (t * Q) ^ 2 - a ^ 2 * (U + P * (2 * (N : K) + α + tilt) + (N : K) * tilt * a ^ 2) ^ 2 +
    4 * P * (U + (N : K) * ((N : K) + α + tilt) * a ^ 2) * (P + tilt * a ^ 2)

private theorem laguerreSigma_derivatives (N : ℕ) (α tilt : ℝ) (hα : -1 < α)
    {t : ℝ} (ht : 0 < t) :
    let D := deformedLaguerreHankel N α tilt
    let H := deformedLaguerreSigma N α tilt
    let a := D t
    let b := iteratedDeriv 1 D t
    let c := iteratedDeriv 2 D t
    let d := iteratedDeriv 3 D t
    H t = t * (b / a) ∧ deriv H t = laguerreSigmaFirstNumerator t a b c / a ^ 2 ∧
      deriv (deriv H) t = laguerreSigmaSecondNumerator t a b c d / a ^ 3 := by
  dsimp only
  let D := deformedLaguerreHankel N α tilt
  let H := deformedLaguerreSigma N α tilt
  let D₁ := iteratedDeriv 1 D
  let D₂ := iteratedDeriv 2 D
  let D₃ := iteratedDeriv 3 D
  have hSmooth := contDiffOn_deformedLaguerreHankel_shift N α tilt hα
  have hDer (p : ℕ) {u : ℝ} (hu : 0 < u) :
      HasDerivAt (iteratedDeriv p D) (iteratedDeriv (p + 1) D u) u := by
    rw [iteratedDeriv_succ]
    exact (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hSmooth p hu).hasDerivAt
  have hD {u : ℝ} (hu : 0 < u) : HasDerivAt D (D₁ u) u := by
    simpa only [iteratedDeriv_zero] using hDer 0 hu
  have hH (u : ℝ) (hu : 0 < u) : H u = u * (D₁ u / D u) := by
    have hPos := deformedLaguerreHankel_pos N (tilt := tilt) hα hu
    unfold H deformedLaguerreSigma
    rw [((hD hu).log hPos.ne').deriv]
  let P (u : ℝ) := laguerreSigmaFirstNumerator u (D u) (D₁ u) (D₂ u)
  have hH₁ (u : ℝ) (hu : 0 < u) : deriv H u = P u / D u ^ 2 := by
    have hPos := deformedLaguerreHankel_pos N (tilt := tilt) hα hu
    have hEq : H =ᶠ[𝓝 u] fun v => v * (D₁ v / D v) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact hH v hv
    rw [hEq.deriv_eq]
    change deriv (id * (D₁ / D)) u = _
    have hD₁ : HasDerivAt D₁ (D₂ u) u := hDer 1 hu
    rw [((hasDerivAt_id u).mul (hD₁.div (hD hu) hPos.ne')).deriv]
    dsimp only [P, laguerreSigmaFirstNumerator, id_eq, Pi.div_apply]
    field_simp [show D u ≠ 0 from hPos.ne']
  have hP : HasDerivAt P
      (2 * D t * D₂ t + t * (D t * D₃ t - D₁ t * D₂ t)) t := by
    have h₀ : HasDerivAt D (D₁ t) t := hD ht
    have h₁ : HasDerivAt D₁ (D₂ t) t := hDer 1 ht
    have h₂ : HasDerivAt D₂ (D₃ t) t := hDer 2 ht
    convert (h₀.mul h₁).add ((hasDerivAt_id t).mul ((h₀.mul h₂).sub (h₁.pow 2))) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
      ring
  have hPos := deformedLaguerreHankel_pos N (tilt := tilt) hα ht
  have hEq : deriv H =ᶠ[𝓝 t] fun u => P u / D u ^ 2 := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact hH₁ u hu
  have hH₂ : deriv (deriv H) t = laguerreSigmaSecondNumerator t (D t) (D₁ t) (D₂ t) (D₃ t) / D t ^ 3 := by
    rw [hEq.deriv_eq]
    change deriv (P / D ^ 2) t = _
    rw [(hP.div ((hD ht).pow 2) (pow_ne_zero _ hPos.ne')).deriv]
    dsimp only [P, laguerreSigmaFirstNumerator, laguerreSigmaSecondNumerator, Pi.pow_apply]
    field_simp [show D t ≠ 0 from hPos.ne']
    ring
  exact ⟨hH t ht, hH₁ t ht, hH₂⟩

private theorem clearedLaguerreSigma_eq_mul (N : ℕ) (α tilt t a b c d : ℝ) (ha : a ≠ 0) :
    let p := laguerreSigmaFirstNumerator t a b c / a ^ 2
    let q := laguerreSigmaSecondNumerator t a b c d / a ^ 3
    let u := t * p - t * (b / a)
    clearedLaguerreSigma N α tilt t a b c d = a ^ 6 *
      ((t * q) ^ 2 - (u + p * (2 * (N : ℝ) + α + tilt) + (N : ℝ) * tilt) ^ 2 +
        4 * p * (u + (N : ℝ) * ((N : ℝ) + α + tilt)) * (p + tilt)) := by
  dsimp only [clearedLaguerreSigma, laguerreSigmaFirstNumerator, laguerreSigmaSecondNumerator]
  field_simp [ha]

private theorem deformedLaguerreSigma_equation_iff_cleared (N : ℕ) (α tilt : ℝ) (hα : -1 < α)
    {t : ℝ} (ht : 0 < t) :
    let D := deformedLaguerreHankel N α tilt
    let H := deformedLaguerreSigma N α tilt
    let p := deriv H t
    let u := t * p - H t
    ((t * deriv (deriv H) t) ^ 2 =
      (u + p * (2 * (N : ℝ) + α + tilt) + (N : ℝ) * tilt) ^ 2 -
        4 * p * (u + (N : ℝ) * ((N : ℝ) + α + tilt)) * (p + tilt)) ↔
    clearedLaguerreSigma N α tilt t (D t) (iteratedDeriv 1 D t)
      (iteratedDeriv 2 D t) (iteratedDeriv 3 D t) = 0 := by
  have hPos := deformedLaguerreHankel_pos N (tilt := tilt) hα ht
  rcases laguerreSigma_derivatives N α tilt hα ht with ⟨h₀, h₁, h₂⟩
  dsimp only at h₀ h₁ h₂ ⊢
  rw [h₀, h₁, h₂, clearedLaguerreSigma_eq_mul _ _ _ _ _ _ _ _ hPos.ne',
    mul_eq_zero, or_iff_right (pow_ne_zero 6 hPos.ne')]
  constructor <;> intro h <;> linarith only [h]

/-- The extension from positive `α` to the full range in Proposition 2.3.
Holomorphy is applied to the polynomial identity before real Hankel positivity
is used to recover the logarithmic derivative equation. -/
theorem proposition2_3_of_positiveAlpha (hPositive : Proposition2_3PositiveAlpha) : Proposition2_3 := by
  intro N α tilt t hN hα ht
  let J (p : ℕ) (a : ℂ) :=
    iteratedDeriv p (fun u : ℝ => deformedLaguerreComplexHankel N tilt u a) t
  let L (a : ℂ) := clearedLaguerreSigma N a (tilt : ℂ) (t : ℂ) (J 0 a) (J 1 a) (J 2 a) (J 3 a)
  have hJ (p : ℕ) : AnalyticOnNhd ℂ (J p) {a : ℂ | -1 < a.re} :=
    analyticOnNhd_iteratedDeriv_deformedLaguerreComplexHankel p N tilt ht
  have hL : AnalyticOnNhd ℂ L {a : ℂ | -1 < a.re} := by
    dsimp only [L, clearedLaguerreSigma, laguerreSigmaFirstNumerator, laguerreSigmaSecondNumerator]
    fun_prop
  have hLreal (a : ℝ) (ha : -1 < a) :
      L (a : ℂ) = ((clearedLaguerreSigma N a tilt t (deformedLaguerreHankel N a tilt t)
        (iteratedDeriv 1 (deformedLaguerreHankel N a tilt) t)
        (iteratedDeriv 2 (deformedLaguerreHankel N a tilt) t)
        (iteratedDeriv 3 (deformedLaguerreHankel N a tilt) t) : ℝ) : ℂ) := by
    have hJR (p : ℕ) : J p (a : ℂ) =
        ((iteratedDeriv p (deformedLaguerreHankel N a tilt) t : ℝ) : ℂ) :=
      iteratedDeriv_deformedLaguerreComplexHankel_ofReal p N a tilt ha ht
    simp only [L, hJR, iteratedDeriv_zero, clearedLaguerreSigma, laguerreSigmaFirstNumerator,
      laguerreSigmaSecondNumerator]
    push_cast
    rfl
  let G (z : ℂ) := L (z - 1)
  have hG : AnalyticOnNhd ℂ G rightHalfPlane := by
    refine hL.comp (f := fun z : ℂ => z - 1) (by fun_prop) ?_
    intro z hz
    have hz' : 0 < z.re := hz
    change -1 < (z - 1).re
    simpa only [Complex.sub_re, Complex.one_re, zero_sub] using sub_lt_sub_right hz' 1
  have hGreal (x : ℝ) (hx : 1 < x) : G (x : ℂ) = 0 := by
    let a := x - 1
    have ha : 0 < a := sub_pos.mpr hx
    have ha' : -1 < a := by linarith
    have hEq := (deformedLaguerreSigma_equation_iff_cleared N a tilt ha' ht).mp
      (hPositive N a tilt t hN ha ht)
    change L ((x : ℂ) - 1) = 0
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, hLreal a ha', hEq, Complex.ofReal_zero]
  have hGzero : EqOn G 0 rightHalfPlane :=
    rightHalfPlane_eqOn_of_eq_realTail (r := 1) zero_le_one hG analyticOnNhd_const hGreal
  have hPt : ((α + 1 : ℝ) : ℂ) ∈ rightHalfPlane := by
    change 0 < ((α + 1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    linarith
  have h0 : L (α : ℂ) = 0 := by
    have hEq := hGzero hPt
    change L (((α + 1 : ℝ) : ℂ) - 1) = 0 at hEq
    simpa only [Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_right] using hEq
  rw [hLreal α hα, ← Complex.ofReal_zero] at h0
  exact (deformedLaguerreSigma_equation_iff_cleared N α tilt hα ht).mpr
    (Complex.ofReal_injective h0)

end DistinguishedPainleve
