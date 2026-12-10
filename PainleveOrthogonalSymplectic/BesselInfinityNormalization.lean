module

public import PainleveOrthogonalSymplectic.BesselInfinityRemainder
import Mathlib.Tactic

/-! The exact scalar expressions in the matrix normalization (34). -/

open Classical
open scoped Matrix Matrix.Norms.Operator

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The `K` function used in (33), with its removable value at integer order. -/
def besselModelK (a : ℝ) : ℂ → ℂ :=
  if h : isNonnegativeInteger a then besselKInteger ((Classical.choose h : ℕ) : ℤ)
  else besselKNoninteger (a : ℂ)

/-- The lower triangular shear in the sector-dependent right factor in (33). -/
def besselSectorShear (a : ℝ) (ξ : ℂ) : ℂ :=
  if 2 * Real.pi / 3 < ξ.arg then -rhPhase a
  else if ξ.arg < -2 * Real.pi / 3 then rhPhase (-a)
  else 0

theorem rhLower_besselSectorShear (a : ℝ) (ξ : ℂ) :
    rhLower (besselSectorShear a ξ) = rhSectorFactor a ξ := by
  unfold besselSectorShear rhSectorFactor
  split_ifs
  · rfl
  · rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rhLower]

theorem besselThetaModel_eq_scalar (a : ℝ) (ξ : ℂ) :
    let w := ξ ^ (1 / 2 : ℂ)
    besselThetaModel a ξ = besselThetaLeft a *
      !![besselI (a : ℂ) w, Complex.I / (Real.pi : ℂ) * besselModelK a w;
        Complex.I * (Real.pi : ℂ) * w * deriv (besselI (a : ℂ)) w,
        -w * deriv (besselModelK a) w] * rhSectorFactor a ξ := by
  dsimp only
  by_cases ha : isNonnegativeInteger a
  · obtain ⟨m, rfl⟩ := ha
    have hm : isNonnegativeInteger (m : ℝ) := ⟨m, rfl⟩
    have hchoose : Classical.choose hm = m := by
      exact_mod_cast (Classical.choose_spec hm).symm
    simp only [besselThetaModel_natCast, besselThetaInteger, besselMatchingCoreInteger,
      besselModelK, dite_eq_left hm, hchoose, Complex.ofReal_natCast]
  · simp only [besselThetaModel, besselThetaNoninteger, besselMatchingCore, besselModelK,
      dite_eq_right ha]

def besselInverseSqrtTwo : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem inverseSqrtTwo_ne_zero : besselInverseSqrtTwo ≠ 0 := by
  unfold besselInverseSqrtTwo
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private theorem inverseSqrtTwo_sq : besselInverseSqrtTwo ^ 2 = 1 / 2 := by
  have h : ((Real.sqrt (2 : ℝ))⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [besselInverseSqrtTwo, ← Complex.ofReal_pow, h]
  norm_num

/-- The normalized first scalar entry after applying the sector shear in (33). -/
def besselNormalizedGrowing (a : ℝ) (ξ : ℂ) : ℂ :=
  let w := ξ ^ (1 / 2 : ℂ)
  let u := ξ ^ (1 / 4 : ℂ)
  (Real.sqrt Real.pi : ℂ) * u * Complex.exp (-w) / besselInverseSqrtTwo *
    (besselI (a : ℂ) w + besselSectorShear a ξ * (Complex.I / (Real.pi : ℂ) * besselModelK a w))

/-- Normalization of the first column's argument derivative with the same shear. -/
def besselNormalizedGrowingDeriv (a : ℝ) (ξ : ℂ) : ℂ :=
  let w := ξ ^ (1 / 2 : ℂ)
  let u := ξ ^ (1 / 4 : ℂ)
  (Real.sqrt Real.pi : ℂ) * u * Complex.exp (-w) / besselInverseSqrtTwo *
    (deriv (besselI (a : ℂ)) w + besselSectorShear a ξ *
      (Complex.I / (Real.pi : ℂ) * deriv (besselModelK a) w))

/-- The normalized second scalar entry of (33). -/
def besselNormalizedDecaying (a : ℝ) (ξ : ℂ) : ℂ :=
  let w := ξ ^ (1 / 2 : ℂ)
  let u := ξ ^ (1 / 4 : ℂ)
  u * Complex.exp w / (besselInverseSqrtTwo * (Real.sqrt Real.pi : ℂ)) * besselModelK a w

/-- Normalization of minus the argument derivative in the second column. -/
def besselNormalizedDecayingDeriv (a : ℝ) (ξ : ℂ) : ℂ :=
  let w := ξ ^ (1 / 2 : ℂ)
  let u := ξ ^ (1 / 4 : ℂ)
  u * Complex.exp w / (besselInverseSqrtTwo * (Real.sqrt Real.pi : ℂ)) * (-deriv (besselModelK a) w)

private theorem bessel_shear_core (p w s v k dv dk : ℂ) (hp : p ≠ 0) :
    (!![v, Complex.I / p * k; Complex.I * p * w * dv, -w * dk] : RHMatrix) * rhLower s =
      !![v + s * (Complex.I / p * k), Complex.I / p * k;
        Complex.I * p * w * (dv + s * (Complex.I / p * dk)), -w * dk] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, rhLower]
  · ring
  · field_simp
    ring_nf
    simp only [show Complex.I ^ 2 = -1 by rw [pow_two, Complex.I_mul_I]]
    ring

private theorem bessel_normalized_columns (u w eMinus ePlus p c π v k dv dk : ℂ)
    (hu : u ≠ 0) (hp : p ≠ 0) (hc : c ≠ 0) (hpπ : p ^ 2 = π) :
    rhDiagonal p p⁻¹ * (!![v, Complex.I / π * k;
      Complex.I * π * w * dv, -w * dk] : RHMatrix) * rhDiagonal eMinus ePlus =
    (c / u) • !![p * u * eMinus / c * v, Complex.I * (u * ePlus / (c * p) * k);
      Complex.I * w * (p * u * eMinus / c * dv), w * (u * ePlus / (c * p) * (-dk))] := by
  subst π
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, rhDiagonal] <;> field_simp

private theorem bessel_normalized_rotation (a : ℝ) (u w c f g df dg : ℂ)
    (hu : u ≠ 0) (hw : u ^ 2 = w) (hc : c ^ 2 = 1 / 2) :
    rhLower (besselHankelLowerCorrection a) *
      (((c / u) • (!![f, Complex.I * g; Complex.I * w * df, w * dg] : RHMatrix)) *
      (c • !![1, -Complex.I; -Complex.I, 1]) * rhDiagonal u u⁻¹) =
      besselAsymptoticNormalizedMatrix a w⁻¹ f g df dg := by
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, div_mul_eq_mul_div, ← pow_two, hc,
    Matrix.smul_mul]
  subst w
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, rhLower, rhDiagonal,
      besselAsymptoticNormalizedMatrix] <;> field_simp <;> ring_nf <;>
    simp only [show Complex.I ^ 2 = -1 by rw [pow_two, hi]] <;> ring

/-- Exact normalization of (33), retaining all four scalar entries and the
sector shear. Applying the scalar bounds to these entries gives (34). -/
theorem besselThetaModel_normalized_eq_scalar (a : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    besselThetaModel a ξ * rhInfinityNormalizer ξ =
      besselAsymptoticNormalizedMatrix a (ξ ^ (1 / 2 : ℂ))⁻¹
        (besselNormalizedGrowing a ξ) (besselNormalizedDecaying a ξ)
        (besselNormalizedGrowingDeriv a ξ) (besselNormalizedDecayingDeriv a ξ) := by
  let u := ξ ^ (1 / 4 : ℂ)
  let w := ξ ^ (1 / 2 : ℂ)
  let p : ℂ := Real.sqrt Real.pi
  have hu : u ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  have hw : u ^ 2 = w := by
    dsimp [u, w]
    rw [← Complex.cpow_nat_mul]
    norm_num
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpπ : p ^ 2 = (Real.pi : ℂ) := by
    dsimp [p]
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have huinv : ξ ^ (-1 / 4 : ℂ) = u⁻¹ := by
    rw [show (-1 / 4 : ℂ) = -(1 / 4) by ring, Complex.cpow_neg]
  let s := besselSectorShear a ξ
  let v := besselI (a : ℂ) w
  let k := besselModelK a w
  let dv := deriv (besselI (a : ℂ)) w
  let dk := deriv (besselModelK a) w
  let core : RHMatrix := !![v, Complex.I / (Real.pi : ℂ) * k;
    Complex.I * (Real.pi : ℂ) * w * dv, -w * dk]
  let exponent := rhDiagonal (Complex.exp (-w)) (Complex.exp w)
  let rotation : RHMatrix := besselInverseSqrtTwo • !![1, -Complex.I; -Complex.I, 1]
  let diagonal := rhDiagonal u u⁻¹
  let lower := rhLower (besselHankelLowerCorrection a)
  rw [besselThetaModel_eq_scalar, ← rhLower_besselSectorShear, besselThetaLeft,
    rhInfinityNormalizer, huinv]
  change ((lower * rhDiagonal p p⁻¹) * core * rhLower s) * (exponent * rotation * diagonal) = _
  calc
    _ = lower * (rhDiagonal p p⁻¹ * (core * rhLower s) * exponent * rotation * diagonal) := by
      simp only [mul_assoc]
    _ = _ := by
      dsimp only [core, exponent]
      rw [bessel_shear_core _ _ _ _ _ _ _ hπ,
        bessel_normalized_columns u w _ _ p besselInverseSqrtTwo _ _ _ _ _
          hu hp inverseSqrtTwo_ne_zero hpπ]
      exact bessel_normalized_rotation a u w besselInverseSqrtTwo _ _ _ _ hu hw inverseSqrtTwo_sq

/-- The sector-uniform order-five scalar estimates sufficient for (34).
The four entries retain the exact branch and sector shear from (33). -/
def BesselScalarUniformExpansion (a : ℝ) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ ξ ∈ rhDomain, R ≤ ‖ξ‖ →
    let v := (ξ ^ (1 / 2 : ℂ))⁻¹
    ‖besselNormalizedGrowing a ξ - besselHankelPolynomial a (-v)‖ ≤ C * ‖v‖ ^ 5 ∧
    ‖besselNormalizedDecaying a ξ - besselHankelPolynomial a v‖ ≤ C * ‖v‖ ^ 5 ∧
    ‖besselNormalizedGrowingDeriv a ξ - besselHankelDerivativePolynomial a (-v)‖ ≤ C * ‖v‖ ^ 5 ∧
    ‖besselNormalizedDecayingDeriv a ξ - besselHankelDerivativePolynomial a v‖ ≤ C * ‖v‖ ^ 5

/-- The correctly scaled order-two matrix remainder follows from the four
order-five scalar remainders. The coefficient is the literal matrix in (34). -/
theorem besselZeroUniformExpansion_of_scalar {a : ℝ} (h : BesselScalarUniformExpansion a) :
    BesselZeroUniformExpansion a := by
  obtain ⟨R, C, _, hC, h⟩ := h
  let D := besselInfinityRemainderConstant a C
  refine ⟨max 1 R, max 1 D, by positivity, by positivity, ?_⟩
  intro ξ hξ hlarge
  let w := ξ ^ (1 / 2 : ℂ)
  have hw : w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ.1)
  have hw2 : w ^ 2 = ξ := by
    dsimp [w]
    rw [← Complex.cpow_nat_mul]
    norm_num
  have hnw : ‖w‖ ^ 2 = ‖ξ‖ := by rw [← norm_pow, hw2]
  have h1 : (1 : ℝ) ≤ ‖ξ‖ := (le_max_left _ _).trans hlarge
  have h1w : (1 : ℝ) ≤ ‖w‖ := by
    by_contra! hlt
    have hsq := pow_lt_pow_left₀ hlt (norm_nonneg w) (by decide : 2 ≠ 0)
    simpa [hnw, not_lt_of_ge h1] using hsq
  have hv1 : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h1w
  have hv2 : w⁻¹ ^ 2 = ξ⁻¹ := by rw [inv_pow, hw2]
  have hv4 : ‖w⁻¹‖ ^ 4 = (‖ξ‖ ^ 2)⁻¹ := by
    rw [norm_inv, inv_pow, ← hnw, ← pow_mul]
  obtain ⟨hf, hg, hdf, hdg⟩ := h ξ hξ ((le_max_right _ _).trans hlarge)
  have hm := besselAsymptoticNormalizedMatrix_remainder_le a (inv_ne_zero hw) hv1 hf hg hdf hdg
  rw [besselThetaModel_normalized_eq_scalar a hξ.1, ← hv2]
  refine hm.trans ?_
  rw [hv4, div_eq_mul_inv]
  gcongr
  exact le_max_right _ _

end PainleveOrthogonalSymplectic
