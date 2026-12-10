import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace DistinguishedPainleve

/-- The polynomial in (49) after setting both parameters to s, putting
`H(t/N) = τ(t) + t/2`, and dividing by `N^2`. -/
theorem finitePainleve_rescale_polynomial {K : Type*} [Field K] [CharZero K]
    (N s t q p : K) (hN : N ≠ 0) :
    ((t * p - q + N * (p + 1 / 2) * (2 * N + 2 * s) + N * s) ^ 2 -
      4 * (N * (p + 1 / 2)) * (t * p - q + N * (N + 2 * s)) *
        (N * (p + 1 / 2) + s)) / N ^ 2 =
    -4 * t * p ^ 3 + (4 * s ^ 2 + 4 * q + (N⁻¹) ^ 2 * t ^ 2) * p ^ 2 +
      t * (1 + 2 * N⁻¹ * s - 2 * (N⁻¹) ^ 2 * q) * p -
        (1 + 2 * N⁻¹ * s - (N⁻¹) ^ 2 * q) * q := by
  field_simp
  ring

/-- The singular Laguerre sigma equation at `u = t/N`, divided by `N^2`. -/
theorem finiteBessel_rescale_polynomial {K : Type*} [Field K] [CharZero K]
    (N ν t q p : K) (hN : N ≠ 0) :
    ((N - (2 * N + ν) * (N * p)) ^ 2 -
      4 * (N * (N + ν) + t * p - q) * (N * p) * (N * p - 1)) / N ^ 2 =
    -4 * t * p ^ 3 + (ν ^ 2 + 4 * q + 4 * t / N) * p ^ 2 +
      (2 * ν - 4 / N * q) * p + 1 := by
  field_simp
  ring

/-- The final shift in Section 3, from the limit of (91) to equation (83). -/
theorem besselPainleve_shift_polynomial {K : Type*} [Field K] [CharZero K]
    (ν t ξ p : K) :
    -4 * t * p ^ 3 + (ν ^ 2 + 4 * ξ) * p ^ 2 + 2 * ν * p + 1 =
      4 * p ^ 2 * (ν ^ 2 / 4 + ξ - t * p) + 2 * ν * p + 1 := by
  ring

end DistinguishedPainleve
