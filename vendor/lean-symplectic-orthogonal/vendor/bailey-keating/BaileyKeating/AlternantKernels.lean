import BaileyKeating.RankOneSchur

/-!
# Finite kernels for symplectic alternant branching

Only finite sums and Laurent differences occur; no regularity assumption or
Weyl-denominator cancellation is used in these calculations.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Finset Matrix

variable {K : Type*} [Field K]

/-- The Laurent difference appearing in every type-C alternant entry. -/
def powerDifference (a : ℕ) (x : Kˣ) : K := (x : K) ^ a - ((x : K)⁻¹) ^ a

@[simp] theorem powerDifference_zero (x : Kˣ) : powerDifference 0 x = 0 := by
  simp only [powerDifference, pow_zero, sub_self]

@[simp] theorem powerDifference_one (x : Kˣ) :
    powerDifference 1 x = (x : K) - (x : K)⁻¹ := by simp only [powerDifference, pow_one]

theorem powerDifference_spectral (a : ℕ) (x : Kˣ) :
    ((x : K) + (x : K)⁻¹) * powerDifference (a + 1) x =
      powerDifference (a + 2) x + powerDifference a x := by
  unfold powerDifference
  simp only [pow_succ]
  field_simp
  ring

/-- Prefix sum for the inner, unequal-length interlacing step. -/
def innerKernel (b : ℕ) (z x : Kˣ) : K :=
  ∑ c ∈ range b, (z : K) ^ (c + 1) * powerDifference (c + 1) x

/-- Prefix sum for the outer, equal-length interlacing step. -/
def outerKernel (a : ℕ) (z x : Kˣ) : K :=
  ∑ b ∈ range a, (z : K) ^ (-2 * (b : ℤ)) * innerKernel b z x

/-- The last-column geometric kernel. -/
def geometricKernel (a : ℕ) (z : Kˣ) : K :=
  ∑ b ∈ range a, (z : K) ^ (-2 * (b : ℤ))

theorem innerKernel_spectral (b : ℕ) (z x : Kˣ) :
    (spectralCoordinate (fun _ : Fin 1 => x) 0 - spectralCoordinate (fun _ : Fin 1 => z) 0) *
        innerKernel b z x =
      (z : K) ^ b * powerDifference (b + 1) x -
        (z : K) ^ (b + 1) * powerDifference b x - powerDifference 1 x := by
  let V : K := (x : K) + (x : K)⁻¹ - ((z : K) + (z : K)⁻¹)
  have hterm (c : ℕ) :
      V * ((z : K) ^ (c + 1) * powerDifference (c + 1) x) =
        ((z : K) ^ (c + 1) * powerDifference (c + 2) x -
          (z : K) ^ (c + 2) * powerDifference (c + 1) x) -
        ((z : K) ^ c * powerDifference (c + 1) x -
          (z : K) ^ (c + 1) * powerDifference c x) := by
    have h := powerDifference_spectral c x
    calc
      _ = (z : K) ^ (c + 1) * (((x : K) + (x : K)⁻¹) * powerDifference (c + 1) x) -
          ((z : K) ^ (c + 2) + (z : K) ^ c) * powerDifference (c + 1) x := by
        dsimp [V]
        simp only [pow_succ]
        field_simp
      _ = _ := by rw [h]; ring
  change V * innerKernel b z x = _
  unfold innerKernel
  rw [mul_sum]
  simp_rw [hterm]
  have htel := sum_range_sub (fun c =>
    (z : K) ^ c * powerDifference (c + 1) x -
      (z : K) ^ (c + 1) * powerDifference c x) b
  simpa only [Nat.add_assoc, pow_zero, one_mul, powerDifference_zero, mul_zero, sub_zero]
    using htel

theorem geometricKernel_difference (a : ℕ) (z : Kˣ) :
    ((z : K) - (z : K)⁻¹) * (z : K) ^ ((a : ℤ) - 1) * geometricKernel a z =
      powerDifference a z := by
  cases a with
  | zero => simp only [geometricKernel, range_zero, sum_empty, mul_zero, powerDifference_zero]
  | succ L =>
    have hs : (z : K) ^ (((L + 1 : ℕ) : ℤ) - 1) * geometricKernel (L + 1) z =
        rankOneLaurent L z := by
      unfold geometricKernel rankOneLaurent
      rw [mul_sum, Fin.sum_univ_eq_sum_range
        (fun b : ℕ => (z : K) ^ ((L : ℤ) - 2 * (b : ℤ))) (L + 1)]
      apply sum_congr rfl
      intro b _
      rw [← zpow_add₀ (Units.ne_zero z)]
      congr 1
      omega
    rw [mul_assoc, hs]
    exact laurent_rank_one_sum L z

theorem outerKernel_spectral (a : ℕ) (z x : Kˣ) :
    ((x : K) + (x : K)⁻¹ - ((z : K) + (z : K)⁻¹)) * outerKernel a z x =
      (z : K) ^ (1 - (a : ℤ)) * powerDifference a x -
        powerDifference 1 x * geometricKernel a z := by
  let V : K := (x : K) + (x : K)⁻¹ - ((z : K) + (z : K)⁻¹)
  have hterm (b : ℕ) :
      V * ((z : K) ^ (-2 * (b : ℤ)) * innerKernel b z x) =
        ((z : K) ^ (-(b : ℤ)) * powerDifference (b + 1) x -
          (z : K) ^ (1 - (b : ℤ)) * powerDifference b x) -
        powerDifference 1 x * (z : K) ^ (-2 * (b : ℤ)) := by
    rw [mul_left_comm]
    have h := innerKernel_spectral b z x
    change V * innerKernel b z x = _ at h
    rw [h, mul_sub, mul_sub]
    simp only [← zpow_natCast, ← mul_assoc, ← zpow_add₀ (Units.ne_zero z)]
    have h₀ : -2 * (b : ℤ) + (b : ℤ) = -(b : ℤ) := by omega
    have h₁ : -2 * (b : ℤ) + ((b + 1 : ℕ) : ℤ) = 1 - (b : ℤ) := by omega
    rw [h₀, h₁]
    ring
  have hshift (b : ℕ) : -(b : ℤ) = 1 - ((b + 1 : ℕ) : ℤ) := by omega
  change V * outerKernel a z x = _
  unfold outerKernel geometricKernel
  rw [mul_sum]
  simp_rw [hterm, hshift]
  rw [sum_sub_distrib, ← mul_sum,
    sum_range_sub (fun b => (z : K) ^ (1 - (b : ℤ)) * powerDifference b x)]
  simp only [powerDifference_zero, mul_zero, sub_zero]

theorem outerKernel_normalized (a : ℕ) (z x : Kˣ) :
    ((x : K) + (x : K)⁻¹ - ((z : K) + (z : K)⁻¹)) *
        ((z : K) ^ ((a : ℤ) - 1) * outerKernel a z x) =
      powerDifference a x - powerDifference 1 x *
        ((z : K) ^ ((a : ℤ) - 1) * geometricKernel a z) := by
  rw [mul_left_comm, outerKernel_spectral, mul_sub, ← mul_assoc,
    ← zpow_add₀ (Units.ne_zero z)]
  have he : (a : ℤ) - 1 + (1 - (a : ℤ)) = 0 := by omega
  rw [he, zpow_zero, one_mul]
  ring

end BaileyKeating.TypeC
