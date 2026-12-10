import BaileyKeating.OrthogonalDualCauchy
import BaileyKeating.BorderedDeterminants

/-! # Finite cosine kernels for type-D alternant branching

The inner prefix includes the monic constant cosine once. Its boundary term
is expressed using the unnormalized Laurent cosine, whose constant value is
two. This distinction supplies the zero-last-part normalization.
-/

noncomputable section
namespace BaileyKeating.TypeD
open Finset Matrix
variable {K : Type*} [Field K]

def powerSum (a : ℕ) (x : Kˣ) : K := (x : K)^a+((x : K)⁻¹)^a

@[simp] theorem powerSum_zero (x : Kˣ) : powerSum 0 x=2 := by
  simp only [powerSum,pow_zero,one_add_one_eq_two]

theorem powerSum_spectral (a : ℕ) (x : Kˣ) :
    ((x : K)+(x : K)⁻¹)*powerSum (a+1) x=powerSum (a+2) x+powerSum a x := by
  unfold powerSum
  simp only [pow_succ]
  field_simp
  ring

def innerKernel (b : ℕ) (z x : Kˣ) : K :=
  ∑ c ∈ range (b+1), (z : K)^c*normalizedLaurentPower c x

def outerKernel (a : ℕ) (z x : Kˣ) : K :=
  ∑ b ∈ range a, (z : K)^(-2*(b : ℤ))*innerKernel b z x

theorem innerKernel_succ (b : ℕ) (z x : Kˣ) :
    innerKernel (b+1) z x=innerKernel b z x+(z : K)^(b+1)*powerSum (b+1) x := by
  unfold innerKernel
  rw [sum_range_succ]
  simp only [normalizedLaurentPower,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,if_false]
  rfl

theorem innerKernel_spectral (b : ℕ) (z x : Kˣ) :
    (TypeC.spectralCoordinate (fun _ : Fin 1 => x) 0-TypeC.spectralCoordinate (fun _ : Fin 1 => z) 0)*
      innerKernel b z x =
      (z : K)^b*powerSum (b+1) x-(z : K)^(b+1)*powerSum b x+((z : K)-(z : K)⁻¹) := by
  let V : K := (x : K)+(x : K)⁻¹-((z : K)+(z : K)⁻¹)
  change V*innerKernel b z x=_
  induction b with
  | zero =>
    simp [innerKernel,normalizedLaurentPower,powerSum,V]
    ring
  | succ b ih =>
    rw [innerKernel_succ,mul_add,ih]
    have hs := powerSum_spectral b x
    have he : V*((z : K)^(b+1)*powerSum (b+1) x) =
        (z : K)^(b+1)*(powerSum (b+2) x+powerSum b x)-
        ((z : K)^(b+2)+(z : K)^b)*powerSum (b+1) x := by
      calc
        _ = (z : K)^(b+1)*(((x : K)+(x : K)⁻¹)*powerSum (b+1) x)-
            ((z : K)^(b+2)+(z : K)^b)*powerSum (b+1) x := by
          dsimp [V]
          simp only [pow_succ]
          field_simp
        _ = _ := by rw [hs]
    rw [he]
    ring

theorem geometricKernel_boundary (a : ℕ) (z : Kˣ) :
    ((z : K)-(z : K)⁻¹)*TypeC.geometricKernel a z=(z : K)-(z : K)^(1-2*(a : ℤ)) := by
  have ht (b : ℕ) : ((z : K)-(z : K)⁻¹)*(z : K)^(-2*(b : ℤ)) =
      (z : K)^(1-2*(b : ℤ))-(z : K)^(1-2*((b+1 : ℕ) : ℤ)) := by
    rw [sub_mul]
    have h1 : (z : K)*(z : K)^(-2*(b : ℤ))=(z : K)^(1-2*(b : ℤ)) := by
      calc
        _ = (z : K)^(1 : ℤ)*(z : K)^(-2*(b : ℤ)) := by rw [zpow_one]
        _ = _ := by rw [← zpow_add₀ (Units.ne_zero z)]; rfl
    have h2 : (z : K)⁻¹*(z : K)^(-2*(b : ℤ))=(z : K)^(1-2*((b+1 : ℕ) : ℤ)) := by
      calc
        _ = (z : K)^(-1 : ℤ)*(z : K)^(-2*(b : ℤ)) := by rw [zpow_neg_one]
        _ = _ := by rw [← zpow_add₀ (Units.ne_zero z)]; congr 1; omega
    rw [h1,h2]
  unfold TypeC.geometricKernel
  rw [mul_sum]
  simp_rw [ht]
  have h := sum_range_sub (fun b => (z : K)^(1-2*(b : ℤ))) a
  simpa only [← sum_neg_distrib,neg_sub,Nat.cast_zero,mul_zero,sub_zero,zpow_one] using congrArg Neg.neg h

theorem outerKernel_spectral (a : ℕ) (z x : Kˣ) :
    ((x : K)+(x : K)⁻¹-((z : K)+(z : K)⁻¹))*outerKernel a z x =
      (z : K)^(1-(a : ℤ))*powerSum a x-(z : K)-(z : K)^(1-2*(a : ℤ)) := by
  let V : K := (x : K)+(x : K)⁻¹-((z : K)+(z : K)⁻¹)
  have ht (b : ℕ) : V*((z : K)^(-2*(b : ℤ))*innerKernel b z x) =
      ((z : K)^(-(b : ℤ))*powerSum (b+1) x-(z : K)^(1-(b : ℤ))*powerSum b x)+
      ((z : K)-(z : K)⁻¹)*(z : K)^(-2*(b : ℤ)) := by
    rw [mul_left_comm]
    have h := innerKernel_spectral b z x
    change V*innerKernel b z x=_ at h
    rw [h,mul_add,mul_sub]
    simp only [← zpow_natCast,← mul_assoc,← zpow_add₀ (Units.ne_zero z)]
    rw [show -2*(b : ℤ)+(b : ℤ)=-(b : ℤ) by omega,
      show -2*(b : ℤ)+((b+1 : ℕ) : ℤ)=1-(b : ℤ) by omega]
    ring
  change V*outerKernel a z x=_
  unfold outerKernel
  rw [mul_sum]
  simp_rw [ht,show ∀ b : ℕ, -(b : ℤ)=1-((b+1 : ℕ) : ℤ) by intro b; omega]
  rw [sum_add_distrib,← mul_sum,
    sum_range_sub (fun b => (z : K)^(1-(b : ℤ))*powerSum b x)]
  rw [← show TypeC.geometricKernel a z=∑ i ∈ range a,(z : K)^(-2*(i : ℤ)) from rfl,
    geometricKernel_boundary]
  simp only [Nat.cast_zero,sub_zero,zpow_one,powerSum_zero]
  ring

theorem outerKernel_normalized (a : ℕ) (z x : Kˣ) :
    ((x : K)+(x : K)⁻¹-((z : K)+(z : K)⁻¹))*
      ((z : K)^((a : ℤ)-1)*outerKernel a z x)=powerSum a x-powerSum a z := by
  rw [mul_left_comm,outerKernel_spectral,mul_sub,mul_sub,← mul_assoc,
    ← zpow_add₀ (Units.ne_zero z)]
  rw [show (a : ℤ)-1+(1-(a : ℤ))=0 by omega,zpow_zero,one_mul]
  have h1 : (z : K)^((a : ℤ)-1)*(z : K)=(z : K)^(a : ℤ) := by
    calc
      _ = (z : K)^((a : ℤ)-1)*(z : K)^(1 : ℤ) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ (Units.ne_zero z)]; congr 1; omega
  rw [h1,← zpow_add₀ (Units.ne_zero z)]
  rw [
    show (a : ℤ)-1+(1-2*(a : ℤ))=-(a : ℤ) by omega]
  simp only [powerSum,zpow_natCast,zpow_neg,inv_pow]
  ring

end BaileyKeating.TypeD
