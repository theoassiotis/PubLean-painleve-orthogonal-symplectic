module

public import SineBetaBKT.SelbergEvenProfile
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Asymptotics.Arith

/-! Arithmetic of the endpoint corners in the even-coupling Selberg integral.
This module does not assert an endpoint asymptotic expansion of that integral. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Asymptotics
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Corners

/-- Homogeneity of the two Laguerre endpoint clusters, before multiplying by
`x^(2m)` in the profile. The endpoint index is an integer for clean symmetry. -/
def rawExponent (m : ℕ) (k : ℤ) : ℝ :=
  ((k : ℝ)^2 + (2*(m : ℝ)-(k : ℝ))^2)/(m : ℝ)

/-- Decay exponent remaining after the profile factor `x^(2m)`. -/
def decayExponent (m : ℕ) (k : ℤ) : ℝ := rawExponent m k-2*(m : ℝ)

lemma decayExponent_eq {m : ℕ} (hm : 0 < m) (k : ℤ) :
    decayExponent m k = 2*((k : ℝ)-(m : ℝ))^2/(m : ℝ) := by
  unfold decayExponent rawExponent
  have hmn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  field_simp
  ring

lemma decayExponent_center {m : ℕ} (hm : 0 < m) : decayExponent m m = 0 := by
  rw [decayExponent_eq hm]
  simp

lemma decayExponent_adjacent {m : ℕ} (hm : 0 < m) (k : ℤ)
    (hk : k = (m : ℤ)+1 ∨ k = (m : ℤ)-1) :
    decayExponent m k = 2/(m : ℝ) := by
  rw [decayExponent_eq hm]
  rcases hk with rfl | rfl <;> push_cast <;> ring

lemma decayExponent_other_gt {m : ℕ} (hm : 0 < m) (k : ℤ)
    (h₀ : k ≠ (m : ℤ)) (hp : k ≠ (m : ℤ)+1) (hn : k ≠ (m : ℤ)-1) :
    2/(m : ℝ) < decayExponent m k := by
  rw [decayExponent_eq hm]
  apply (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hm)).mpr
  have hk : k ≤ (m : ℤ)-2 ∨ (m : ℤ)+2 ≤ k := by omega
  rcases hk with hk | hk
  · have hr : (k : ℝ) ≤ (m : ℝ)-2 := by exact_mod_cast hk
    nlinarith [sq_nonneg ((k : ℝ)-(m : ℝ)+1)]
  · have hr : (m : ℝ)+2 ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [sq_nonneg ((k : ℝ)-(m : ℝ)-1)]

/-- A larger positive decay exponent gives little-o against the slower
power, using the nonoscillating real envelope. -/
lemma negative_rpow_isLittleO {a b : ℝ} (h : a < b) :
    (fun x : ℝ => x^(-b)) =o[atTop] (fun x : ℝ => x^(-a)) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact fun he => (ne_of_gt (Real.rpow_pos_of_pos hx _)) he |>.elim
  · have hh := tendsto_rpow_neg_atTop (sub_pos.mpr h)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_sub hx]
    congr 1
    ring

lemma other_corner_isLittleO {m : ℕ} (hm : 0 < m) (k : ℤ)
    (h₀ : k ≠ (m : ℤ)) (hp : k ≠ (m : ℤ)+1) (hn : k ≠ (m : ℤ)-1) :
    (fun x : ℝ => x^(-decayExponent m k)) =o[atTop]
      (fun x : ℝ => x^(-(2/(m : ℝ)))) :=
  negative_rpow_isLittleO (decayExponent_other_gt hm k h₀ hp hn)

/-- Difference between the two endpoint homogeneity degrees. -/
def phaseDifference (m : ℕ) (k : ℤ) : ℝ :=
  ((2*(m : ℝ)-(k : ℝ))^2-(k : ℝ)^2)/(m : ℝ)

lemma phaseDifference_eq {m : ℕ} (hm : 0 < m) (k : ℤ) :
    phaseDifference m k = 4*((m : ℝ)-(k : ℝ)) := by
  unfold phaseDifference
  have hmn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  field_simp
  ring

/-- The product of the two Fourier/Wick rotation phases is one at every
integer endpoint corner, in particular at the three leading corners. -/
lemma wick_phase_eq_one {m : ℕ} (hm : 0 < m) (k : ℤ) :
    Complex.exp ((Complex.I*(Real.pi : ℂ)/2)*(phaseDifference m k : ℂ)) = 1 := by
  rw [phaseDifference_eq hm]
  have he : (Complex.I*(Real.pi : ℂ)/2)*(4*((m : ℝ)-(k : ℝ)) : ℝ) =
      (((m : ℤ)-k : ℤ) : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by
    push_cast
    ring
  rw [he]
  exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ)-k)

/-- The Laguerre Selberg Gamma product at a=γ=1/m.  Its interpretation as an
endpoint integral is separate from the arithmetic proved here. -/
def laguerreProduct (m n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n,
    Real.Gamma (1+((j+1 : ℕ) : ℝ)/(m : ℝ)) *
      Real.Gamma (((j+1 : ℕ) : ℝ)/(m : ℝ)) / Real.Gamma (1+1/(m : ℝ))

lemma laguerreProduct_succ (m n : ℕ) :
    laguerreProduct m (n+1) = laguerreProduct m n *
      (Real.Gamma (1+((n+1 : ℕ) : ℝ)/(m : ℝ)) *
       Real.Gamma (((n+1 : ℕ) : ℝ)/(m : ℝ)) / Real.Gamma (1+1/(m : ℝ))) := by
  exact Finset.prod_range_succ _ _

lemma laguerreProduct_pos {m : ℕ} (hm : 0 < m) (n : ℕ) :
    0 < laguerreProduct m n := by
  apply Finset.prod_pos
  intro j _
  have hq : 0 < ((j+1 : ℕ) : ℝ)/(m : ℝ) := div_pos (by positivity) (Nat.cast_pos.mpr hm)
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hq))
    (Real.Gamma_pos_of_pos (by positivity))

/-- The binomial multiplicity times the product of the two endpoint masses. -/
def cornerAmplitude (m k : ℕ) : ℝ :=
  ((2*m).choose k : ℝ) * laguerreProduct m k * laguerreProduct m (2*m-k)

lemma laguerreProduct_center_step {m : ℕ} (hm : 0 < m) :
    laguerreProduct m m = laguerreProduct m (m-1)/Real.Gamma (1+1/(m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hs : m-1+1=m := by omega
  have hh := laguerreProduct_succ m (m-1)
  rw [hs] at hh
  simpa only [div_self hm0, Real.Gamma_one, one_add_one_eq_two,
    Real.Gamma_ofNat_eq_factorial, Nat.factorial_one, Nat.cast_one, one_mul,
    mul_one, mul_div_assoc,div_eq_mul_inv] using hh

lemma laguerreProduct_adjacent_step {m : ℕ} (hm : 0 < m) :
    laguerreProduct m (m+1) = laguerreProduct m m *
      ((1+1/(m : ℝ))*Real.Gamma (1+1/(m : ℝ))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hg : 0 < 1+1/(m : ℝ) := by positivity
  have hq : ((m+1 : ℕ) : ℝ)/(m : ℝ) = 1+1/(m : ℝ) := by
    push_cast
    field_simp
  rw [laguerreProduct_succ,hq]
  rw [add_comm 1 (1+1/(m : ℝ)),Real.Gamma_add_one hg.ne']
  rw [mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hg).ne']

lemma laguerreProduct_adjacent_pair {m : ℕ} (hm : 0 < m) :
    laguerreProduct m (m+1) * laguerreProduct m (m-1) =
      (1+1/(m : ℝ))*Real.Gamma (1+1/(m : ℝ))^2 * laguerreProduct m m^2 := by
  have hg : Real.Gamma (1+1/(m : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : 0 < 1+1/(m : ℝ))).ne'
  have hc : laguerreProduct m (m-1) = laguerreProduct m m*Real.Gamma (1+1/(m : ℝ)) := by
    exact ((eq_div_iff hg).mp (laguerreProduct_center_step hm)).symm
  rw [laguerreProduct_adjacent_step hm,hc]
  ring

lemma choose_adjacent_ratio {m : ℕ} (hm : 0 < m) :
    ((2*m).choose (m+1) : ℝ) = ((2*m).choose m : ℝ)*(m : ℝ)/((m : ℝ)+1) := by
  apply (eq_div_iff (by positivity : (m : ℝ)+1 ≠ 0)).mpr
  have hh := Nat.choose_succ_right_eq (2*m) m
  have hs : 2*m-m=m := by omega
  rw [hs] at hh
  exact_mod_cast hh

lemma cornerAmplitude_center_pos {m : ℕ} (hm : 0 < m) :
    0 < cornerAmplitude m m := by
  unfold cornerAmplitude
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (laguerreProduct_pos hm m)) (laguerreProduct_pos hm _)

/-- The binomial-weighted adjacent corner is exactly Gamma(1+1/m)^2 times
the central corner. Only the finite Gamma product recurrence is used. -/
lemma cornerAmplitude_adjacent {m : ℕ} (hm : 0 < m) :
    cornerAmplitude m (m+1) = Real.Gamma (1+1/(m : ℝ))^2 * cornerAmplitude m m := by
  have hs : 2*m-(m+1)=m-1 := by omega
  have hs0 : 2*m-m=m := by omega
  unfold cornerAmplitude
  rw [hs,hs0,choose_adjacent_ratio hm]
  rw [mul_assoc,laguerreProduct_adjacent_pair hm]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  field_simp

lemma cornerAmplitude_adjacent_ratio {m : ℕ} (hm : 0 < m) :
    cornerAmplitude m (m+1)/cornerAmplitude m m = Real.Gamma (1+1/(m : ℝ))^2 := by
  rw [cornerAmplitude_adjacent hm,mul_div_cancel_right₀ _ (cornerAmplitude_center_pos hm).ne']

lemma cornerAmplitude_reflection (m k : ℕ) (hk : k ≤ 2*m) :
    cornerAmplitude m (2*m-k) = cornerAmplitude m k := by
  unfold cornerAmplitude
  rw [Nat.choose_symm hk,Nat.sub_sub_self hk]
  ring

lemma cornerAmplitude_lower_adjacent {m : ℕ} (hm : 0 < m) :
    cornerAmplitude m (m-1) = Real.Gamma (1+1/(m : ℝ))^2 * cornerAmplitude m m := by
  have hs : 2*m-(m+1)=m-1 := by omega
  rw [← hs,cornerAmplitude_reflection m (m+1) (by omega)]
  exact cornerAmplitude_adjacent hm

/-- A real corner term with the central coefficient normalized to one. -/
def normalizedTerm (m k : ℕ) (x : ℝ) : ℝ :=
  (cornerAmplitude m k/cornerAmplitude m m) *
    Real.cos (((k : ℝ)-(m : ℝ))*x) * x^(-decayExponent m k)

def otherCorners (m : ℕ) : Finset ℕ :=
  (((Finset.range (2*m+1)).erase m).erase (m+1)).erase (m-1)

def normalizedSeries (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2*m+1), normalizedTerm m k x

lemma normalizedTerm_center {m : ℕ} (hm : 0 < m) (x : ℝ) :
    normalizedTerm m m x = 1 := by
  simp only [normalizedTerm,div_self (cornerAmplitude_center_pos hm).ne',
    sub_self,zero_mul,Real.cos_zero,one_mul,decayExponent_center hm,neg_zero,Real.rpow_zero]

lemma normalizedTerm_upper {m : ℕ} (hm : 0 < m) (x : ℝ) :
    normalizedTerm m (m+1) x = Real.Gamma (1+1/(m : ℝ))^2*Real.cos x*x^(-(2/(m : ℝ))) := by
  unfold normalizedTerm
  rw [cornerAmplitude_adjacent_ratio hm,
    decayExponent_adjacent hm ((m+1 : ℕ) : ℤ) (Or.inl (by push_cast; rfl))]
  have hf : (((m+1 : ℕ) : ℝ)-(m : ℝ))*x=x := by
    push_cast
    ring
  rw [hf]

lemma normalizedTerm_lower {m : ℕ} (hm : 0 < m) (x : ℝ) :
    normalizedTerm m (m-1) x = Real.Gamma (1+1/(m : ℝ))^2*Real.cos x*x^(-(2/(m : ℝ))) := by
  unfold normalizedTerm
  rw [cornerAmplitude_lower_adjacent hm,mul_div_cancel_right₀ _ (cornerAmplitude_center_pos hm).ne',
    decayExponent_adjacent hm ((m-1 : ℕ) : ℤ) (Or.inr (by omega))]
  have hh : (((m-1 : ℕ) : ℝ)-(m : ℝ))*x = -x := by
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    ring
  rw [hh,Real.cos_neg]

lemma normalizedSeries_split {m : ℕ} (hm : 0 < m) (x : ℝ) :
    normalizedSeries m x = 1+
      2*Real.Gamma (1+1/(m : ℝ))^2*Real.cos x*x^(-(2/(m : ℝ)))+
      ∑ k ∈ otherCorners m, normalizedTerm m k x := by
  have h₀ : m ∈ Finset.range (2*m+1) := by simp; omega
  have hp : m+1 ∈ (Finset.range (2*m+1)).erase m := by simp; omega
  have hn : m-1 ∈ ((Finset.range (2*m+1)).erase m).erase (m+1) := by simp; omega
  have h1 := Finset.sum_erase_add (Finset.range (2*m+1)) (normalizedTerm m · x) h₀
  have h2 := Finset.sum_erase_add ((Finset.range (2*m+1)).erase m) (normalizedTerm m · x) hp
  have h3 := Finset.sum_erase_add (((Finset.range (2*m+1)).erase m).erase (m+1)) (normalizedTerm m · x) hn
  rw [normalizedTerm_center hm] at h1
  rw [normalizedTerm_upper hm] at h2
  rw [normalizedTerm_lower hm] at h3
  unfold normalizedSeries otherCorners
  linarith

lemma normalizedTerm_other_isLittleO {m : ℕ} (hm : 0 < m) (k : ℕ)
    (hk : k ∈ otherCorners m) :
    normalizedTerm m k =o[atTop] (fun x : ℝ => x^(-(2/(m : ℝ)))) := by
  have hks : k ≠ m-1 ∧ k ≠ m+1 ∧ k ≠ m := by
    simpa only [otherCorners,Finset.mem_erase,Finset.mem_range] using
      ⟨(Finset.mem_erase.mp hk).1,(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1⟩
  have hr := other_corner_isLittleO hm (k : ℤ) (by exact_mod_cast hks.2.2)
    (by omega) (by omega)
  have hc : (fun x : ℝ => Real.cos (((k : ℝ)-(m : ℝ))*x)) =O[atTop] (fun _ => (1 : ℝ)) :=
    isBigO_of_le _ (fun x => by simpa only [Real.norm_eq_abs,abs_one] using Real.abs_cos_le_one (((k : ℝ)-(m : ℝ))*x))
  have hh := (hc.mul_isLittleO hr).const_mul_left (cornerAmplitude m k/cornerAmplitude m m)
  simp only [one_mul] at hh
  convert hh using 1
  funext x
  dsimp only [normalizedTerm]
  ring

/-- Finite endpoint arithmetic alone leaves exactly the central term and
the two adjacent cosine terms at the first oscillatory order. -/
theorem normalizedSeries_leadingTerm {m : ℕ} (hm : 0 < m) :
    (fun x : ℝ => normalizedSeries m x-1-
      2*Real.Gamma (1+1/(m : ℝ))^2*Real.cos x*x^(-(2/(m : ℝ)))) =o[atTop]
      (fun x : ℝ => x^(-(2/(m : ℝ)))) := by
  have hh := IsLittleO.sum (s := otherCorners m) (fun k hk => normalizedTerm_other_isLittleO hm k hk)
  convert hh using 1
  funext x
  rw [normalizedSeries_split hm]
  simp only [Finset.sum_apply]
  ring

/-- The unnormalized endpoint sum; an analytic endpoint expansion and its
central normalization can be supplied independently of the finite arithmetic. -/
def endpointSeries (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2*m+1), cornerAmplitude m k *
    Real.cos (((k : ℝ)-(m : ℝ))*x) * x^(-decayExponent m k)

lemma normalizedSeries_of_central_normalization {m : ℕ} (hm : 0 < m) (C x : ℝ)
    (hC : C*cornerAmplitude m m=1) : C*endpointSeries m x=normalizedSeries m x := by
  unfold endpointSeries normalizedSeries
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hCe : C=1/cornerAmplitude m m :=
    (eq_div_iff (cornerAmplitude_center_pos hm).ne').mpr hC
  rw [hCe]
  unfold normalizedTerm
  ring

/-- The remaining analytic hypothesis is an explicit endpoint expansion.
No asymptotic reduction of the Selberg integral is claimed by this theorem. -/
theorem leadingTerm_of_endpoint_expansion {m : ℕ} (hm : 0 < m) (S : ℝ → ℝ) (C : ℝ)
    (hC : C*cornerAmplitude m m=1)
    (hcorner : (fun x : ℝ => S x-C*endpointSeries m x) =o[atTop]
      (fun x : ℝ => x^(-(2/(m : ℝ))))) :
    (fun x : ℝ => S x-1-
      2*Real.Gamma (1+1/(m : ℝ))^2*Real.cos x*x^(-(2/(m : ℝ)))) =o[atTop]
      (fun x : ℝ => x^(-(2/(m : ℝ)))) := by
  have hh := hcorner.add (normalizedSeries_leadingTerm hm)
  convert hh using 1
  funext x
  rw [← normalizedSeries_of_central_normalization hm C x hC]
  ring

end SineBetaBKT.Selberg.Corners
