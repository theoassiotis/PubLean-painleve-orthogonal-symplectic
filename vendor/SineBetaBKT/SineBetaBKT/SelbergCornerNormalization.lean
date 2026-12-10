module

public import SineBetaBKT.SelbergCornerCoefficients
public import SineBetaBKT.EvenCorrelationTransfer
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! The classical Selberg evaluation is kept as one explicit integral input.
All simplification of its Gamma product and the central corner normalization
are finite product arithmetic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Asymptotics
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Corners

/-- Literal Selberg product for rank 2m and a=b=γ=1/m. -/
def selbergGammaProduct (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (2*m),
    Real.Gamma (((j+1 : ℕ) : ℝ)/(m : ℝ))^2 *
      Real.Gamma (1+((j+1 : ℕ) : ℝ)/(m : ℝ)) /
      (Real.Gamma (2+((j+1 : ℕ) : ℝ)/(m : ℝ)) * Real.Gamma (1+1/(m : ℝ)))

def integerProduct (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (2*m), (1+((j+1 : ℕ) : ℝ)/(m : ℝ))

lemma selbergGammaProduct_pos {m : ℕ} (hm : 0 < m) : 0 < selbergGammaProduct m := by
  apply Finset.prod_pos
  intro j _
  have hq : 0 < ((j+1 : ℕ) : ℝ)/(m : ℝ) := by positivity
  exact div_pos (mul_pos (sq_pos_of_pos (Real.Gamma_pos_of_pos hq))
    (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by positivity)))

lemma selbergGammaProduct_simplified {m : ℕ} (hm : 0 < m) :
    selbergGammaProduct m = ∏ j ∈ Finset.range (2*m),
      Real.Gamma (((j+1 : ℕ) : ℝ)/(m : ℝ))^2 /
        ((1+((j+1 : ℕ) : ℝ)/(m : ℝ))*Real.Gamma (1+1/(m : ℝ))) := by
  apply Finset.prod_congr rfl
  intro j _
  have hq : 0 < 1+((j+1 : ℕ) : ℝ)/(m : ℝ) := by positivity
  have he : 2+((j+1 : ℕ) : ℝ)/(m : ℝ) = (1+((j+1 : ℕ) : ℝ)/(m : ℝ))+1 := by ring
  rw [he,Real.Gamma_add_one hq.ne']
  have hg : Real.Gamma (1+((j+1 : ℕ) : ℝ)/(m : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos hq).ne'
  field_simp

/-- Pairing the first and second blocks of m Gamma factors produces the
square of the central Laguerre product. -/
lemma selbergGammaProduct_mul_integerProduct {m : ℕ} (hm : 0 < m) :
    selbergGammaProduct m * integerProduct m = laguerreProduct m m^2 := by
  rw [selbergGammaProduct_simplified hm,integerProduct,← Finset.prod_mul_distrib]
  have hcancel : (∏ j ∈ Finset.range (2*m),
      (Real.Gamma (((j+1 : ℕ) : ℝ)/(m : ℝ))^2 /
        ((1+((j+1 : ℕ) : ℝ)/(m : ℝ))*Real.Gamma (1+1/(m : ℝ)))) *
          (1+((j+1 : ℕ) : ℝ)/(m : ℝ))) =
      ∏ j ∈ Finset.range (2*m), Real.Gamma (((j+1 : ℕ) : ℝ)/(m : ℝ))^2 /
        Real.Gamma (1+1/(m : ℝ)) := by
    apply Finset.prod_congr rfl
    intro j _
    have hq : 1+((j+1 : ℕ) : ℝ)/(m : ℝ) ≠ 0 := ne_of_gt (by positivity)
    field_simp
  rw [hcancel]
  rw [show 2*m=m+m by omega,Finset.prod_range_add,← Finset.prod_mul_distrib]
  unfold laguerreProduct
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hshift : (((m+j+1 : ℕ) : ℝ)/(m : ℝ)) = 1+((j+1 : ℕ) : ℝ)/(m : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hshift]
  ring

lemma integerProduct_factorial {m : ℕ} (hm : 0 < m) :
    integerProduct m * (m : ℝ)^(2*m) * (m.factorial : ℝ) = ((3*m).factorial : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hp : integerProduct m*(m : ℝ)^(2*m) =
      ∏ j ∈ Finset.range (2*m), ((m+j+1 : ℕ) : ℝ) := by
    unfold integerProduct
    have hconst : (m : ℝ)^(2*m) = ∏ _j ∈ Finset.range (2*m), (m : ℝ) := by simp
    rw [hconst,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    field_simp
    ring
  rw [hp]
  have hf : (3*m).factorial = m.factorial * ∏ j ∈ Finset.range (2*m), (m+j+1) := by
    rw [Nat.factorial_eq_prod_range_add_one,show 3*m=m+2*m by omega,
      Finset.prod_range_add,← Nat.factorial_eq_prod_range_add_one]
  have hfr := congrArg (fun n : ℕ => (n : ℝ)) hf
  push_cast at hfr
  rw [hfr]
  push_cast
  ring

lemma profileCoefficient_choose_integerProduct {m : ℕ} (hm : 0 < m) :
    profileCoefficient m * ((2*m).choose m : ℝ) * integerProduct m = 1 := by
  have h₂ : ((2*m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₃ : ((3*m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hchoose : ((2*m).choose m : ℝ)*(m.factorial : ℝ)*(m.factorial : ℝ) =
      ((2*m).factorial : ℝ) := by
    have hh := Nat.choose_mul_factorial_mul_factorial (n := 2*m) (k := m) (by omega)
    rw [show 2*m-m=m by omega] at hh
    exact_mod_cast hh
  unfold profileCoefficient
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_eq_one_iff_eq (mul_ne_zero h₂ h₃)).mpr
  calc
    _ = (((2*m).choose m : ℝ)*(m.factorial : ℝ)*(m.factorial : ℝ)) *
      (integerProduct m*(m : ℝ)^(2*m)*(m.factorial : ℝ)) := by ring
    _ = _ := by rw [hchoose,integerProduct_factorial hm]

/-- The central profile coefficient is one when its normalizing mass is the
literal classical Selberg Gamma product. -/
theorem profileCoefficient_div_gammaProduct_center {m : ℕ} (hm : 0 < m) :
    profileCoefficient m / selbergGammaProduct m * cornerAmplitude m m = 1 := by
  have hz : selbergGammaProduct m ≠ 0 := (selbergGammaProduct_pos hm).ne'
  have hcentral : cornerAmplitude m m = ((2*m).choose m : ℝ)*laguerreProduct m m^2 := by
    unfold cornerAmplitude
    rw [show 2*m-m=m by omega]
    ring
  rw [hcentral,← selbergGammaProduct_mul_integerProduct hm]
  calc
    _ = profileCoefficient m*((2*m).choose m : ℝ)*integerProduct m := by field_simp
    _ = 1 := profileCoefficient_choose_integerProduct hm

/-- Conditional central normalization with exactly one classical integral
evaluation premise. -/
theorem central_normalization_of_selberg {m : ℕ} (hm : 0 < m)
    (hSelberg : normalization m = selbergGammaProduct m) :
    profileCoefficient m / normalization m * cornerAmplitude m m = 1 := by
  rw [hSelberg]
  exact profileCoefficient_div_gammaProduct_center hm

/-- The classical Selberg evaluation, isolated from all oscillatory analysis. -/
def HasClassicalSelbergEvaluation : Prop :=
  ∀ m : ℕ, 4 ≤ m → normalization m = selbergGammaProduct m

/-- The still-analytic endpoint corner expansion, with all coefficients
specified explicitly by finite Gamma products. -/
def HasEndpointCornerExpansion : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    (fun x : ℝ => evenProfile m x-(profileCoefficient m/normalization m)*endpointSeries m x)
      =o[atTop] (fun x : ℝ => x^(-(2/(m : ℝ))))

/-- Classical Selberg evaluation plus the explicit endpoint expansion gives
precisely the Forrester leading term used by the receiving BKT theorem. -/
theorem forresterLeadingTerm_of_selberg_and_corners
    (hSelberg : HasClassicalSelbergEvaluation) (hcorners : HasEndpointCornerExpansion) :
    HasForresterEvenLeadingTerm evenProfile := by
  intro m hm
  have hmp : 0 < m := by omega
  simpa only [Fourier.decay] using leadingTerm_of_endpoint_expansion hmp (evenProfile m)
    (profileCoefficient m/normalization m) (central_normalization_of_selberg hmp (hSelberg m hm))
    (hcorners m hm)

end SineBetaBKT.Selberg.Corners
