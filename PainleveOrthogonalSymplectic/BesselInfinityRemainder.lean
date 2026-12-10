module

public import PainleveOrthogonalSymplectic.BesselInfinityAssembly
import Mathlib.Tactic

/-! Quantitative transfer of scalar Hankel remainders to the Bessel RH normalization. -/

open scoped Matrix Matrix.Norms.Operator
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

private theorem norm_matrix_le_twice {A : RHMatrix} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, ‖A i j‖ ≤ B) : ‖A‖ ≤ 2*B := by
  rw [Matrix.linfty_opNorm_def]
  let b : NNReal := ⟨B,hB⟩
  change ((↑(Finset.univ.sup (fun i => ∑ j, ‖A i j‖₊)) : ℝ)) ≤ ((↑(2*b) : ℝ))
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i hi
  calc
    (∑ j : Fin 2, ‖A i j‖₊) ≤ ∑ _j : Fin 2, b :=
      Finset.sum_le_sum (fun j _ => NNReal.coe_le_coe.mp (h i j))
    _ = _ := by simp [two_mul]

/-- The scalar assembly is linear in the four scalar inputs. -/
theorem besselAsymptoticNormalizedMatrix_sub (a : ℝ) (v f g df dg F G DF DG : ℂ) :
    besselAsymptoticNormalizedMatrix a v f g df dg -
      besselAsymptoticNormalizedMatrix a v F G DF DG =
      besselAsymptoticNormalizedMatrix a v (f-F) (g-G) (df-DF) (dg-DG) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [besselAsymptoticNormalizedMatrix] <;> ring

private theorem norm_half_sum_le {x y : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖(x+y)/2‖ ≤ B := by
  rw [norm_div,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((norm_add_le x y).trans (by linarith))

private theorem norm_half_sub_le {x y : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖(x-y)/2‖ ≤ B := by
  rw [sub_eq_add_neg]
  exact norm_half_sum_le hx (by simpa only [norm_neg] using hy)

/-- Fifth-order scalar errors become fourth-order matrix errors because of the lower-left `1/v`. -/
theorem besselAsymptoticNormalizedMatrix_error_le (a : ℝ) {v f g df dg : ℂ} {C : ℝ}
    (hv : v ≠ 0) (hv1 : ‖v‖ ≤ 1)
    (hf : ‖f‖ ≤ C*‖v‖^5) (hg : ‖g‖ ≤ C*‖v‖^5)
    (hdf : ‖df‖ ≤ C*‖v‖^5) (hdg : ‖dg‖ ≤ C*‖v‖^5) :
    ‖besselAsymptoticNormalizedMatrix a v f g df dg‖ ≤
      2*(1+‖besselHankelLowerCorrection a‖)*C*‖v‖^4 := by
  let r := ‖v‖
  let q := besselHankelLowerCorrection a
  have hr : 0 < r := norm_pos_iff.mpr hv
  have hC : 0 ≤ C := by
    by_contra! hneg
    have hh : C*r^5 < 0 := mul_neg_of_neg_of_pos hneg (pow_pos hr 5)
    exact (not_lt_of_ge ((norm_nonneg f).trans hf)) hh
  have hpow : r^5 ≤ r^4 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr.le 4) hv1
  have hsmall : C*r^5 ≤ C*r^4 := mul_le_mul_of_nonneg_left hpow hC
  let u := (f+g)/2
  let w := (g-f)/2
  let du := (df+dg)/2
  let dw := (df-dg)/2
  have hu5 : ‖u‖ ≤ C*r^5 := norm_half_sum_le hf hg
  have hw5 : ‖w‖ ≤ C*r^5 := norm_half_sub_le hg hf
  have hdu5 : ‖du‖ ≤ C*r^5 := norm_half_sum_le hdf hdg
  have hdw5 : ‖dw‖ ≤ C*r^5 := norm_half_sub_le hdf hdg
  have hu : ‖u‖ ≤ C*r^4 := hu5.trans hsmall
  have hw : ‖w‖ ≤ C*r^4 := hw5.trans hsmall
  have hdu : ‖du‖ ≤ C*r^4 := hdu5.trans hsmall
  have hvw : ‖Complex.I*v*w‖ ≤ C*r^4 := by
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
    calc
      _ ≤ r*(C*r^4) := mul_le_mul_of_nonneg_left hw hr.le
      _ ≤ C*r^4 := mul_le_of_le_one_left (mul_nonneg hC (pow_nonneg hr.le 4)) hv1
  have hdwv : ‖Complex.I*dw/v‖ ≤ C*r^4 := by
    rw [norm_div,norm_mul,Complex.norm_I,one_mul]
    calc
      _ ≤ C*r^5/r := div_le_div_of_nonneg_right hdw5 hr.le
      _ = _ := by field_simp
  have hbase : 0 ≤ C*r^4 := mul_nonneg hC (pow_nonneg hr.le 4)
  have hdom : C*r^4 ≤ (1+‖q‖)*(C*r^4) := by nlinarith [mul_nonneg (norm_nonneg q) hbase]
  have he : besselAsymptoticNormalizedMatrix a v f g df dg =
      !![u,Complex.I*v*w; q*u+Complex.I*dw/v,du+q*(Complex.I*v*w)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [besselAsymptoticNormalizedMatrix,u,w,du,dw,q] <;> ring
  have hh : ‖besselAsymptoticNormalizedMatrix a v f g df dg‖ ≤ 2*((1+‖q‖)*(C*r^4)) := by
    apply norm_matrix_le_twice (by positivity)
    intro i j
    rw [he]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    · exact hu.trans hdom
    · exact hvw.trans hdom
    · calc
        _ ≤ ‖q*u‖+‖Complex.I*dw/v‖ := norm_add_le _ _
        _ ≤ ‖q‖*(C*r^4)+C*r^4 := add_le_add (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hu (norm_nonneg q)) hdwv
        _ = _ := by ring
    · calc
        _ ≤ ‖du‖+‖q*(Complex.I*v*w)‖ := norm_add_le _ _
        _ ≤ C*r^4+‖q‖*(C*r^4) := add_le_add hdu (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hvw (norm_nonneg q))
        _ = _ := by ring
  exact hh.trans_eq (by dsimp [q,r]; ring)

/-- An explicit constant depending only on the Bessel order and the scalar remainder constant. -/
def besselInfinityRemainderConstant (a C : ℝ) : ℝ :=
  2*(1+‖besselHankelLowerCorrection a‖)*C+‖besselHankelFourthMatrix a‖

theorem besselInfinityRemainderConstant_nonneg (a : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ besselInfinityRemainderConstant a C := by
  unfold besselInfinityRemainderConstant
  positivity

/-- Quantitative assembly of the four scalar Hankel expansions into the RH normalization. -/
theorem besselAsymptoticNormalizedMatrix_remainder_le (a : ℝ) {v f g df dg : ℂ} {C : ℝ}
    (hv : v ≠ 0) (hv1 : ‖v‖ ≤ 1)
    (hf : ‖f-besselHankelPolynomial a (-v)‖ ≤ C*‖v‖^5)
    (hg : ‖g-besselHankelPolynomial a v‖ ≤ C*‖v‖^5)
    (hdf : ‖df-besselHankelDerivativePolynomial a (-v)‖ ≤ C*‖v‖^5)
    (hdg : ‖dg-besselHankelDerivativePolynomial a v‖ ≤ C*‖v‖^5) :
    ‖besselAsymptoticNormalizedMatrix a v f g df dg - 1 -
        v^2 • besselZeroFirstCoefficient a‖ ≤ besselInfinityRemainderConstant a C * ‖v‖^4 := by
  let P := besselAsymptoticNormalizedMatrix a v (besselHankelPolynomial a (-v))
    (besselHankelPolynomial a v) (besselHankelDerivativePolynomial a (-v))
    (besselHankelDerivativePolynomial a v)
  have hP : P = 1+v^2 • besselZeroFirstCoefficient a+v^4 • besselHankelFourthMatrix a :=
    besselAsymptoticNormalizedMatrix_polynomial a hv
  have he : besselAsymptoticNormalizedMatrix a v f g df dg - 1 - v^2 • besselZeroFirstCoefficient a =
      (besselAsymptoticNormalizedMatrix a v f g df dg-P)+v^4 • besselHankelFourthMatrix a := by
    rw [hP]
    abel
  have hE : ‖besselAsymptoticNormalizedMatrix a v f g df dg-P‖ ≤
      2*(1+‖besselHankelLowerCorrection a‖)*C*‖v‖^4 := by
    rw [show P = _ from rfl,besselAsymptoticNormalizedMatrix_sub]
    exact besselAsymptoticNormalizedMatrix_error_le a hv hv1 hf hg hdf hdg
  rw [he]
  calc
    _ ≤ ‖besselAsymptoticNormalizedMatrix a v f g df dg-P‖+‖v^4 • besselHankelFourthMatrix a‖ := norm_add_le _ _
    _ ≤ 2*(1+‖besselHankelLowerCorrection a‖)*C*‖v‖^4+‖v‖^4*‖besselHankelFourthMatrix a‖ := by
      rw [norm_smul,norm_pow]
      exact add_le_add hE le_rfl
    _ = _ := by unfold besselInfinityRemainderConstant; ring

end PainleveOrthogonalSymplectic
