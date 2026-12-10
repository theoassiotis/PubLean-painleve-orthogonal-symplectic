import SymplecticOrthogonal.JacobiHankelExpansion
import SymplecticOrthogonal.JacobiLaguerreDeterminant
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The explicit Tricomi determinant in equation (18).
The reciprocal substitution and its integrability argument follow the checked
Jacobi donor proofs, without importing its unbuilt entry-differentiation closure.
-/

open MeasureTheory Set Filter Matrix SymplecticOrthogonal
open scoped BigOperators Topology

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The standard positive-first-shape integral kernel for Tricomi's function. -/
def tricomiKernel (A B t y : ℝ) : ℝ :=
  Real.exp (-t * y) * y ^ (A - 1) * (1 + y) ^ (B - A - 1)

/-- Tricomi `U(A,B;t)` in its positive-first-shape integral representation.
The proper integral is justified below for `A>0,t>0`, and at `t=0,B<1`. -/
def tricomiU (A B t : ℝ) : ℝ :=
  (∫ y in Ioi (0 : ℝ), tricomiKernel A B t y) / Real.Gamma A

private def ratioMap (y : ℝ) : ℝ := 1 / (y + 1)

private theorem ratioMap_hasDerivWithinAt (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt ratioMap (-1 / (y + 1) ^ 2) (Ioi 0) y := by
  have h : HasDerivAt ratioMap (-1 / (y + 1) ^ 2) y := by
    convert (hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_id' y).add_const 1)
      (add_pos hy zero_lt_one).ne' using 1 <;>
      first | (funext z; simp [ratioMap, add_comm]) | ring
  exact h.hasDerivWithinAt

private theorem ratioMap_injOn : InjOn ratioMap (Ioi (0 : ℝ)) := by
  intro y hy z hz he
  change 1 / (y + 1) = 1 / (z + 1) at he
  have h := (div_eq_div_iff (add_pos hy zero_lt_one).ne' (add_pos hz zero_lt_one).ne').mp he
  linarith

private theorem ratioMap_image : ratioMap '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy₁ : 0 < y + 1 := add_pos hy zero_lt_one
    exact ⟨div_pos zero_lt_one hy₁, (div_lt_one hy₁).mpr (by linarith [show 0 < y from hy] : 1 < y + 1)⟩
  · rintro ⟨hx, hx₁⟩
    have hy : 0 < 1 / x - 1 := by
      apply sub_pos.mpr
      exact (lt_div_iff₀ hx).mpr (by simpa using hx₁)
    refine ⟨1 / x - 1, hy, ?_⟩
    change 1 / (1 / x - 1 + 1) = x
    rw [sub_add_cancel, one_div_one_div]

def jacobiReciprocalKernel (c b t x : ℝ) : ℝ :=
  x ^ c * (1 - x) ^ b * Real.exp (-t / x)

private theorem ratioMap_transform (c b t y : ℝ) (hy : 0 < y) :
    |-1 / (y + 1) ^ 2| * jacobiReciprocalKernel c b t (ratioMap y) =
      Real.exp (-t) * tricomiKernel (b + 1) (-c) t y := by
  have hy₁ : 0 < y + 1 := by linarith
  have hd : 1 - 1 / (y + 1) = y / (y + 1) := by field_simp; ring
  have he : -t / (1 / (y + 1)) = -t + -t * y := by field_simp; ring
  have hp : (y + 1) ^ (-c - b - 2) =
      ((y + 1) ^ c * (y + 1) ^ b * (y + 1) ^ (2 : ℕ))⁻¹ := by
    rw [show -c - b - 2 = -(c + b + 2) by ring, Real.rpow_neg hy₁.le,
      Real.rpow_add hy₁, Real.rpow_add hy₁, Real.rpow_two]
  have hexp : -c - (b + 1) - 1 = -c - b - 2 := by ring
  unfold ratioMap jacobiReciprocalKernel tricomiKernel
  rw [show b + 1 - 1 = b by ring, hexp, add_comm 1 y,
    neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (y + 1) ^ 2), hd, he,
    Real.div_rpow zero_le_one hy₁.le, Real.one_rpow,
    Real.div_rpow hy.le hy₁.le, Real.exp_add, hp, _root_.mul_inv_rev, _root_.mul_inv_rev]
  ring

/-- The ratio substitution `y=(1-x)/x` in the deformed Jacobi entry. -/
theorem integral_jacobiReciprocalKernel_eq_tricomiKernel (c b t : ℝ) :
    (∫ x in Ioo (0 : ℝ) 1, jacobiReciprocalKernel c b t x) =
      Real.exp (-t) * ∫ y in Ioi (0 : ℝ), tricomiKernel (b + 1) (-c) t y := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    ratioMap_hasDerivWithinAt ratioMap_injOn (jacobiReciprocalKernel c b t)
  rw [ratioMap_image] at h
  rw [h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact ratioMap_transform c b t y hy

private theorem tendsto_reciprocal_decay (c t : ℝ) (ht : 0 < t) :
    Tendsto (fun x : ℝ => x ^ c * Real.exp (-t / x)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-c) t ht).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp [Real.inv_rpow hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]

private theorem integrableOn_jacobiReciprocalKernel (c : ℝ) {b t : ℝ} (hb : -1 < b) (ht : 0 < t) :
    IntegrableOn (jacobiReciprocalKernel c b t) (Ioo 0 1) := by
  let f (x : ℝ) := x ^ c * Real.exp (-t / x)
  have hc (x : ℝ) (hx : x ≠ 0) : ContinuousAt f x :=
    (continuousAt_id.rpow_const (Or.inl hx)).mul ((continuousAt_const.div continuousAt_id hx).rexp)
  have hf : ContinuousOn f (Ioo 0 1) := fun x hx => (hc x hx.1.ne').continuousWithinAt
  have h1 : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := (hc 1 one_ne_zero).continuousWithinAt
  let u := extendFrom (Ioo (0 : ℝ) 1) f
  have hu : ContinuousOn u (Icc 0 1) :=
    continuousOn_Icc_extendFrom_Ioo hf (tendsto_reciprocal_decay c t ht) h1
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hu
  have hbeta : IntegrableOn (fun x : ℝ => (1 - x) ^ b) (Ioo 0 1) := by
    apply (integrableOn_jacobiWeight (a := 0) (by norm_num) hb).congr_fun _ measurableSet_Ioo
    intro x _
    simp [jacobiWeight, Real.rpow_zero]
  have hm : Measurable (jacobiReciprocalKernel c b t) :=
    ((measurable_id.pow_const c).mul ((measurable_const.sub measurable_id).pow_const b)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.div measurable_id))
  apply (hbeta.const_mul C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hU : u x = f x := extendFrom_eq (subset_closure hx) (hf x hx)
  have hB : f x ≤ C := hU ▸ hC (mem_image_of_mem _ (Ioo_subset_Icc_self hx))
  have hz : 0 ≤ (1 - x) ^ b := Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _
  have hF : 0 ≤ f x := mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_pos _).le
  rw [show jacobiReciprocalKernel c b t x = f x * (1 - x) ^ b by unfold jacobiReciprocalKernel f; ring,
    Real.norm_of_nonneg (mul_nonneg hF hz)]
  exact mul_le_mul_of_nonneg_right hB hz

/-- The standard Tricomi integral is absolutely integrable on its positive-shape domain. -/
theorem integrableOn_tricomiKernel {A B t : ℝ} (hA : 0 < A)
    (ht : 0 < t ∨ t = 0 ∧ B < 1) : IntegrableOn (tricomiKernel A B t) (Ioi 0) := by
  have hb : -1 < A - 1 := by linarith
  have hF : IntegrableOn (jacobiReciprocalKernel (-B) (A - 1) t) (Ioo 0 1) := by
    rcases ht with ht | ⟨rfl, hB⟩
    · exact integrableOn_jacobiReciprocalKernel (-B) hb ht
    · apply (integrableOn_jacobiWeight (a := -B) (b := A - 1) (by linarith) hb).congr_fun _ measurableSet_Ioo
      intro x _
      simp [jacobiReciprocalKernel, jacobiWeight, Real.rpow_eq_pow]
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    ratioMap_hasDerivWithinAt ratioMap_injOn (jacobiReciprocalKernel (-B) (A - 1) t)
  rw [ratioMap_image] at he
  have htrans := (he.mp hF).congr_fun (fun y hy => ratioMap_transform (-B) (A - 1) t y hy) measurableSet_Ioi
  have hproper : IntegrableOn (fun y => Real.exp (-t) * tricomiKernel A B t y) (Ioi 0) := by
    simpa only [sub_add_cancel, neg_neg] using htrans
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_ne_zero (-t))) _).mp hproper

/-- The single-entry Jacobi-to-Tricomi formula, including its Gamma factor. -/
theorem integral_jacobiReciprocalKernel_eq_tricomi (c b t : ℝ) (hb : -1 < b) :
    (∫ x in Ioo (0 : ℝ) 1, jacobiReciprocalKernel c b t x) =
      Real.exp (-t) * Real.Gamma (b + 1) * tricomiU (b + 1) (-c) t := by
  rw [integral_jacobiReciprocalKernel_eq_tricomiKernel, tricomiU]
  have hΓ : Real.Gamma (b + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith : 0 < b + 1)).ne'
  field_simp

/-- Every entry used in (18) is a proper standard Tricomi integral,
including zero time in the full Jacobi shape range. -/
theorem integrableOn_tricomiHankel_entry (a b t : ℝ) (ha : -1 < a) (hb : -1 < b)
    (ht : 0 ≤ t) (i j : ℕ) :
    IntegrableOn (tricomiKernel (b + 1) (-a - (i : ℝ) - (j : ℝ)) t) (Ioi 0) := by
  apply integrableOn_tricomiKernel (by linarith : 0 < b + 1)
  rcases ht.eq_or_lt with he | hp
  · exact Or.inr ⟨he.symm, by linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]⟩
  · exact Or.inl hp

/-- The Tricomi Hankel determinant, with indices starting at zero. -/
def tricomiHankel (N : ℕ) (a b t : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin N => tricomiU (b + 1) (-a - (i.val : ℝ) - (j.val : ℝ)) t).det

private theorem cast_rev {N : ℕ} (i : Fin N) : (i.rev.val : ℝ) = (N : ℝ) - 1 - i.val := by
  have hn : i.rev.val + 1 + i.val = N := by rw [Fin.val_rev]; omega
  have h := congrArg (fun k : ℕ => (k : ℝ)) hn
  push_cast at h
  linarith

/-- Simultaneous reversal of rows and columns gives the stated zero-based Tricomi indices.
The two permutation signs cancel before the common Gamma and exponential factors are extracted. -/
theorem jacobiShiftedHankel_eq_tricomi (N : ℕ) (a : ℝ) {b : ℝ} (hb : -1 < b) (t : ℝ) :
    jacobiShiftedHankel N a b t (fun _ => 0) =
      Real.exp (-(N : ℝ) * t) * Real.Gamma (b + 1) ^ N * tricomiHankel N a b t := by
  let H : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => jacobiHankelEntry N a b (i.val + j.val) t
  let c : ℝ := Real.exp (-t) * Real.Gamma (b + 1)
  have hM : H.submatrix Fin.revPerm Fin.revPerm =
      c • Matrix.of (fun i j : Fin N => tricomiU (b + 1) (-a - (i.val : ℝ) - (j.val : ℝ)) t) := by
    ext i j
    change jacobiHankelEntry N a b (i.rev.val + j.rev.val) t =
      c * tricomiU (b + 1) (-a - (i.val : ℝ) - (j.val : ℝ)) t
    unfold jacobiHankelEntry
    push_cast
    rw [cast_rev i, cast_rev j,
      show a + 2 * (N : ℝ) - 2 - ((N : ℝ) - 1 - i.val + ((N : ℝ) - 1 - j.val)) =
        a + (i.val : ℝ) + (j.val : ℝ) by ring]
    change (∫ x in Ioo (0 : ℝ) 1, jacobiReciprocalKernel (a + (i.val : ℝ) + (j.val : ℝ)) b t x) = _
    rw [integral_jacobiReciprocalKernel_eq_tricomi _ _ _ hb,
      show -(a + (i.val : ℝ) + (j.val : ℝ)) = -a - (i.val : ℝ) - (j.val : ℝ) by ring]
  have hdet : H.det = c ^ N * tricomiHankel N a b t := by
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm H, hM, Matrix.det_smul]
    simp only [Fintype.card_fin, tricomiHankel]
  change H.det = _
  rw [hdet]
  dsimp [c]
  rw [mul_pow, ← Real.exp_nat_mul,
    show (N : ℝ) * (-t) = -(N : ℝ) * t by ring]

/-- Equation (18), with the ordered Jacobi normalizer and its complete scalar prefactor. -/
theorem jacobiLaplace_eq_tricomiHankel (N : ℕ) (a b t : ℝ) (hN : 0 < N)
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) :
    (∫ x, Real.exp (-t * finitePowerSum 1 x) ∂jacobiLaw N a b) =
      (Real.exp (-(N : ℝ) * t) * Real.Gamma (b + 1) ^ N / jacobiNormalization N a b) *
        tricomiHankel N a b t := by
  let m : Fin 0 → ℕ := fun _ => 0
  have hweight : (insertionWeight m : ℝ) - 1 < a := by
    simpa only [insertionWeight, Fin.sum_univ_zero, Nat.cast_zero, zero_sub] using ha
  have h4 := proposition4_1 N 0 a b m hN hb hweight
  have h := (h4.2 t ht).2
  simp only [Fin.prod_univ_zero, mul_one, jacobiMixedHankel_empty] at h
  rw [jacobiShiftedHankel_zero_eq_jacobiNormalization N ha hb,
    jacobiShiftedHankel_eq_tricomi N a hb t] at h
  rw [h]
  ring

end

end PainleveOrthogonalSymplectic
