module
public import SineBetaBKT.ForresterEndpointReduction
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! Independent local rectangle-ray factors. No global contour deformation is
asserted here. The coordinates on both vertical rays are positive heights. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Selberg.Contour.Rays
open Corners

def leftPoint (y : ℝ) : ℂ := Complex.I*(y:ℂ)
def rightPoint (v : ℝ) : ℂ := 1+Complex.I*(v:ℂ)

def clusterPower {n : ℕ} (α γ : ℝ) (u : Fin n → ℝ) : ℝ :=
  (∏ i, (u i)^(α-1))*(∏ i, ∏ j ∈ Finset.univ.filter (i < ·), |u i-u j|^γ)

def clusterPhase (z : ℂ) (α γ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.log z*(α:ℂ))^n * Complex.exp (Complex.log z*(γ:ℂ))^(n.choose 2)

/-- The origin factor and tangent of one vertical cluster, including every
oriented internal gap. The sign z is I on the left and −I on the right. -/
def verticalCluster {n : ℕ} (z : ℂ) (α γ : ℝ) (u : Fin n → ℝ) : ℂ :=
  (∏ i, (z*(u i:ℂ))^((α-1:ℝ):ℂ)*z)*
    (∏ i, ∏ j ∈ Finset.univ.filter (i < ·), (z*((|u i-u j|:ℝ):ℂ))^(γ:ℂ))

/-- The opposite endpoint factors and all cross-cluster gaps. -/
def oppositeFactor {l k : ℕ} (α γ : ℝ) (v : RayCoordinates l k) : ℂ :=
  (∏ i, (1-Complex.I*(v.1 i:ℂ))^((α-1:ℝ):ℂ))*
    (∏ j, (1+Complex.I*(v.2 j:ℂ))^((α-1:ℝ):ℂ))*
    (∏ i, ∏ j, (1+Complex.I*((v.2 j-v.1 i:ℝ):ℂ))^(γ:ℂ))

/-- Concrete rectangle-ray product with tangents I and −I. -/
def rectangleRayFactor {l k : ℕ} (α γ : ℝ) (v : RayCoordinates l k) : ℂ :=
  verticalCluster Complex.I α γ v.1 * verticalCluster (-Complex.I) α γ v.2 * oppositeFactor α γ v

/-- Actual centered exponential evaluated at the two vertical endpoint rays. -/
def rectangleRayExponential {l k : ℕ} (m : ℕ) (x : ℝ) (v : RayCoordinates l k) : ℂ :=
  Complex.exp (Complex.I*(x:ℂ)*((∑ i, leftPoint (v.1 i))+(∑ j, rightPoint (v.2 j))-(m:ℂ)))

def rectangleRayPrimitive {l k : ℕ} (m : ℕ) (x : ℝ) (v : RayCoordinates l k) : ℂ :=
  rectangleRayExponential m x v * rectangleRayFactor (1/(m:ℝ)) (2/(m:ℝ)) v

/-- Principal powers factor along a fixed nonzero ray and positive radii. -/
theorem ray_cpow_pos (z : ℂ) (hz : z ≠ 0) (a : ℝ) {y : ℝ} (hy : 0 < y) :
    (z*(y:ℂ))^(a:ℂ) = Complex.exp (Complex.log z*(a:ℂ))*((y^a:ℝ):ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz (Complex.ofReal_ne_zero.mpr hy.ne')),
    Complex.log_mul_ofReal y hy z hz,add_mul,Complex.exp_add]
  rw [Real.rpow_def_of_pos hy,Complex.ofReal_exp,Complex.ofReal_mul]
  ring

/-- Zero radii are permitted for the positive internal-gap exponent. -/
theorem ray_cpow_nonneg (z : ℂ) (hz : z ≠ 0) {a y : ℝ} (ha : a ≠ 0) (hy : 0 ≤ y) :
    (z*(y:ℂ))^(a:ℂ) = Complex.exp (Complex.log z*(a:ℂ))*((y^a:ℝ):ℂ) := by
  rcases eq_or_lt_of_le hy with h | h
  · rw [← h]
    simp [Real.zero_rpow ha,Complex.zero_cpow (Complex.ofReal_ne_zero.mpr ha)]
  · exact ray_cpow_pos z hz a h

theorem ray_endpoint_factor (z : ℂ) (hz : z ≠ 0) (α : ℝ) {y : ℝ} (hy : 0 < y) :
    (z*(y:ℂ))^((α-1:ℝ):ℂ)*z = Complex.exp (Complex.log z*(α:ℂ))*((y^(α-1):ℝ):ℂ) := by
  rw [ray_cpow_pos z hz _ hy]
  have he : Complex.exp (Complex.log z*((α-1:ℝ):ℂ))*z = Complex.exp (Complex.log z*(α:ℂ)) := by
    conv_lhs => arg 2; rw [← Complex.exp_log hz]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination ((y^(α-1):ℝ):ℂ)*he

/-- Count all strictly ordered internal gaps once. -/
theorem prod_pairs_const (n : ℕ) {M : Type*} [CommMonoid M] (c : M) :
    (∏ i : Fin n, ∏ _j ∈ Finset.univ.filter (i < ·), c) = c^(n.choose 2) := by
  have hp : (∏ i : Fin n, ∏ _j ∈ Finset.univ.filter (i < ·), c) =
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2), c := by
    simp only [Finset.prod_filter,Finset.prod_product]
  rw [hp,Finset.prod_const,Finset.card_product_filter_lt,Finset.card_univ,Fintype.card_fin]

/-- All principal-power phases are explicit; the rest is the real homogeneous
weight, including zero internal gaps. -/
theorem verticalCluster_factor {n : ℕ} (z : ℂ) (hz : z ≠ 0) (α : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i) :
    verticalCluster z α γ u = clusterPhase z α γ n*(clusterPower α γ u:ℂ) := by
  unfold verticalCluster clusterPhase clusterPower
  simp_rw [ray_endpoint_factor z hz α (hu _),ray_cpow_nonneg z hz hγ (abs_nonneg _)]
  simp_rw [Finset.prod_mul_distrib]
  rw [prod_pairs_const]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  push_cast
  ring

theorem rectangleRayExponential_eq {l k : ℕ} (m : ℕ) (x : ℝ) (v : RayCoordinates l k) :
    rectangleRayExponential m x v = cornerPhase m k x *
      (Real.exp (-x*((∑ i, v.1 i)+(∑ j, v.2 j))):ℂ) := by
  unfold rectangleRayExponential leftPoint rightPoint cornerPhase
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,← Complex.ofReal_sum]
  push_cast
  linear_combination ((∑ i, (v.1 i:ℂ))+(∑ j, (v.2 j:ℂ)))*(x:ℂ)*Complex.I_sq

/-- The two homogeneous real clusters before exponential decay. -/
def homogeneousWeight {l k : ℕ} (α γ : ℝ) (v : RayCoordinates l k) : ℝ :=
  clusterPower α γ v.1*clusterPower α γ v.2

theorem clusterPhase_eq (z : ℂ) (α γ : ℝ) (n : ℕ) :
    clusterPhase z α γ n = Complex.exp (Complex.log z*(((n:ℝ)*α+(n.choose 2:ℝ)*γ):ℂ)) := by
  unfold clusterPhase
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem clusterDegree (m n : ℕ) :
    (n:ℝ)*(1/(m:ℝ))+(n.choose 2:ℝ)*(2/(m:ℝ)) = (n:ℝ)^2/(m:ℝ) := by
  rw [Nat.cast_choose_two]
  ring

/-- The combined endpoint and internal-gap phases cancel at every integer
corner; tangents I and −I are included in clusterPhase. -/
theorem rectangle_phase_eq_one {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2*m) :
    clusterPhase Complex.I (1/(m:ℝ)) (2/(m:ℝ)) (2*m-k)*
      clusterPhase (-Complex.I) (1/(m:ℝ)) (2/(m:ℝ)) k = 1 := by
  have hd (n : ℕ) : (n:ℂ)*(1/(m:ℂ))+(n.choose 2:ℂ)*(2/(m:ℂ)) = (n:ℂ)^2/(m:ℂ) := by
    rw [Nat.cast_choose_two]; ring
  rw [clusterPhase_eq,clusterPhase_eq]
  push_cast
  rw [hd,hd,Complex.log_I,Complex.log_neg_I,← Complex.exp_add]
  convert wick_phase_eq_one hm (k:ℤ) using 1
  congr 1
  unfold phaseDifference
  rw [Nat.cast_sub hk]
  push_cast
  ring

/-- Exact rectangle factorization: all nontrivial powers left after removing
positive real powers are the existing rayAmplitude. -/
theorem rectangleRayFactor_eq {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2*m)
    (v : RayCoordinates (2*m-k) k) (hl : ∀ i, 0 < v.1 i) (hr : ∀ j, 0 < v.2 j) :
    rectangleRayFactor (1/(m:ℝ)) (2/(m:ℝ)) v =
      rayAmplitude (1/(m:ℝ)) (2/(m:ℝ)) v*
        ((homogeneousWeight (1/(m:ℝ)) (2/(m:ℝ)) v:ℝ):ℂ) := by
  have hγ : (2:ℝ)/(m:ℝ) ≠ 0 := by positivity
  unfold rectangleRayFactor
  rw [verticalCluster_factor Complex.I Complex.I_ne_zero _ hγ _ hl,
    verticalCluster_factor (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) _ hγ _ hr]
  have hp := rectangle_phase_eq_one hm hk
  have ho : oppositeFactor (1/(m:ℝ)) (2/(m:ℝ)) v = rayAmplitude (1/(m:ℝ)) (2/(m:ℝ)) v := rfl
  rw [ho]
  unfold homogeneousWeight
  push_cast
  linear_combination (rayAmplitude (1/(m:ℝ)) (2/(m:ℝ)) v)*
    ((clusterPower (1/(m:ℝ)) (2/(m:ℝ)) v.1:ℝ):ℂ)*
    ((clusterPower (1/(m:ℝ)) (2/(m:ℝ)) v.2:ℝ):ℂ)*hp

theorem laguerreWeight_eq {n : ℕ} (α γ : ℝ) (u : Fin n → ℝ) :
    laguerreWeight α γ u = Real.exp (-(∑ i, u i))*clusterPower α γ u := by
  unfold laguerreWeight clusterPower
  rw [Finset.prod_mul_distrib,← Real.exp_sum]
  simp only [← Finset.sum_neg_distrib]
  ring

/-- The concrete local primitive is exactly the existing amplitude times the
real homogeneous weight and the decaying exponential. -/
theorem rectangleRayPrimitive_eq {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2*m) (x : ℝ)
    (v : RayCoordinates (2*m-k) k) (hl : ∀ i, 0 < v.1 i) (hr : ∀ j, 0 < v.2 j) :
    rectangleRayPrimitive m x v = cornerPhase m k x*
      rayAmplitude (1/(m:ℝ)) (2/(m:ℝ)) v*
      ((Real.exp (-x*((∑ i, v.1 i)+(∑ j, v.2 j)))*
        homogeneousWeight (1/(m:ℝ)) (2/(m:ℝ)) v:ℝ):ℂ) := by
  unfold rectangleRayPrimitive
  rw [rectangleRayExponential_eq,rectangleRayFactor_eq hm hk v hl hr]
  push_cast
  ring

def leftEndpointFactor (α y : ℝ) : ℂ :=
  (leftPoint y)^((α-1:ℝ):ℂ)*(1-leftPoint y)^((α-1:ℝ):ℂ)*Complex.I

def rightEndpointFactor (α v : ℝ) : ℂ :=
  (rightPoint v)^((α-1:ℝ):ℂ)*(1-rightPoint v)^((α-1:ℝ):ℂ)*(-Complex.I)

/-- Raw local factor in the original per-endpoint notation, before any phase
or homogeneity has been extracted. -/
theorem rectangleRayFactor_expanded {l k : ℕ} (α γ : ℝ) (v : RayCoordinates l k) :
    rectangleRayFactor α γ v =
      (∏ i, leftEndpointFactor α (v.1 i))*(∏ j, rightEndpointFactor α (v.2 j))*
      (∏ i, ∏ j ∈ Finset.univ.filter (i < ·), (Complex.I*((|v.1 i-v.1 j|:ℝ):ℂ))^(γ:ℂ))*
      (∏ i, ∏ j ∈ Finset.univ.filter (i < ·), ((-Complex.I)*((|v.2 i-v.2 j|:ℝ):ℂ))^(γ:ℂ))*
      (∏ i, ∏ j, (rightPoint (v.2 j)-leftPoint (v.1 i))^(γ:ℂ)) := by
  have hr (y : ℝ) : 1-rightPoint y = (-Complex.I)*(y:ℂ) := by unfold rightPoint;ring
  have hc (y z : ℝ) : rightPoint z-leftPoint y = 1+Complex.I*((z-y:ℝ):ℂ) := by
    unfold rightPoint leftPoint
    push_cast
    ring
  unfold leftEndpointFactor rightEndpointFactor
  simp_rw [hr,hc]
  unfold rectangleRayFactor verticalCluster oppositeFactor leftPoint rightPoint
  simp_rw [Finset.prod_mul_distrib]
  ring

end SineBetaBKT.Selberg.Contour.Rays
