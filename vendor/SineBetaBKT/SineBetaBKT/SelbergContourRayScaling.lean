module
public import SineBetaBKT.SelbergContourRayAlgebra
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! Exact local finite-box scaling of the concrete rectangle rays. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Selberg.Contour.Rays
open Corners

def rayVolume (l k : ℕ) : Measure (RayCoordinates l k) :=
  (laguerreProductVolume l).prod (laguerreProductVolume k)

def rayOrthant (l k : ℕ) : Set (RayCoordinates l k) := positiveOrthant l ×ˢ positiveOrthant k

instance rayVolume_haar (l k : ℕ) : (rayVolume l k).IsAddHaarMeasure := by
  unfold rayVolume laguerreProductVolume
  infer_instance

theorem rayMeasure_eq (l k : ℕ) : rayMeasure l k = (rayVolume l k).restrict (rayOrthant l k) := by
  let (n : ℕ) : SigmaFinite (laguerreProductVolume n) := by unfold laguerreProductVolume; infer_instance
  exact Measure.prod_restrict _ _

theorem measurableSet_rayOrthant (l k : ℕ) : MeasurableSet (rayOrthant l k) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)).prod
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ioi))

theorem mem_rayOrthant {l k : ℕ} (v : RayCoordinates l k) :
    v ∈ rayOrthant l k ↔ (∀ i, 0 < v.1 i) ∧ (∀ j, 0 < v.2 j) := by
  simp [rayOrthant,positiveOrthant]

theorem smul_mem_rayOrthant {l k : ℕ} {c : ℝ} (hc : 0 < c) (v : RayCoordinates l k) :
    c • v ∈ rayOrthant l k ↔ v ∈ rayOrthant l k := by
  simp only [mem_rayOrthant,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
    mul_pos_iff_of_pos_left hc]

theorem finrank_rayCoordinates (l k : ℕ) : Module.finrank ℝ (RayCoordinates l k) = l+k := by
  simp [RayCoordinates,Module.finrank_prod]

/-- Finite-product Lebesgue scaling on the positive orthant. -/
theorem integral_ray_comp_inv_smul {l k : ℕ} {x : ℝ} (hx : 0 < x)
    (f : RayCoordinates l k → ℂ) :
    (∫ v, f (x⁻¹ • v) ∂rayMeasure l k) = (x^(l+k):ℂ)*(∫ v, f v ∂rayMeasure l k) := by
  rw [rayMeasure_eq,← integral_indicator (measurableSet_rayOrthant l k),
    ← integral_indicator (measurableSet_rayOrthant l k)]
  have he : (rayOrthant l k).indicator (fun v => f (x⁻¹ • v)) =
      (fun v => (rayOrthant l k).indicator f (x⁻¹ • v)) := by
    funext v
    by_cases hv : v ∈ rayOrthant l k
    · rw [indicator_of_mem hv,indicator_of_mem ((smul_mem_rayOrthant (inv_pos.mpr hx) v).2 hv)]
    · rw [indicator_of_notMem hv,indicator_of_notMem (fun h => hv ((smul_mem_rayOrthant (inv_pos.mpr hx) v).1 h))]
  rw [he]
  change (∫ v, (rayOrthant l k).indicator f (x⁻¹ • v) ∂rayVolume l k) = _
  simpa only [finrank_rayCoordinates,Complex.real_smul,Complex.ofReal_pow] using
    (Measure.integral_comp_inv_smul_of_nonneg (rayVolume l k) (f := (rayOrthant l k).indicator f) hx.le)

def clusterHomogeneityDegree (α γ : ℝ) (n : ℕ) : ℝ := (n:ℝ)*(α-1)+(n.choose 2:ℝ)*γ

def homogeneousDegree (α γ : ℝ) (l k : ℕ) : ℝ := clusterHomogeneityDegree α γ l+clusterHomogeneityDegree α γ k

/-- Homogeneity of the real cluster before its exponential factor. -/
theorem clusterPower_smul {n : ℕ} (α γ : ℝ) {c : ℝ} (hc : 0 < c)
    (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    clusterPower α γ (c • u) = c^(clusterHomogeneityDegree α γ n)*clusterPower α γ u := by
  have hg i j : |c*u i-c*u j| = c*|u i-u j| := by rw [← mul_sub,abs_mul,abs_of_pos hc]
  unfold clusterPower
  simp only [Pi.smul_apply,smul_eq_mul]
  simp_rw [Real.mul_rpow hc.le (hu _),hg,Real.mul_rpow hc.le (abs_nonneg _)]
  simp_rw [Finset.prod_mul_distrib]
  rw [prod_pairs_const]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← Real.rpow_mul_natCast hc.le,← Real.rpow_mul_natCast hc.le]
  unfold clusterHomogeneityDegree
  rw [Real.rpow_add hc]
  ring_nf

/-- Total local homogeneity before the dimension factor from Lebesgue measure. -/
theorem homogeneousWeight_smul {l k : ℕ} (α γ : ℝ) {c : ℝ} (hc : 0 < c)
    (v : RayCoordinates l k) (hv : v ∈ rayOrthant l k) :
    homogeneousWeight α γ (c • v) = c^(homogeneousDegree α γ l k)*homogeneousWeight α γ v := by
  have hp := (mem_rayOrthant v).1 hv
  unfold homogeneousWeight homogeneousDegree
  rw [Prod.smul_fst,Prod.smul_snd,clusterPower_smul α γ hc _ (fun i => (hp.1 i).le),
    clusterPower_smul α γ hc _ (fun j => (hp.2 j).le),Real.rpow_add hc]
  ring

/-- The power of x after including the l+k-dimensional Jacobian is exactly
rawExponent m k. -/
theorem homogeneousDegree_eq {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2*m) :
    homogeneousDegree (1/(m:ℝ)) (2/(m:ℝ)) (2*m-k) k+(2*m:ℕ) = rawExponent m (k:ℤ) := by
  unfold homogeneousDegree clusterHomogeneityDegree rawExponent
  rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub hk]
  push_cast
  have hmr : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

/-- The product Laguerre weight is the exponential times the real homogeneous
cluster factor. -/
theorem rayWeight_eq {l k : ℕ} (α γ : ℝ) (v : RayCoordinates l k) :
    rayWeight α γ v = ((Real.exp (-((∑ i, v.1 i)+(∑ j, v.2 j)))*homogeneousWeight α γ v:ℝ):ℂ) := by
  unfold rayWeight homogeneousWeight
  rw [laguerreWeight_eq,laguerreWeight_eq]
  congr 1
  rw [neg_add,Real.exp_add]
  ring

/-- The exact pointwise rescaling, before the Lebesgue Jacobian. -/
theorem rectangleRayPrimitive_scaled {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2*m) {x : ℝ} (hx : 0 < x)
    (v : RayCoordinates (2*m-k) k) (hv : v ∈ rayOrthant (2*m-k) k) :
    rectangleRayPrimitive m x (x⁻¹ • v) =
      cornerPhase m k x*rayAmplitude (1/(m:ℝ)) (2/(m:ℝ)) (x⁻¹ • v)*
        rayWeight (1/(m:ℝ)) (2/(m:ℝ)) v*
          ((x^(-homogeneousDegree (1/(m:ℝ)) (2/(m:ℝ)) (2*m-k) k):ℝ):ℂ) := by
  have hp := (mem_rayOrthant v).1 hv
  have hs := (mem_rayOrthant (x⁻¹ • v)).1 ((smul_mem_rayOrthant (inv_pos.mpr hx) v).2 hv)
  rw [rectangleRayPrimitive_eq hm hk x _ hs.1 hs.2,
    homogeneousWeight_smul _ _ (inv_pos.mpr hx) v hv,
    Real.inv_rpow hx.le,← Real.rpow_neg hx.le,rayWeight_eq]
  have hsum : x*((∑ i, (x⁻¹ • v).1 i)+(∑ j, (x⁻¹ • v).2 j)) = (∑ i, v.1 i)+(∑ j, v.2 j) := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    field_simp
  rw [neg_mul,hsum]
  push_cast
  ring

/-- The norm cutoff in the finite positive box scales to radius x. -/
theorem scaled_cutoff {l k : ℕ} {x : ℝ} (hx : 0 < x) (v : RayCoordinates l k) :
    ‖x⁻¹ • v‖ ≤ 1 ↔ ‖v‖ ≤ x := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hx).le,← div_eq_inv_mul]
  simpa using (div_le_iff₀ hx : ‖v‖/x ≤ 1 ↔ ‖v‖ ≤ 1*x)

/-- The concrete local rectangle primitive integrated over positive heights
at most one. The orthant is in rayMeasure and the upper box is a norm cutoff. -/
def localRayIntegral (m k : ℕ) (x : ℝ) : ℂ :=
  ∫ v : RayCoordinates (2*m-k) k,
    {v | ‖v‖ ≤ 1}.indicator (rectangleRayPrimitive m x) v ∂rayMeasure (2*m-k) k

/-- Exact finite-box scaling to the existing R=1 rotated ray integral. -/
theorem localRayIntegral_eq {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2*m) {x : ℝ} (hx : 0 < x) :
    localRayIntegral m k x = cornerPhase m k x*
      rotatedRayIntegral (l := 2*m-k) (k := k) (1/(m:ℝ)) (2/(m:ℝ)) 1 x*
        ((x^(-rawExponent m (k:ℤ)):ℝ):ℂ) := by
  let f : RayCoordinates (2*m-k) k → ℂ :=
    {v | ‖v‖ ≤ 1}.indicator (rectangleRayPrimitive m x)
  have hscale := integral_ray_comp_inv_smul hx f
  have hdim : 2*m-k+k = 2*m := by omega
  rw [hdim] at hscale
  have hInt : (∫ v, f (x⁻¹ • v) ∂rayMeasure (2*m-k) k) =
      cornerPhase m k x*rotatedRayIntegral (l := 2*m-k) (k := k)
        (1/(m:ℝ)) (2/(m:ℝ)) 1 x*
        ((x^(-homogeneousDegree (1/(m:ℝ)) (2/(m:ℝ)) (2*m-k) k):ℝ):ℂ) := by
    unfold rotatedRayIntegral EndpointLaplace.scaledIntegral
    rw [← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae
    rw [rayMeasure_eq]
    filter_upwards [ae_restrict_mem (measurableSet_rayOrthant (2*m-k) k)] with v hv
    simp only [id_eq,one_mul]
    change (if ‖x⁻¹ • v‖ ≤ 1 then rectangleRayPrimitive m x (x⁻¹ • v) else 0) =
      cornerPhase m k x*(if ‖v‖ ≤ x then
        rayAmplitude (1/(m:ℝ)) (2/(m:ℝ)) (x⁻¹ • v)*rayWeight (1/(m:ℝ)) (2/(m:ℝ)) v else 0)*
        ((x^(-homogeneousDegree (1/(m:ℝ)) (2/(m:ℝ)) (2*m-k) k):ℝ):ℂ)
    by_cases hcut : ‖v‖ ≤ x
    · have hs : ‖x⁻¹ • v‖ ≤ 1 := (scaled_cutoff hx v).2 hcut
      rw [ite_eq_left hs,ite_eq_left hcut,rectangleRayPrimitive_scaled hm hk hx v hv]
      ring
    · have hs : ¬‖x⁻¹ • v‖ ≤ 1 := fun h => hcut ((scaled_cutoff hx v).1 h)
      rw [ite_eq_right hs,ite_eq_right hcut,mul_zero,zero_mul]
  rw [hInt] at hscale
  have hxc : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hpow : ((x^(-rawExponent m (k:ℤ)):ℝ):ℂ)*(x:ℂ)^(2*m) =
      ((x^(-homogeneousDegree (1/(m:ℝ)) (2/(m:ℝ)) (2*m-k) k):ℝ):ℂ) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Real.rpow_natCast,← Real.rpow_add hx]
    congr 2
    have he := homogeneousDegree_eq hm hk
    push_cast at he ⊢
    linarith
  change (∫ v, f v ∂rayMeasure (2*m-k) k) = _
  apply (mul_left_cancel₀ (pow_ne_zero (2*m) hxc))
  rw [← hscale,← hpow]
  ring

/-- Explicit positive endpoint-height box (0,1]^l × (0,1]^k. -/
def positiveRayBox (l k : ℕ) : Set (RayCoordinates l k) :=
  (Set.univ.pi (fun _ => Ioc (0:ℝ) 1)) ×ˢ (Set.univ.pi (fun _ => Ioc (0:ℝ) 1))

theorem mem_positiveRayBox {l k : ℕ} (v : RayCoordinates l k) :
    v ∈ positiveRayBox l k ↔ v ∈ rayOrthant l k ∧ ‖v‖ ≤ 1 := by
  simp only [positiveRayBox,Set.mem_prod,Set.mem_univ_pi,Set.mem_Ioc]
  rw [mem_rayOrthant,Prod.norm_def,max_le_iff,
    pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1),
    pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  constructor
  · rintro ⟨hl,hr⟩
    refine ⟨⟨fun i => (hl i).1,fun j => (hr j).1⟩,?_,?_⟩
    · intro i; simpa only [Real.norm_eq_abs,abs_of_pos (hl i).1] using (hl i).2
    · intro j; simpa only [Real.norm_eq_abs,abs_of_pos (hr j).1] using (hr j).2
  · rintro ⟨⟨hl,hr⟩,hNl,hNr⟩
    refine ⟨fun i => ⟨hl i,?_⟩,fun j => ⟨hr j,?_⟩⟩
    · simpa only [Real.norm_eq_abs,abs_of_pos (hl i)] using hNl i
    · simpa only [Real.norm_eq_abs,abs_of_pos (hr j)] using hNr j

/-- The norm-cutoff notation is exactly the ordinary positive finite-box
integral with finite-product Lebesgue measure. -/
theorem localRayIntegral_eq_box (m k : ℕ) (x : ℝ) :
    localRayIntegral m k x = ∫ v in positiveRayBox (2*m-k) k,
      rectangleRayPrimitive m x v ∂rayVolume (2*m-k) k := by
  have hcut : MeasurableSet {v : RayCoordinates (2*m-k) k | ‖v‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  unfold localRayIntegral
  rw [rayMeasure_eq,integral_indicator hcut,Measure.restrict_restrict hcut]
  have he : {v : RayCoordinates (2*m-k) k | ‖v‖ ≤ 1} ∩ rayOrthant (2*m-k) k = positiveRayBox (2*m-k) k := by
    ext v
    simp only [mem_inter_iff,mem_ofPred_eq,mem_positiveRayBox,and_comm]
  rw [he]

/-- Exact local scaling in explicit finite-product positive-box notation. -/
theorem positiveBoxIntegral_eq {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2*m) {x : ℝ} (hx : 0 < x) :
    (∫ v in positiveRayBox (2*m-k) k, rectangleRayPrimitive m x v ∂rayVolume (2*m-k) k) =
      cornerPhase m k x*rotatedRayIntegral (l := 2*m-k) (k := k) (1/(m:ℝ)) (2/(m:ℝ)) 1 x*
        ((x^(-rawExponent m (k:ℤ)):ℝ):ℂ) := by
  rw [← localRayIntegral_eq_box]
  exact localRayIntegral_eq hm hk hx

/-- The profile factor x^(2m) leaves precisely decayExponent, as used in the
existing rotated endpoint sum. -/
theorem positiveBoxIntegral_profile_eq {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2*m) {x : ℝ} (hx : 0 < x) :
    ((x^(2*m):ℝ):ℂ)*(∫ v in positiveRayBox (2*m-k) k,
      rectangleRayPrimitive m x v ∂rayVolume (2*m-k) k) =
      cornerPhase m k x*rotatedRayIntegral (l := 2*m-k) (k := k) (1/(m:ℝ)) (2/(m:ℝ)) 1 x*
        ((x^(-decayExponent m (k:ℤ)):ℝ):ℂ) := by
  rw [positiveBoxIntegral_eq hm hk hx]
  have hp : ((x^(2*m):ℝ):ℂ)*((x^(-rawExponent m (k:ℤ)):ℝ):ℂ) =
      ((x^(-decayExponent m (k:ℤ)):ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,← Real.rpow_natCast,← Real.rpow_add hx]
    congr 2
    unfold decayExponent
    push_cast
    ring
  linear_combination (cornerPhase m k x*rotatedRayIntegral (l := 2*m-k) (k := k)
    (1/(m:ℝ)) (2/(m:ℝ)) 1 x)*hp

end SineBetaBKT.Selberg.Contour.Rays
