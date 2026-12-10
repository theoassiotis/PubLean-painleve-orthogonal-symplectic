module

public import SineBetaBKT.EndpointRayAmplitude
public import SineBetaBKT.SelbergCornerNormalization

/-! Reduction of the endpoint expansion to deformation of the original
ordered cube and suppression of the connecting contour contributions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Corners

/-- Centered phase after choosing k variables at the right endpoint. -/
def cornerPhase (m k : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((((k:ℝ)-(m:ℝ))*x:ℝ):ℂ))

/-- Sum of the actual local two-ray integrals with binomial multiplicity.
The constant Wick phases cancel at every integer corner. -/
def rotatedEndpointSum (m : ℕ) (R x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2*m+1), ((2*m).choose k:ℝ) *
    (cornerPhase m k x * rotatedRayIntegral (l := 2*m-k) (k := k) (1/(m:ℝ)) (2/(m:ℝ)) R x).re *
      x^(-decayExponent m k)

/-- Exact remaining contour statement. The difference contains the
connecting-contour contributions and the contour deformation limits. -/
def HasRotatedCornerDecomposition : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ R : ℝ, 0 < R ∧
    (fun x : ℝ => evenProfile m x-(profileCoefficient m/normalization m)*rotatedEndpointSum m R x)
      =o[atTop] (fun x : ℝ => x^(-(2/(m:ℝ))))

/-- Endpoint mass evaluation, kept independent of contour deformation. -/
def HasLaguerreEndpointMasses : Prop :=
  ∀ m : ℕ, 0 < m → ∀ n : ℕ,
    (∫ u in positiveOrthant n,
      laguerreWeight (n := n) (1/(m:ℝ)) (2/(m:ℝ)) u ∂laguerreProductVolume n) = laguerreProduct m n

private theorem signed_corner_error {m : ℕ} (hm : 0 < m) (k : ℕ) {R p : ℝ}
    (hR : 0 < R) (hp : p < 1) (hMass : HasLaguerreEndpointMasses) :
    (fun x : ℝ => ((2*m).choose k:ℝ) *
      (cornerPhase m k x * rotatedRayIntegral (l := 2*m-k) (k := k)
        (1/(m:ℝ)) (2/(m:ℝ)) R x).re * x^(-decayExponent m k) -
      cornerAmplitude m k * Real.cos (((k:ℝ)-(m:ℝ))*x) * x^(-decayExponent m k))
        =o[atTop] (fun x : ℝ => x^(-p)) := by
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hγ : (2:ℝ)/(m:ℝ) ≤ 2 := (div_le_iff₀ hmR).mpr (by linarith)
  let T := rotatedRayIntegral (l := 2*m-k) (k := k) (1/(m:ℝ)) (2/(m:ℝ)) R
  let C : ℝ := laguerreProduct m (2*m-k)*laguerreProduct m k
  have h : (fun x => T x-(C:ℂ)) =o[atTop] (fun x : ℝ => x^(-p)) := by
    have hh := rotatedRayIntegral_isLittleO (l := 2*m-k) (k := k)
      (one_div_pos.mpr hmR) (div_nonneg (by norm_num) hmR.le) hγ hR hp
    simpa only [hMass m hm, T, C] using hh
  have hsmall : (fun x : ℝ => (cornerPhase m k x*(T x-(C:ℂ))).re*x^(-decayExponent m k))
        =o[atTop] (fun x : ℝ => x^(-p)) := by
    refine isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [h.bound hc, eventually_ge_atTop (1:ℝ)] with x hx hx1
    have hdecay : 0 ≤ decayExponent m k := by rw [decayExponent_eq hm]; positivity
    have hpow : ‖x^(-decayExponent m k)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr hdecay)
    have hphase : ‖cornerPhase m k x‖ = 1 := by simp [cornerPhase, Complex.norm_exp, Complex.mul_re]
    refine (le_trans ?_ hx)
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hpow).trans ?_
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hphase, one_mul])
  have hscaled := hsmall.const_mul_left ((2*m).choose k:ℝ)
  refine hscaled.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  have hre : (cornerPhase m k x).re = Real.cos (((k:ℝ)-(m:ℝ))*x) := by
    simp [cornerPhase, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hconst : (cornerPhase m k x*(C:ℂ)).re = Real.cos (((k:ℝ)-(m:ℝ))*x)*C := by
    simp [Complex.mul_re, hre]
  change ((2*m).choose k:ℝ)*((cornerPhase m k x*(T x-(C:ℂ))).re*x^(-decayExponent m k)) =
    ((2*m).choose k:ℝ)*(cornerPhase m k x*T x).re*x^(-decayExponent m k) -
      cornerAmplitude m k*Real.cos (((k:ℝ)-(m:ℝ))*x)*x^(-decayExponent m k)
  rw [mul_sub, Complex.sub_re, hconst]
  dsimp only [C, cornerAmplitude]
  ring

/-- Local contour reduction and real Selberg masses imply the exact corner
expansion, with the error measured against the power-law envelope. -/
theorem endpoint_expansion_of_rotated_corners (hRot : HasRotatedCornerDecomposition)
    (hMass : HasLaguerreEndpointMasses) : HasEndpointCornerExpansion := by
  intro m hm
  have hm0 : 0 < m := by omega
  have hp : (2:ℝ)/(m:ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hm0)).mpr (by exact_mod_cast (show 2<m by omega))
  obtain ⟨R, hR, hprofile⟩ := hRot m hm
  have hsum := IsLittleO.sum (s := Finset.range (2*m+1))
    (fun k _ => signed_corner_error hm0 k hR hp hMass)
  have hrem : (fun x : ℝ => rotatedEndpointSum m R x-endpointSeries m x)
      =o[atTop] (fun x : ℝ => x^(-(2/(m:ℝ)))) := by
    refine hsum.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    simp only [Finset.sum_apply, Finset.sum_sub_distrib, rotatedEndpointSum, endpointSeries]
  have h := hprofile.add (hrem.const_mul_left (profileCoefficient m/normalization m))
  refine h.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  dsimp only
  ring

end SineBetaBKT.Selberg.Corners
