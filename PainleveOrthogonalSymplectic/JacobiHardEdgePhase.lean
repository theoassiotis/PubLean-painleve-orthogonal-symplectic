module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! The positive-cut Jacobi coordinate and the finite factor in (167). -/

open Filter Set
open scoped Topology

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The value of the conformal coordinate (98) on the upper Jacobi cut. -/
def jacobiHardEdgeCoordinate (w : ℝ) : ℝ := -4 * Real.arcsin (Real.sqrt w) ^ 2

theorem jacobiHardEdgeCoordinate_neg {w : ℝ} (hw : 0 < w) :
    jacobiHardEdgeCoordinate w < 0 := by
  unfold jacobiHardEdgeCoordinate
  exact mul_neg_of_neg_of_pos (by norm_num) (pow_pos (Real.arcsin_pos.mpr (Real.sqrt_pos.2 hw)) 2)

/-- Identity with the square of the principal logarithm of `φ₊(w)/φ(0)` in
(98) on the interior of the cut. Here `φ(0) = -1`. -/
theorem jacobiHardEdgeCoordinate_eq_log_sq {w : ℝ} (hw : 0 < w) (hw₁ : w < 1) :
    (jacobiHardEdgeCoordinate w : ℂ) =
      (Complex.log (1 - 2 * (w : ℂ) - 2 * (Real.sqrt (w * (1 - w)) : ℂ) * Complex.I)) ^ 2 := by
  let s := Real.sqrt w
  let θ := Real.arcsin s
  have hs : 0 < s := Real.sqrt_pos.2 hw
  have hs₁ : s < 1 := by dsimp [s]; exact (Real.sqrt_lt' zero_lt_one).2 (by simpa using hw₁)
  have hθ : 0 < θ := Real.arcsin_pos.mpr hs
  have hθ₁ : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hs₁
  have hs₂ : s ^ 2 = w := Real.sq_sqrt hw.le
  have hsin : Real.sin θ = s := Real.sin_arcsin (by linarith) hs₁.le
  have hcos : Real.cos θ = Real.sqrt (1 - w) := by
    change Real.cos (Real.arcsin s) = _
    rw [Real.cos_arcsin, hs₂]
  have hRe : Real.cos (-2 * θ) = 1 - 2 * w := by
    rw [show (-2 : ℝ) * θ = -(2 * θ) by ring, Real.cos_neg, Real.cos_two_mul', hsin, hs₂]
    rw [hcos, Real.sq_sqrt (sub_nonneg.mpr hw₁.le)]
    ring
  have hIm : Real.sin (-2 * θ) = -2 * Real.sqrt (w * (1 - w)) := by
    rw [show (-2 : ℝ) * θ = -(2 * θ) by ring, Real.sin_neg, Real.sin_two_mul, hsin, hcos,
      Real.sqrt_mul hw.le]
    dsimp only [s]
    ring
  let z := (-2 * (θ : ℂ)) * Complex.I
  have hExp : Complex.exp z = 1 - 2 * (w : ℂ) -
      2 * (Real.sqrt (w * (1 - w)) : ℂ) * Complex.I := by
    have hz : z = (((-2 * θ : ℝ) : ℂ)) * Complex.I := by push_cast [z]; ring
    rw [hz, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hRe, hIm]
    push_cast
    ring
  have hzIm : z.im = -2 * θ := by simp [z, Complex.mul_im, Complex.mul_re]
  rw [← hExp, Complex.log_exp (by rw [hzIm]; linarith) (by rw [hzIm]; linarith [Real.pi_pos]),
    jacobiHardEdgeCoordinate]
  push_cast
  dsimp [z, θ, s]
  ring_nf
  simp only [show Complex.I ^ 2 = -1 by rw [pow_two, Complex.I_mul_I]]
  ring

private theorem tendsto_arcsin_sub_div_cube :
    Tendsto (fun s : ℝ => (Real.arcsin s - s) / s ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  let f := fun s : ℝ => Real.arcsin s - s
  let fp := fun s : ℝ => 1 / Real.sqrt (1 - s ^ 2) - 1
  let gp := fun s : ℝ => 3 * s ^ 2
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs hs₁
    exact ⟨hs, hs₁⟩
  have hf : ∀ᶠ s : ℝ in 𝓝[>] 0, HasDerivAt f (fp s) s := by
    filter_upwards [hsmall] with s hs
    exact (Real.hasDerivAt_arcsin (by linarith [hs.1]) hs.2.ne).sub (hasDerivAt_id s)
  have hg : ∀ᶠ s : ℝ in 𝓝[>] 0, HasDerivAt (fun u : ℝ => u ^ 3) (gp s) s :=
    Eventually.of_forall fun s => by simpa [gp] using hasDerivAt_pow 3 s
  have hg₀ : ∀ᶠ s : ℝ in 𝓝[>] 0, gp s ≠ 0 := by
    filter_upwards [hsmall] with s hs
    exact (mul_pos (by norm_num) (pow_pos hs.1 2)).ne'
  have hf₀ : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hfC : Continuous f := Real.continuous_arcsin.sub continuous_id
    simpa only [f, Real.arcsin_zero, sub_zero] using
      (hfC.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hgLim : Tendsto (fun u : ℝ => u ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hgC : Continuous (fun u : ℝ => u ^ 3) := continuous_id.pow 3
    simpa using (hgC.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hrational (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : fp s / gp s =
      1 / (3 * Real.sqrt (1 - s ^ 2) * (1 + Real.sqrt (1 - s ^ 2))) := by
    let r := Real.sqrt (1 - s ^ 2)
    have hp : 0 < 1 - s ^ 2 := by nlinarith [mul_pos hs.1 (sub_pos.mpr hs.2)]
    have hr : 0 < r := Real.sqrt_pos.2 hp
    have hr₂ : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hp.le
    have hs₀ : s ≠ 0 := hs.1.ne'
    have hr₁ : 1 + r ≠ 0 := (by positivity : 0 < 1 + r).ne'
    change (1 / r - 1) / (3 * s ^ 2) = 1 / (3 * r * (1 + r))
    field_simp
    nlinarith
  have hcont : ContinuousAt (fun s : ℝ =>
       1 / (3 * Real.sqrt (1 - s ^ 2) * (1 + Real.sqrt (1 - s ^ 2)))) 0 := by
    apply ContinuousAt.div continuousAt_const
    · fun_prop
    · norm_num
  have hlim : Tendsto (fun s => fp s / gp s) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    have hc : Tendsto (fun s : ℝ => 1 / (3 * Real.sqrt (1 - s ^ 2) *
        (1 + Real.sqrt (1 - s ^ 2)))) (𝓝[>] 0) (𝓝 (1 / 6)) := by
      convert hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)) using 1
      norm_num
    refine hc.congr' ?_
    filter_upwards [hsmall] with s hs
    exact (hrational s hs).symm
  exact HasDerivAt.lhopital_zero_nhdsGT hf hg hg₀ hf₀ hgLim hlim

private theorem tendsto_arcsin_div :
    Tendsto (fun s : ℝ => Real.arcsin s / s) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)).tendsto_slope_zero_right
  simpa [div_eq_mul_inv, mul_comm] using h

private theorem tendsto_sqrt_zero_right :
    Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact Real.sqrt_pos.2 hw

/-- Positive real ratio used to remove the pole in the exponential. -/
def jacobiHardEdgeRatio (w : ℝ) : ℝ := (Real.arcsin (Real.sqrt w) / Real.sqrt w) ^ 2

theorem tendsto_jacobiHardEdgeRatio :
    Tendsto jacobiHardEdgeRatio (𝓝[>] 0) (𝓝 1) := by
  unfold jacobiHardEdgeRatio
  simpa using (tendsto_arcsin_div.comp tendsto_sqrt_zero_right).pow 2

/-- On the upper cut, the normalized coordinate has the coefficient `1/3` in (99). -/
theorem tendsto_jacobiHardEdgeRatio_sub_div :
    Tendsto (fun w : ℝ => (jacobiHardEdgeRatio w - 1) / w) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have h := (tendsto_arcsin_sub_div_cube.comp tendsto_sqrt_zero_right).mul
    ((tendsto_arcsin_div.comp tendsto_sqrt_zero_right).add (tendsto_const_nhds (x := (1 : ℝ))))
  have h' : Tendsto (fun w : ℝ => ((Real.arcsin (Real.sqrt w) - Real.sqrt w) / Real.sqrt w ^ 3) *
      (Real.arcsin (Real.sqrt w) / Real.sqrt w + 1)) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    convert h using 1 <;> norm_num
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw₀ : 0 < w := hw
  have hs : Real.sqrt w ≠ 0 := (Real.sqrt_pos.2 hw₀).ne'
  unfold jacobiHardEdgeRatio
  have heq (s r : ℝ) (hs : s ≠ 0) :
      (r - s) / s ^ 3 * (r / s + 1) = ((r / s) ^ 2 - 1) / s ^ 2 := by
    field_simp
    ring
  rw [heq _ _ hs, Real.sq_sqrt hw₀.le]

theorem jacobiHardEdgeCoordinate_eq_ratio {w : ℝ} (hw : 0 < w) :
    jacobiHardEdgeCoordinate w = -4 * w * jacobiHardEdgeRatio w := by
  have hs : Real.sqrt w ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  unfold jacobiHardEdgeCoordinate jacobiHardEdgeRatio
  rw [div_pow, Real.sq_sqrt hw.le]
  field_simp [hw.ne']

/-- The two singular exponential terms in (165) cancel, leaving `t/6`. -/
theorem tendsto_jacobiHardEdge_exponent (t : ℝ) :
    Tendsto (fun w : ℝ => 2 * t / jacobiHardEdgeCoordinate w + t / (2 * w))
      (𝓝[>] 0) (𝓝 (t / 6)) := by
  have h := ((tendsto_jacobiHardEdgeRatio_sub_div.div tendsto_jacobiHardEdgeRatio one_ne_zero).const_mul
    (t / 2))
  have h' : Tendsto (fun w : ℝ => t / 2 * ((jacobiHardEdgeRatio w - 1) / w / jacobiHardEdgeRatio w))
      (𝓝[>] 0) (𝓝 (t / 6)) := by
    have ht : t / 2 * (1 / 3 / 1) = t / 6 := by ring
    simpa only [ht, Pi.div_apply] using h
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw₀ : 0 < w := hw
  have h₀ : jacobiHardEdgeRatio w ≠ 0 := by
    intro hzero
    have hneg := jacobiHardEdgeCoordinate_neg hw₀
    rw [jacobiHardEdgeCoordinate_eq_ratio hw₀, hzero, mul_zero] at hneg
    exact lt_irrefl _ hneg
  rw [jacobiHardEdgeCoordinate_eq_ratio hw₀]
  field_simp [hw₀.ne', h₀]
  ring

/-- The scalar entry of the regularized diagonal in (165). The factor `-i`
comes from combining the lower trace phase with the rotation in (162). -/
def jacobiHardEdgeDiagonalFactor (N : ℕ) (a b t w : ℝ) : ℂ :=
  -Complex.I * (((-(N : ℝ) ^ 2 * jacobiHardEdgeCoordinate w / w) ^ (a / 2) *
    (1 - w) ^ (-b / 2) * Real.exp (2 * t / jacobiHardEdgeCoordinate w + t / (2 * w)) : ℝ) : ℂ)

/-- The exact scalar on the diagonal of (167), with no shape restriction.
All bases of the real powers in the limit are strictly positive. -/
theorem tendsto_jacobiHardEdgeDiagonalFactor {N : ℕ} (hN : 0 < N) (a b t : ℝ) :
    Tendsto (jacobiHardEdgeDiagonalFactor N a b t) (𝓝[>] 0)
      (𝓝 (-Complex.I * (((2 * (N : ℝ)) ^ a * Real.exp (t / 6) : ℝ) : ℂ))) := by
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbase : Tendsto (fun w : ℝ => -(N : ℝ) ^ 2 * jacobiHardEdgeCoordinate w / w)
      (𝓝[>] 0) (𝓝 ((2 * (N : ℝ)) ^ 2)) := by
    have h := tendsto_jacobiHardEdgeRatio.const_mul ((2 * (N : ℝ)) ^ 2)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw₀ : 0 < w := hw
    rw [jacobiHardEdgeCoordinate_eq_ratio hw₀]
    field_simp [hw₀.ne']
    ring
  have hbasePower := hbase.rpow_const (p := a / 2) (Or.inl (by positivity))
  have hpower : (((2 * (N : ℝ)) ^ 2) ^ (a / 2) : ℝ) = (2 * (N : ℝ)) ^ a := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (2 * (N : ℝ)))]
    congr 1
    push_cast
    ring
  rw [hpower] at hbasePower
  have hrightBase : Tendsto (fun w : ℝ => 1 - w) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun w : ℝ => 1 - w) := continuous_const.sub continuous_id
    simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hright := hrightBase.rpow_const (p := -b / 2) (Or.inl one_ne_zero)
  have hExp := (Real.continuous_exp.tendsto (t / 6)).comp (tendsto_jacobiHardEdge_exponent t)
  have h := (hbasePower.mul hright).mul hExp
  simp only [Real.one_rpow, mul_one] at h
  unfold jacobiHardEdgeDiagonalFactor
  simpa only [Function.comp_apply] using
    ((Complex.continuous_ofReal.tendsto _).comp h).const_mul (-Complex.I)

end PainleveOrthogonalSymplectic
