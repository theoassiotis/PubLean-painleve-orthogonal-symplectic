module

public import PainleveOrthogonalSymplectic.RHOriginMassRecurrence
import all PainleveOrthogonalSymplectic.RHOriginMassExpansion
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Compatible logarithmic series for the actual integer-shape origin mass. -/

open Filter MeasureTheory Real Set
open scoped Topology

open private hasDerivAt_originMassRegularPoly_succ from
  PainleveOrthogonalSymplectic.RHOriginMassExpansion

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

private def logMonomial (k : ℕ) (c : ℝ × ℝ) (x : ℝ) : ℝ :=
  x^k * (c.1 + c.2 * Real.log x)

private def derivativeCoeff (k : ℕ) (c : ℝ × ℝ) : ℝ × ℝ :=
  (((k:ℝ)+1)*c.1+c.2, ((k:ℝ)+1)*c.2)

private def primitiveCoeff (k : ℕ) (c : ℝ × ℝ) : ℝ × ℝ :=
  ((c.1-c.2/((k:ℝ)+1))/((k:ℝ)+1), c.2/((k:ℝ)+1))

private def scaleCoeff (s : ℝ) (c : ℝ × ℝ) : ℝ × ℝ := (s*c.1, s*c.2)

private theorem hasDerivAt_logMonomial_succ (k : ℕ) (c : ℝ × ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logMonomial (k+1) c) (logMonomial k (derivativeCoeff k c) x) x := by
  have h := (hasDerivAt_pow (k+1) x).mul
    (((Real.hasDerivAt_log hx.ne').const_mul c.2).const_add c.1)
  apply h.congr_deriv
  simp only [logMonomial, derivativeCoeff, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  rw [pow_succ x k]
  field_simp [hx.ne']
  ring

private theorem derivativeCoeff_primitiveCoeff (k : ℕ) (c : ℝ × ℝ) :
    derivativeCoeff k (primitiveCoeff k c) = c := by
  have h : ((k:ℝ)+1) ≠ 0 := by positivity
  apply Prod.ext
  · simp only [derivativeCoeff, primitiveCoeff]
    field_simp [h]
    ring
  · simp only [derivativeCoeff, primitiveCoeff]
    field_simp [h]

private theorem hasDerivAt_logMonomial_primitive (k : ℕ) (c : ℝ × ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logMonomial (k+1) (primitiveCoeff k c)) (logMonomial k c x) x := by
  simpa only [derivativeCoeff_primitiveCoeff] using
    hasDerivAt_logMonomial_succ k (primitiveCoeff k c) hx

private theorem logMonomial_scale (k : ℕ) (s : ℝ) (c : ℝ × ℝ) (x : ℝ) :
    logMonomial k (scaleCoeff s c) x = s * logMonomial k c x := by
  simp only [logMonomial, scaleCoeff]
  ring

private theorem tendsto_logMonomial_zero {k : ℕ} (hk : 0 < k) (c : ℝ × ℝ) :
    Tendsto (logMonomial k c) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hP : Tendsto (fun x : ℝ => x^k) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => x^k) := continuous_id.pow k
    simpa only [zero_pow hk.ne'] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hL : Tendsto (fun x : ℝ => Real.log x * x^k) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_log_mul_rpow_nhdsGT_zero (Nat.cast_pos.mpr hk)
  have hSum := (hP.const_mul c.1).add (hL.const_mul c.2)
  simp only [mul_zero, add_zero] at hSum
  apply hSum.congr'
  filter_upwards with x
  simp only [logMonomial]
  ring

private def logErrorWeight (k : ℕ) (x : ℝ) : ℝ := x^k * (1 + |Real.log x|)

private theorem tendsto_logErrorWeight_zero {k : ℕ} (hk : 0 < k) :
    Tendsto (logErrorWeight k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply (tendsto_logMonomial_zero hk (1,-1)).congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
  have hx0 : 0 < x := hx.1
  rw [logErrorWeight, logMonomial, abs_of_nonpos (Real.log_nonpos hx0.le hx.2)]
  ring

/-- Integrating an endpoint error of order `x^k(1+|log x|)` gains one power.
Comparison uses a differentiable barrier and the actual right limit. -/
private theorem abs_le_logErrorWeight_of_derivative {f f' : ℝ → ℝ} {δ C : ℝ}
    (hδ : δ ≤ 1) (hC : 0 ≤ C) (k : ℕ)
    (h0 : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0))
    (hd : ∀ x ∈ Ioc (0:ℝ) δ, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Ioc (0:ℝ) δ, |f' x| ≤ C * logErrorWeight k x)
    {x : ℝ} (hx : x ∈ Ioc (0:ℝ) δ) :
    |f x| ≤ (2*C)*logErrorWeight (k+1) x := by
  let B := logMonomial (k+1) (2*C,-C)
  let B' := logMonomial k (derivativeCoeff k (2*C,-C))
  have hD (t : ℝ) (ht : t ∈ Ioc (0:ℝ) δ) : HasDerivAt B (B' t) t :=
    hasDerivAt_logMonomial_succ k _ ht.1
  have hMaj (t : ℝ) (ht : t ∈ Ioc (0:ℝ) δ) : |f' t| ≤ B' t := by
    apply (hb t ht).trans
    rw [logErrorWeight, abs_of_nonpos (Real.log_nonpos ht.1.le (ht.2.trans hδ))]
    dsimp only [B', logMonomial, derivativeCoeff]
    have hK : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    have hL := Real.log_nonpos ht.1.le (ht.2.trans hδ)
    have hPos : 0 ≤ t^k := pow_nonneg ht.1.le _
    have hv : C*(1 + -Real.log t) ≤ ((k:ℝ)+1)*(2*C)+ -C + (((k:ℝ)+1)* -C)*Real.log t := by
      have hProd := mul_nonneg hK (neg_nonneg.mpr hL)
      have h := mul_nonneg hC (show 0 ≤ 2*(k:ℝ)+(k:ℝ)*(-Real.log t) by linarith)
      nlinarith only [h]
    exact (by ring : C*(t^k*(1 + -Real.log t)) = t^k*(C*(1 + -Real.log t))) ▸
      mul_le_mul_of_nonneg_left hv hPos
  have hLim : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_logMonomial_zero (by omega) _
  have hZeroLe {g g' : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0))
      (hDiff : ∀ t ∈ Ioc (0:ℝ) δ, HasDerivAt g (g' t) t)
      (hNonneg : ∀ t ∈ Ioc (0:ℝ) δ, 0 ≤ g' t) : 0 ≤ g x := by
    have hMono : MonotoneOn g (Ioc (0:ℝ) δ) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      · exact fun t ht => (hDiff t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hDiff t (interior_subset ht)).hasDerivWithinAt
      · exact fun t ht => hNonneg t (interior_subset ht)
    apply le_of_tendsto hg
    filter_upwards [Ioc_mem_nhdsGT hx.1] with t ht
    exact hMono ⟨ht.1, ht.2.trans hx.2⟩ hx ht.2
  have hMinus : 0 ≤ B x - f x :=
    hZeroLe (g := fun t => B t - f t) (by simpa only [sub_zero] using hLim.sub h0)
      (fun t ht => (hD t ht).sub (hd t ht)) (fun t ht =>
        sub_nonneg.mpr ((le_abs_self _).trans (hMaj t ht)))
  have hPlus : 0 ≤ B x + f x :=
    hZeroLe (g := fun t => B t + f t) (by simpa only [add_zero] using hLim.add h0)
      (fun t ht => (hD t ht).add (hd t ht)) (fun t ht => by
        linarith only [neg_abs_le (f' t), hMaj t ht])
  have hAbs : |f x| ≤ B x := abs_le.mpr ⟨by linarith only [hPlus], by linarith only [hMinus]⟩
  apply hAbs.trans
  have hL := Real.log_nonpos hx.1.le (hx.2.trans hδ)
  rw [logErrorWeight, abs_of_nonpos hL]
  change x^(k+1)*(2*C + -C * Real.log x) ≤ _
  nlinarith only [mul_nonneg (mul_nonneg hC (pow_nonneg hx.1.le (k+1))) (neg_nonneg.mpr hL)]

private def zeroMassCoeff : ℕ → ℝ × ℝ
  | 0 => (2*(Real.log 2 + 2*Real.eulerMascheroniConstant - 1), 2)
  | k+1 => primitiveCoeff (k+1) (primitiveCoeff k (scaleCoeff 2 (zeroMassCoeff k)))

private def zeroMassPoly (m : ℕ) (x : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range (m+1), logMonomial (k+1) (zeroMassCoeff k) x

private def zeroMassPolyDeriv (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m+1), logMonomial k (derivativeCoeff k (zeroMassCoeff k)) x

private theorem hasDerivAt_zeroMassPoly (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (zeroMassPoly m) (zeroMassPolyDeriv m x) x := by
  exact (HasDerivAt.fun_sum (fun k _ => hasDerivAt_logMonomial_succ k (zeroMassCoeff k) hx)).const_add 1

private theorem zeroMassPolyDeriv_zero_eq {x : ℝ} (hx : 0 < x) :
    zeroMassPolyDeriv 0 x = 2*(Real.log (2*x) + 2*Real.eulerMascheroniConstant) := by
  simp only [zeroMassPolyDeriv, Finset.range_one, Finset.sum_singleton,
    logMonomial, derivativeCoeff, zeroMassCoeff, pow_zero, one_mul, Nat.cast_zero, zero_add]
  rw [Real.log_mul two_ne_zero hx.ne']
  ring

private theorem hasDerivAt_zeroMassPolyDeriv_succ (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (zeroMassPolyDeriv (m+1)) ((2/x)*zeroMassPoly m x) x := by
  have hFun : zeroMassPolyDeriv (m+1) = fun t =>
      (2*(Real.log 2+2*Real.eulerMascheroniConstant) + 2*Real.log t) +
        ∑ k ∈ Finset.range (m+1),
          logMonomial (k+1) (primitiveCoeff k (scaleCoeff 2 (zeroMassCoeff k))) t := by
    funext t
    rw [zeroMassPolyDeriv, Finset.sum_range_succ']
    have he (k : ℕ) : derivativeCoeff (k+1) (zeroMassCoeff (k+1)) =
        primitiveCoeff k (scaleCoeff 2 (zeroMassCoeff k)) := by
      rw [zeroMassCoeff, derivativeCoeff_primitiveCoeff]
    simp_rw [he]
    rw [add_comm]
    congr 1
    simp only [zeroMassCoeff, logMonomial, derivativeCoeff, pow_zero, Nat.cast_zero, zero_add, one_mul]
    ring
  have hHead : HasDerivAt (fun t => 2*(Real.log 2+2*Real.eulerMascheroniConstant) + 2*Real.log t)
      (2/x) x := by
    simpa only [div_eq_mul_inv] using (((Real.hasDerivAt_log hx.ne').const_mul 2).const_add
      (2*(Real.log 2+2*Real.eulerMascheroniConstant)))
  have hTail := HasDerivAt.fun_sum (u := Finset.range (m+1))
    (fun k _ => hasDerivAt_logMonomial_primitive k (scaleCoeff 2 (zeroMassCoeff k)) hx)
  rw [hFun]
  apply (hHead.add hTail).congr_deriv
  simp only [zeroMassPoly, mul_add, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [logMonomial_scale, logMonomial, logMonomial, pow_succ x k]
  field_simp [hx.ne']

private theorem tendsto_zeroMassPoly (m : ℕ) :
    Tendsto (zeroMassPoly m) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h := tendsto_finsetSum (Finset.range (m+1)) (fun k _ =>
    tendsto_logMonomial_zero (Nat.zero_lt_succ k) (zeroMassCoeff k))
  have h' := h.const_add 1
  change Tendsto (fun x => 1 + ∑ k ∈ Finset.range (m+1), logMonomial (k+1) (zeroMassCoeff k) x)
    (𝓝[>] (0:ℝ)) (𝓝 1)
  simpa only [Finset.sum_const_zero, add_zero] using h'

private theorem log_two_mul_abs_le {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    |Real.log (2*x)| ≤ |Real.log x| := by
  have h2x : 2*x ≤ 1 := by linarith [hx.2]
  have h2x₀ : 0 ≤ 2*x := mul_nonneg zero_le_two hx.1.le
  rw [abs_of_nonpos (Real.log_nonpos h2x₀ h2x),
    abs_of_nonpos (Real.log_nonpos hx.1.le (by linarith [hx.2])),
    Real.log_mul two_ne_zero hx.1.ne']
  linarith only [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

private def zeroMassDerivError (m : ℕ) (x : ℝ) : ℝ :=
  -2*rhOriginMass (-1) x - zeroMassPolyDeriv m x

private theorem zeroMassDerivError_zero_bound {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    |zeroMassDerivError 0 x| ≤ 12*logErrorWeight 1 x := by
  have h := abs_rhOriginMass_negOne_sub_log_le (mul_pos zero_lt_two hx.1)
    (by linarith [hx.2] : 2*x≤1)
  rw [show (2*x)/2=x by ring] at h
  rw [zeroMassDerivError, zeroMassPolyDeriv_zero_eq hx.1,
    show -2*rhOriginMass (-1) x - 2*(Real.log (2*x)+2*Real.eulerMascheroniConstant) =
      -2*(rhOriginMass (-1) x+Real.log (2*x)+2*Real.eulerMascheroniConstant) by ring,
    abs_mul, abs_of_neg (by norm_num : (-2:ℝ)<0), neg_neg]
  calc
    _ ≤ 2*((2*x)*(3+|Real.log (2*x)|)) := mul_le_mul_of_nonneg_left h zero_le_two
    _ ≤ _ := by
      have hL := log_two_mul_abs_le hx
      have hX := mul_le_mul_of_nonneg_left hL hx.1.le
      have hP := mul_nonneg hx.1.le (abs_nonneg (Real.log x))
      simp only [logErrorWeight, pow_one]
      nlinarith only [hX,hP]

private theorem tendsto_zeroMassDerivError (m : ℕ) :
    Tendsto (zeroMassDerivError m) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hZero : Tendsto (zeroMassDerivError 0) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun x => (12:ℝ)*logErrorWeight 1 x)
        (𝓝[>] (0:ℝ)) (𝓝 0) by simpa only [mul_zero] using
          (tendsto_logErrorWeight_zero Nat.zero_lt_one).const_mul (12:ℝ))
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with x hx
    simpa only [Real.norm_eq_abs] using zeroMassDerivError_zero_bound hx
  have hTail := tendsto_finsetSum (Finset.range m) (fun k _ =>
    tendsto_logMonomial_zero (Nat.zero_lt_succ k) (derivativeCoeff (k+1) (zeroMassCoeff (k+1))))
  have hEq : zeroMassDerivError m = fun x => zeroMassDerivError 0 x -
      ∑ k ∈ Finset.range m, logMonomial (k+1) (derivativeCoeff (k+1) (zeroMassCoeff (k+1))) x := by
    funext x
    simp only [zeroMassDerivError, zeroMassPolyDeriv]
    rw [Finset.sum_range_succ' (n := m)]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    ring
  rw [hEq]
  simpa only [Finset.sum_const_zero, sub_zero] using hZero.sub hTail

private theorem hasDerivAt_zeroMassDerivError_succ (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (zeroMassDerivError (m+1)) ((2/x)*(rhOriginMass 0 x-zeroMassPoly m x)) x := by
  have h := ((hasDerivAt_rhOriginMass (-1) hx).const_mul (-2)).sub
    (hasDerivAt_zeroMassPolyDeriv_succ m hx)
  apply h.congr_deriv
  have hRec := rhOriginMass_recurrence (-1) hx
  norm_num at hRec
  simp only [show (-1:ℝ)-1 = -2 by norm_num]
  rw [hRec]
  field_simp [hx.ne']

private theorem tendsto_originMass_right (n : ℕ) :
    Tendsto (rhOriginMass (n:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (Real.Gamma ((n:ℝ)+1))) := by
  have hn : -1 < (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← rhOriginMass_zero hn]
  exact ((continuousOn_rhOriginMass_nonneg hn) 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)

private theorem zeroMass_series_bound (m : ℕ) :
    ∃ C > (0:ℝ), ∀ x ∈ Ioc (0:ℝ) (1/2),
      |rhOriginMass 0 x - zeroMassPoly m x| ≤ C*logErrorWeight (m+2) x := by
  induction m with
  | zero =>
    refine ⟨7, by norm_num, fun x hx => ?_⟩
    have hEq : zeroMassPoly 0 x = rhOriginZeroMassApprox x := by
      simp only [zeroMassPoly, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
        logMonomial, zeroMassCoeff, pow_one, rhOriginZeroMassApprox]
      rw [Real.log_mul two_ne_zero hx.1.ne']
      ring
    rw [hEq]
    have h := abs_rhOriginMass_zeroShape_sub_approx_le hx.1 (by linarith [hx.2])
    apply h.trans
    have hxLog : Real.log (2*x) ≤ 0 := Real.log_nonpos (mul_nonneg zero_le_two hx.1.le)
      (by linarith [hx.2])
    have hLog := log_two_mul_abs_le hx
    rw [abs_of_nonpos hxLog] at hLog
    have hAbs := mul_le_mul_of_nonneg_left hLog (sq_nonneg x)
    have hB := mul_nonneg (sq_nonneg x) (abs_nonneg (Real.log x))
    simp only [logErrorWeight, Nat.zero_add]
    nlinarith only [hAbs,hB]
  | succ m ih =>
    obtain ⟨C,hC,hRec⟩ := ih
    let f (t : ℝ) := rhOriginMass 0 t - zeroMassPoly (m+1) t
    have hF : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [f, Nat.cast_zero, zero_add, Real.Gamma_one, sub_self] using
        (tendsto_originMass_right 0).sub (tendsto_zeroMassPoly (m+1))
    have hHd (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (1/2)) :
        HasDerivAt f (zeroMassDerivError (m+1) t) t := by
      change HasDerivAt (rhOriginMass 0 - zeroMassPoly (m+1)) _ t
      simpa only [zeroMassDerivError,zero_sub] using
        (hasDerivAt_rhOriginMass 0 ht.1).sub (hasDerivAt_zeroMassPoly (m+1) ht.1)
    have hV (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (1/2)) :
        |(2/t)*(rhOriginMass 0 t-zeroMassPoly m t)| ≤ (2*C)*logErrorWeight (m+1) t := by
      have hPos : 0 ≤ 2/t := div_nonneg zero_le_two ht.1.le
      rw [abs_mul, abs_of_nonneg hPos]
      apply (mul_le_mul_of_nonneg_left (hRec t ht) hPos).trans_eq
      rw [logErrorWeight, logErrorWeight, pow_succ t (m+1)]
      field_simp [ht.1.ne']
    have hV' (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (1/2)) :
        |zeroMassDerivError (m+1) t| ≤ (2*(2*C))*logErrorWeight (m+2) t :=
      abs_le_logErrorWeight_of_derivative (by norm_num) (by positivity) (m+1)
        (tendsto_zeroMassDerivError (m+1))
        (fun _ hy => hasDerivAt_zeroMassDerivError_succ m hy.1) hV ht
    refine ⟨2*(2*(2*C)), by positivity, fun x hx => ?_⟩
    exact abs_le_logErrorWeight_of_derivative (by norm_num) (by positivity) (m+2) hF hHd hV' hx

/-- Ordinary and logarithmic coefficients at degree `n+1+k`. The regular
polynomial through the resonant degree uses `rhOriginMassRegularCoefficient`. -/
private def rhOriginMassIntegerSeriesCoeff : ℕ → ℕ → ℝ × ℝ
  | 0, k => zeroMassCoeff k
  | n+1, k => primitiveCoeff (n+1+k) (scaleCoeff (-2) (rhOriginMassIntegerSeriesCoeff n k))

/-- Integer-shape truncation containing ordinary powers through `n+1+m`
and the corresponding first `m+1` logarithmic powers. -/
private def rhOriginMassIntegerSeriesPoly (n m : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n+1), rhOriginMassRegularCoefficient (n:ℝ) k*x^k) +
    ∑ k ∈ Finset.range (m+1), logMonomial (n+1+k) (rhOriginMassIntegerSeriesCoeff n k) x

private theorem rhOriginMassIntegerSeriesPoly_zero (m : ℕ) :
    rhOriginMassIntegerSeriesPoly 0 m = zeroMassPoly m := by
  funext x
  simp only [rhOriginMassIntegerSeriesPoly, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.cast_zero, rhOriginMassIntegerSeriesCoeff, pow_zero, mul_one, rhOriginMassRegularCoefficient,
    sub_zero, Real.Gamma_one, Nat.factorial_zero, Nat.cast_one, div_one, zeroMassPoly,
    Nat.add_comm 1]

private theorem hasDerivAt_rhOriginMassIntegerSeriesPoly_succ (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rhOriginMassIntegerSeriesPoly (n+1) m) (-2 * rhOriginMassIntegerSeriesPoly n m x) x := by
  have hR := hasDerivAt_originMassRegularPoly_succ (n:ℝ) (n+1) x
  have hLog (k : ℕ) : HasDerivAt
      (logMonomial (n+1+1+k) (rhOriginMassIntegerSeriesCoeff (n+1) k))
      (-2 * logMonomial (n+1+k) (rhOriginMassIntegerSeriesCoeff n k) x) x := by
    have h := hasDerivAt_logMonomial_primitive (n+1+k)
      (scaleCoeff (-2) (rhOriginMassIntegerSeriesCoeff n k)) hx
    simpa only [logMonomial_scale, rhOriginMassIntegerSeriesCoeff,
      show n+1+k+1 = n+1+1+k by omega] using h
  have hS := HasDerivAt.fun_sum (u := Finset.range (m+1)) (fun k _ => hLog k)
  have h := hR.add hS
  have he : -2 * rhOriginMassIntegerSeriesPoly n m x =
      -2 * (∑ k ∈ Finset.range (n+1), rhOriginMassRegularCoefficient (n:ℝ) k*x^k) +
        ∑ k ∈ Finset.range (m+1), -2 * logMonomial (n+1+k) (rhOriginMassIntegerSeriesCoeff n k) x := by
    simp only [rhOriginMassIntegerSeriesPoly, mul_add, Finset.mul_sum]
  rw [he]
  change HasDerivAt ((fun y => ∑ k ∈ Finset.range (n+1+1),
      rhOriginMassRegularCoefficient ((n+1:ℕ):ℝ) k*y^k) +
    (fun y => ∑ k ∈ Finset.range (m+1), logMonomial (n+1+1+k) (rhOriginMassIntegerSeriesCoeff (n+1) k) y)) _ x
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem tendsto_rhOriginMassIntegerSeriesPoly (n m : ℕ) :
    Tendsto (rhOriginMassIntegerSeriesPoly n m) (𝓝[>] (0:ℝ)) (𝓝 (Real.Gamma ((n:ℝ)+1))) := by
  let R (x : ℝ) := ∑ k ∈ Finset.range (n+1), rhOriginMassRegularCoefficient (n:ℝ) k*x^k
  have hRC : Continuous R := continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_id.pow k)
  have hR0 : R 0 = Real.Gamma ((n:ℝ)+1) := by
    rw [show R 0 = ∑ k ∈ Finset.range (n+1), rhOriginMassRegularCoefficient (n:ℝ) k*0^k from rfl,
      Finset.sum_range_succ']
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, pow_zero, mul_one,
      zero_add, rhOriginMassRegularCoefficient, Nat.cast_zero, sub_zero,
      Nat.factorial_zero, Nat.cast_one, one_mul, div_one]
  have hR : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 (Real.Gamma ((n:ℝ)+1))) := by
    rw [← hR0]
    exact hRC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hS := tendsto_finsetSum (Finset.range (m+1)) (fun k _ =>
    tendsto_logMonomial_zero (show 0 < n+1+k by omega) (rhOriginMassIntegerSeriesCoeff n k))
  change Tendsto (fun x => R x +
    ∑ k ∈ Finset.range (m+1), logMonomial (n+1+k) (rhOriginMassIntegerSeriesCoeff n k) x) _ _
  simpa only [Finset.sum_const_zero, add_zero] using hR.add hS

/-- The actual mass obeys a uniform logarithmic remainder over the common
positive interval, to arbitrary truncation order and every integer shape. -/
private theorem abs_rhOriginMass_sub_integerSeriesPoly_le (n m : ℕ) :
    ∃ C > (0:ℝ), ∀ x ∈ Ioc (0:ℝ) (1/2),
      |rhOriginMass (n:ℝ) x - rhOriginMassIntegerSeriesPoly n m x| ≤
        C * (x^(n+m+2) * (1 + |Real.log x|)) := by
  induction n with
  | zero =>
    simpa only [rhOriginMassIntegerSeriesPoly_zero, Nat.cast_zero, zero_add, logErrorWeight] using
      zeroMass_series_bound m
  | succ n ih =>
    obtain ⟨C,hC,hEst⟩ := ih
    let f := rhOriginMass ((n+1:ℕ):ℝ) - rhOriginMassIntegerSeriesPoly (n+1) m
    let fp (x : ℝ) := -2 * (rhOriginMass (n:ℝ) x-rhOriginMassIntegerSeriesPoly n m x)
    have hF : Tendsto (fun t => f t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [f, Pi.sub_apply, sub_self] using
        (tendsto_originMass_right (n+1)).sub (tendsto_rhOriginMassIntegerSeriesPoly (n+1) m)
    have hd (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (1/2)) : HasDerivAt (fun y => f y) (fp t) t := by
      have h := (hasDerivAt_rhOriginMass ((n+1:ℕ):ℝ) ht.1).sub
        (hasDerivAt_rhOriginMassIntegerSeriesPoly_succ n m ht.1)
      change HasDerivAt f _ t
      apply h.congr_deriv
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, fp]
      ring
    have hb (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (1/2)) : |fp t| ≤ (2*C)*logErrorWeight (n+m+2) t := by
      dsimp only [fp]
      rw [abs_mul, abs_of_neg (by norm_num : (-2:ℝ)<0), neg_neg, logErrorWeight, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hEst t ht) zero_le_two
    refine ⟨2*(2*C), by positivity, fun x hx => ?_⟩
    have h := abs_le_logErrorWeight_of_derivative (by norm_num) (by positivity) (n+m+2) hF hd hb hx
    simpa only [f, Pi.sub_apply, logErrorWeight, show n+m+2+1 = n+1+m+2 by omega] using h

private def integerMassOrdinaryCoeff (n k : ℕ) : ℝ :=
  if k ≤ n then rhOriginMassRegularCoefficient (n:ℝ) k
  else (rhOriginMassIntegerSeriesCoeff n (k-(n+1))).1

private def integerMassLogCoeff (n k : ℕ) : ℝ := (rhOriginMassIntegerSeriesCoeff n k).2

private theorem integerMassLogCoeff_zero (n : ℕ) :
    integerMassLogCoeff n 0 = (-1 : ℝ)^n * 2^(n+1) / ((n+1).factorial : ℝ) := by
  induction n with
  | zero => norm_num [integerMassLogCoeff, rhOriginMassIntegerSeriesCoeff, zeroMassCoeff]
  | succ n ih =>
    change (rhOriginMassIntegerSeriesCoeff n 0).2 = _ at ih
    simp only [integerMassLogCoeff, rhOriginMassIntegerSeriesCoeff, primitiveCoeff, scaleCoeff,
      add_zero, ih]
    rw [Nat.factorial_succ (n+1), Nat.cast_mul, pow_succ (-1 : ℝ) n, pow_succ (2:ℝ) (n+1)]
    push_cast
    have h₁ : ((n:ℝ)+1+1) ≠ 0 := by positivity
    have h₂ : ((n+1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [h₁,h₂]

private theorem integerSeriesPoly_eq_separated (n m : ℕ) (x : ℝ) :
    rhOriginMassIntegerSeriesPoly n m x =
      (∑ k ∈ Finset.range (n+m+2), integerMassOrdinaryCoeff n k*x^k) +
        Real.log x*x^(n+1) * ∑ k ∈ Finset.range (m+1), integerMassLogCoeff n k*x^k := by
  rw [rhOriginMassIntegerSeriesPoly, show n+m+2 = (n+1)+(m+1) by omega,
    Finset.sum_range_add (fun k => integerMassOrdinaryCoeff n k*x^k) (n+1) (m+1)]
  have hReg : (∑ k ∈ Finset.range (n+1), integerMassOrdinaryCoeff n k*x^k) =
      ∑ k ∈ Finset.range (n+1), rhOriginMassRegularCoefficient (n:ℝ) k*x^k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [integerMassOrdinaryCoeff, ite_eq_left (by have := Finset.mem_range.mp hk; omega)]
  rw [hReg, add_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have he : integerMassOrdinaryCoeff n (n+1+k) = (rhOriginMassIntegerSeriesCoeff n k).1 := by
    rw [integerMassOrdinaryCoeff, ite_eq_right (by omega), show n+1+k-(n+1) = k by omega]
  rw [he, logMonomial, pow_add x (n+1) k]
  simp only [integerMassLogCoeff]
  ring

private theorem abs_integerSeriesPoly_shifted_tail (n m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    |rhOriginMassIntegerSeriesPoly n m x -
      ((∑ k ∈ Finset.range (m+1), integerMassOrdinaryCoeff n k*x^k) +
        Real.log x*x^(n+1) * ∑ k ∈ Finset.range (m+1), integerMassLogCoeff n k*x^k)| ≤
      (∑ k ∈ Finset.range (n+1), |integerMassOrdinaryCoeff n (m+1+k)|) * x^(m+1) := by
  rw [integerSeriesPoly_eq_separated, show n+m+2 = (m+1)+(n+1) by omega, Finset.sum_range_add]
  rw [add_sub_add_right_eq_sub, add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hx₁ (by omega)) (abs_nonneg _)

/-- Compatible ordinary and logarithmic coefficients for the actual origin
mass at every nonnegative integer shape. All truncations use the same cutoff.
The logarithmic contribution to the error retains the factor `x^(n+1)`. -/
theorem exists_rhOriginMass_integer_log_series_strong (n : ℕ) :
    ∃ u v : ℕ → ℝ,
      u 0 = Real.Gamma ((n:ℝ)+1) ∧
      v 0 = (-1 : ℝ)^n * 2^(n+1) / ((n+1).factorial : ℝ) ∧
      ∀ m : ℕ, ∃ C > (0:ℝ), ∀ x ∈ Ioc (0:ℝ) (1/2),
        |rhOriginMass (n:ℝ) x -
          ((∑ k ∈ Finset.range (m+1), u k*x^k) +
            Real.log x*x^(n+1)*(∑ k ∈ Finset.range (m+1), v k*x^k))| ≤
          C * (x^(m+1)*(1+x^(n+1)*|Real.log x|)) := by
  refine ⟨integerMassOrdinaryCoeff n,integerMassLogCoeff n,?_,integerMassLogCoeff_zero n,?_⟩
  · simp only [integerMassOrdinaryCoeff, ite_eq_left (Nat.zero_le _), rhOriginMassRegularCoefficient,
      pow_zero, Nat.cast_zero, sub_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
  intro m
  obtain ⟨D,hD,hD'⟩ := abs_rhOriginMass_sub_integerSeriesPoly_le n m
  let L := ∑ k ∈ Finset.range (n+1), |integerMassOrdinaryCoeff n (m+1+k)|
  have hL : 0 ≤ L := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨D+L, add_pos_of_pos_of_nonneg hD hL, fun x hx => ?_⟩
  let P := rhOriginMassIntegerSeriesPoly n m x
  let Q := (∑ k ∈ Finset.range (m+1), integerMassOrdinaryCoeff n k*x^k) +
    Real.log x*x^(n+1)*(∑ k ∈ Finset.range (m+1), integerMassLogCoeff n k*x^k)
  have hx₁ : x ≤ 1 := by linarith [hx.2]
  have hP : x^(n+1) ≤ 1 := pow_le_one₀ hx.1.le hx₁
  have hR : x^(n+m+2)*(1+|Real.log x|) ≤ x^(m+1)*(1+x^(n+1)*|Real.log x|) := by
    rw [show n+m+2 = (m+1)+(n+1) by omega,pow_add]
    have h₀ : x^(n+1)*(1+|Real.log x|) ≤ 1+x^(n+1)*|Real.log x| := by linarith only [hP]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₀ (pow_nonneg hx.1.le _)
  have hT : x^(m+1) ≤ x^(m+1)*(1+x^(n+1)*|Real.log x|) :=
    le_mul_of_one_le_right (pow_nonneg hx.1.le _) (by
      have := mul_nonneg (pow_nonneg hx.1.le (n+1)) (abs_nonneg (Real.log x))
      linarith)
  change |rhOriginMass (n:ℝ) x-Q| ≤ _
  rw [show rhOriginMass (n:ℝ) x-Q = (rhOriginMass (n:ℝ) x-P)+(P-Q) by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((hD' x hx).trans (mul_le_mul_of_nonneg_left hR hD.le))
    ((abs_integerSeriesPoly_shifted_tail n m hx.1.le hx₁).trans
      (mul_le_mul_of_nonneg_left hT hL))).trans_eq (by ring))

/-- The integer logarithmic mass expansion with the coarse error used at
Proposition 1.9's matching stage. -/
theorem exists_rhOriginMass_integer_log_series (n : ℕ) :
    ∃ (u v : ℕ → ℝ) (δ : ℝ), δ ∈ Ioo (0:ℝ) 1 ∧
      ∀ m : ℕ, ∃ C > (0:ℝ), ∀ x ∈ Ioc (0:ℝ) δ,
        |rhOriginMass (n:ℝ) x -
          ((∑ k ∈ Finset.range (m+1), u k*x^k) +
            Real.log x*x^(n+1)*(∑ k ∈ Finset.range (m+1), v k*x^k))| ≤
          C*x^(m+1)*(1+|Real.log x|) := by
  obtain ⟨u,v,_,_,hB⟩ := exists_rhOriginMass_integer_log_series_strong n
  refine ⟨u,v,1/2,by norm_num,fun m => ?_⟩
  obtain ⟨C,hC,hC'⟩ := hB m
  refine ⟨C,hC,fun x hx => (hC' x hx).trans ?_⟩
  have hx₁ : x ≤ 1 := by linarith [hx.2]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx.1.le _)
  have hP : x^(n+1) ≤ 1 := pow_le_one₀ hx.1.le hx₁
  have h := mul_le_of_le_one_left (abs_nonneg (Real.log x)) hP
  linarith

end PainleveOrthogonalSymplectic
