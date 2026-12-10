module

public import SineBetaBKT.FlowReciprocalJets
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! One-sided regularisation of reciprocal jets on a negative terminal
variation. Polynomial envelopes and quantitative convergence use only the
stated inverse/derivative moments, with no flow differentiability assumption. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SineBetaBKT.GaussianIBP
open Set Filter MeasureTheory
open WeightExpression
open scoped NNReal ENNReal Topology

/-- Regularisation from the pole-free side of a negative real variable. -/
def regularizedInverse (delta x : ℝ) : ℝ := (x - delta)⁻¹

lemma regularizedInverse_abs_le {delta x : ℝ} (hd : 0 ≤ delta) (hx : x < 0) :
    |regularizedInverse delta x| ≤ |x⁻¹| := by
  have hxd : x - delta < 0 := by linarith
  have hab : |x| ≤ |x - delta| := by rw [abs_of_neg hx, abs_of_neg hxd]; linarith
  simpa only [regularizedInverse, abs_inv, one_div] using
    one_div_le_one_div_of_le (abs_pos.mpr (ne_of_lt hx)) hab

lemma regularizedInverse_sub_abs_le {delta x : ℝ} (hd : 0 ≤ delta) (hx : x < 0) :
    |regularizedInverse delta x - x⁻¹| ≤ delta * |x⁻¹| ^ 2 := by
  have hxd : x - delta ≠ 0 := ne_of_lt (show x - delta < 0 by linarith)
  have he : regularizedInverse delta x - x⁻¹ = delta * regularizedInverse delta x * x⁻¹ := by
    unfold regularizedInverse
    field_simp [hxd, ne_of_lt hx]
    ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg hd]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (regularizedInverse_abs_le hd hx) hd) (abs_nonneg x⁻¹)
  nlinarith only [h]

/-- Polynomial obtained by taking absolute constants and discarding signs. -/
def absolutePolynomial : WeightExpression → WeightExpression
  | const c => const |c|
  | endpoint => endpoint
  | reciprocalDeriv k => reciprocalDeriv k
  | add e f => add (absolutePolynomial e) (absolutePolynomial f)
  | mul e f => mul (absolutePolynomial e) (absolutePolynomial f)
  | neg e => absolutePolynomial e

lemma absolutePolynomial_nonneg (e : WeightExpression) {z : ℝ} {R : ℕ → ℝ}
    (hz : 0 ≤ z) (hR : ∀ k, 0 ≤ R k) : 0 ≤ (absolutePolynomial e).eval z R := by
  induction e with
  | const c => exact abs_nonneg c
  | endpoint => exact hz
  | reciprocalDeriv k => exact hR k
  | add e f he hf => exact add_nonneg he hf
  | mul e f he hf => exact mul_nonneg he hf
  | neg e he => exact he

lemma abs_eval_le_absolutePolynomial (e : WeightExpression) {z Z : ℝ} {R S : ℕ → ℝ}
    (hz : |z| ≤ Z) (hR : ∀ k, |R k| ≤ S k) :
    |e.eval z R| ≤ (absolutePolynomial e).eval Z S := by
  induction e with
  | const c => exact le_rfl
  | endpoint => exact hz
  | reciprocalDeriv k => exact hR k
  | add e f he hf => exact (abs_add_le _ _).trans (add_le_add he hf)
  | mul e f he hf =>
    exact (abs_mul _ _).le.trans (mul_le_mul he hf (abs_nonneg _) ((abs_nonneg _).trans he))
  | neg e he => simpa only [eval, absolutePolynomial, abs_neg] using he

/-- Positive polynomial controlling sensitivity to the reciprocal input;
the higher-derivative inputs are held fixed. -/
def reciprocalSensitivity : WeightExpression → WeightExpression
  | const _ => const 0
  | endpoint => const 1
  | reciprocalDeriv _ => const 0
  | add e f => add (reciprocalSensitivity e) (reciprocalSensitivity f)
  | mul e f => add (mul (reciprocalSensitivity e) (absolutePolynomial f))
      (mul (absolutePolynomial e) (reciprocalSensitivity f))
  | neg e => reciprocalSensitivity e

lemma reciprocalSensitivity_nonneg (e : WeightExpression) {z : ℝ} {R : ℕ → ℝ}
    (hz : 0 ≤ z) (hR : ∀ k, 0 ≤ R k) : 0 ≤ (reciprocalSensitivity e).eval z R := by
  induction e with
  | const c => exact le_rfl
  | endpoint => exact zero_le_one
  | reciprocalDeriv k => exact le_rfl
  | add e f he hf => exact add_nonneg he hf
  | mul e f he hf =>
    exact add_nonneg (mul_nonneg he (absolutePolynomial_nonneg f hz hR))
      (mul_nonneg (absolutePolynomial_nonneg e hz hR) hf)
  | neg e he => exact he

/-- Quantitative polynomial estimate underlying the one-sided approximation. -/
theorem abs_eval_sub_le_sensitivity (e : WeightExpression) {z w Z : ℝ} {R S : ℕ → ℝ}
    (hz : |z| ≤ Z) (hw : |w| ≤ Z) (hR : ∀ k, |R k| ≤ S k) :
    |e.eval z R - e.eval w R| ≤ |z - w| * (reciprocalSensitivity e).eval Z S := by
  induction e with
  | const c => simp [eval, reciprocalSensitivity]
  | endpoint => simp [eval, reciprocalSensitivity]
  | reciprocalDeriv k => simp [eval, reciprocalSensitivity]
  | add e f he hf =>
    change |(e.eval z R + f.eval z R) - (e.eval w R + f.eval w R)| ≤ _
    have hid : (e.eval z R + f.eval z R) - (e.eval w R + f.eval w R) =
        (e.eval z R - e.eval w R) + (f.eval z R - f.eval w R) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans ((add_le_add he hf).trans_eq (mul_add _ _ _).symm)
  | mul e f he hf =>
    have hid : e.eval z R * f.eval z R - e.eval w R * f.eval w R =
        (e.eval z R - e.eval w R) * f.eval z R + e.eval w R * (f.eval z R - f.eval w R) := by ring
    change |e.eval z R * f.eval z R - e.eval w R * f.eval w R| ≤ _
    rw [hid]
    have he0 := reciprocalSensitivity_nonneg e ((abs_nonneg _).trans hz) (fun k => (abs_nonneg _).trans (hR k))
    have hf0 := reciprocalSensitivity_nonneg f ((abs_nonneg _).trans hz) (fun k => (abs_nonneg _).trans (hR k))
    have he' := abs_eval_le_absolutePolynomial e hw hR
    have hf' := abs_eval_le_absolutePolynomial f hz hR
    calc
      _ ≤ |(e.eval z R - e.eval w R) * f.eval z R| + |e.eval w R * (f.eval z R - f.eval w R)| := abs_add_le _ _
      _ = |e.eval z R - e.eval w R| * |f.eval z R| + |e.eval w R| * |f.eval z R - f.eval w R| := by rw [abs_mul, abs_mul]
      _ ≤ (|z - w| * (reciprocalSensitivity e).eval Z S) * (absolutePolynomial f).eval Z S +
          (absolutePolynomial e).eval Z S * (|z - w| * (reciprocalSensitivity f).eval Z S) :=
        add_le_add (mul_le_mul he hf' (abs_nonneg _) (mul_nonneg (abs_nonneg _) he0))
          (mul_le_mul he' hf (abs_nonneg _) ((abs_nonneg _).trans he'))
      _ = _ := by simp only [reciprocalSensitivity, eval]; ring
  | neg e he => simpa only [eval, reciprocalSensitivity, neg_sub_neg, abs_sub_comm] using he

/-- The actual regularised jet polynomial; only the reciprocal input changes. -/
def regularizedReciprocalJet (L : ℕ → ℝ) (delta : ℝ) (j : ℕ) : ℝ :=
  (reciprocalJetExpression j).eval (regularizedInverse delta (L 0)) L

lemma regularizedReciprocalJet_zero_eq_reciprocalJet (L : ℕ → ℝ → ℝ) (ell : ℝ) (j : ℕ) :
    regularizedReciprocalJet (fun k => L k ell) 0 j = reciprocalJet L j ell := by
  simp only [regularizedReciprocalJet, regularizedInverse, sub_zero, reciprocalJet]

def reciprocalJetEnvelope (L : ℕ → ℝ) (j : ℕ) : ℝ :=
  (absolutePolynomial (reciprocalJetExpression j)).eval |(L 0)⁻¹| (fun k => |L k|)

def reciprocalJetErrorEnvelope (L : ℕ → ℝ) (j : ℕ) : ℝ :=
  |(L 0)⁻¹| ^ 2 * (reciprocalSensitivity (reciprocalJetExpression j)).eval |(L 0)⁻¹| (fun k => |L k|)

lemma reciprocalJetEnvelope_nonneg (L : ℕ → ℝ) (j : ℕ) : 0 ≤ reciprocalJetEnvelope L j :=
  absolutePolynomial_nonneg _ (abs_nonneg _) (fun _ => abs_nonneg _)

lemma reciprocalJetErrorEnvelope_nonneg (L : ℕ → ℝ) (j : ℕ) : 0 ≤ reciprocalJetErrorEnvelope L j :=
  mul_nonneg (sq_nonneg _) (reciprocalSensitivity_nonneg _ (abs_nonneg _) (fun _ => abs_nonneg _))

theorem regularizedReciprocalJet_abs_le (L : ℕ → ℝ) {delta : ℝ} (hd : 0 ≤ delta)
    (hL : L 0 < 0) (j : ℕ) :
    |regularizedReciprocalJet L delta j| ≤ reciprocalJetEnvelope L j :=
  abs_eval_le_absolutePolynomial _ (regularizedInverse_abs_le hd hL) (fun _ => le_rfl)

theorem regularizedReciprocalJet_sub_abs_le (L : ℕ → ℝ) {delta : ℝ} (hd : 0 ≤ delta)
    (hL : L 0 < 0) (j : ℕ) :
    |regularizedReciprocalJet L delta j - regularizedReciprocalJet L 0 j| ≤
      delta * reciprocalJetErrorEnvelope L j := by
  have h := abs_eval_sub_le_sensitivity (reciprocalJetExpression j)
    (regularizedInverse_abs_le hd hL) (show |regularizedInverse 0 (L 0)| ≤ |(L 0)⁻¹| by simp [regularizedInverse])
    (fun k => (le_rfl : |L k| ≤ |L k|))
  have hb := mul_le_mul_of_nonneg_right (regularizedInverse_sub_abs_le hd hL)
    (reciprocalSensitivity_nonneg (reciprocalJetExpression j) (abs_nonneg ((L 0)⁻¹)) (fun k => abs_nonneg (L k)))
  simp only [regularizedInverse, sub_zero] at h hb
  have heq : (delta * |(L 0)⁻¹| ^ 2) *
      (reciprocalSensitivity (reciprocalJetExpression j)).eval |(L 0)⁻¹| (fun k => |L k|) =
      delta * reciprocalJetErrorEnvelope L j := by
    unfold reciprocalJetErrorEnvelope
    ring
  dsimp only [regularizedReciprocalJet, regularizedInverse]
  simp only [sub_zero]
  exact h.trans (hb.trans_eq heq)

namespace UniformAbsMoments
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ι → Ω → ℝ}

lemma abs (hX : UniformAbsMoments μ X) : UniformAbsMoments μ (fun i ω => |X i ω|) := by
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using (hX.aemeasurable i).norm
  · simpa only [abs_abs] using hX.bound

lemma of_ae_abs_le (hX : UniformAbsMoments μ X) (hYm : ∀ i, AEMeasurable (Y i) μ)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ |X i ω|) : UniformAbsMoments μ Y := by
  refine ⟨hYm, ?_⟩
  intro m
  obtain ⟨C, hC, h⟩ := hX.bound m
  refine ⟨C, hC, ?_⟩
  intro i
  have hm : AEStronglyMeasurable (fun ω => |Y i ω| ^ m) μ := by
    have hc : Continuous (fun x : ℝ => |x| ^ m) := by fun_prop
    exact (hc.measurable.comp_aemeasurable (hYm i)).aestronglyMeasurable
  have hb : ∀ᵐ ω ∂μ, |Y i ω| ^ m ≤ |X i ω| ^ m :=
    (hbound i).mono fun _ h => pow_le_pow_left₀ (abs_nonneg _) h m
  have hi := (h i).1.mono' hm (hb.mono fun ω h => by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
    exact h)
  exact ⟨hi, (integral_mono_ae hi (h i).1 hb).trans (h i).2⟩

/-- All natural moments give a common finite Lp bound at every finite real
exponent on a probability space. -/
lemma uniform_lpNorm [IsProbabilityMeasure μ] (hX : UniformAbsMoments μ X) (r : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, MemLp (X i) (r : ℝ≥0∞) μ ∧ lpNorm (X i) (r : ℝ≥0∞) μ ≤ C := by
  obtain ⟨n, hn⟩ := exists_nat_gt (r : ℝ)
  have hnR : (0 : ℝ) < n := lt_of_le_of_lt r.coe_nonneg hn
  have hn0 : n ≠ 0 := by exact_mod_cast ne_of_gt hnR
  have hpn : (r : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn.le
  obtain ⟨C, hC, hMom⟩ := hX.bound n
  refine ⟨C ^ ((n : ℝ)⁻¹), Real.rpow_nonneg hC _, ?_⟩
  intro i
  have hm := (hX.aemeasurable i).aestronglyMeasurable
  have hInt : Integrable (fun ω => ‖X i ω‖ ^ (n : ℝ)) μ := by
    simpa only [Real.norm_eq_abs, Real.rpow_natCast] using (hMom i).1
  have hnmem : MemLp (X i) (n : ℝ≥0∞) μ := by
    apply (integrable_norm_rpow_iff (p := (n : ℝ≥0∞)) hm (by exact_mod_cast hn0) (by simp)).mp
    simpa only [ENNReal.toReal_natCast] using hInt
  refine ⟨hnmem.mono_exponent hpn, ?_⟩
  have hcomp := ENNReal.toReal_mono hnmem.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (f := X i) hpn)
  change lpNorm (X i) (r : ℝ≥0∞) μ ≤ _
  apply hcomp.trans
  change lpNorm (X i) (n : ℝ≥0∞) μ ≤ _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hn0) (by simp) hm]
  simp only [ENNReal.toReal_natCast, Real.norm_eq_abs, Real.rpow_natCast]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _) (hMom i).2 (by positivity)

lemma memLp [IsProbabilityMeasure μ] (hX : UniformAbsMoments μ X) (r : ℝ≥0) (i : ι) :
    MemLp (X i) (r : ℝ≥0∞) μ := by
  obtain ⟨_, _, h⟩ := hX.uniform_lpNorm r
  exact (h i).1

end UniformAbsMoments

lemma aemeasurable_eval_expression
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {R : ℕ → Ω → ℝ} (hZ : AEMeasurable Z μ)
    (hR : ∀ k, AEMeasurable (R k) μ) (e : WeightExpression) :
    AEMeasurable (fun ω => e.eval (Z ω) (fun k => R k ω)) μ := by
  induction e with
  | const c => exact aemeasurable_const
  | endpoint => exact hZ
  | reciprocalDeriv k => exact hR k
  | add e f he hf => exact he.add hf
  | mul e f he hf => exact he.mul hf
  | neg e he => exact he.neg

/-- The dominating jet polynomial has all uniform absolute moments. -/
theorem uniformAbsMoments_reciprocalJetEnvelope
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → ι → Ω → ℝ}
    (hInv : UniformAbsMoments μ (fun i ω => (L 0 i ω)⁻¹))
    (hL : ∀ k, UniformAbsMoments μ (L k)) (j : ℕ) :
    UniformAbsMoments μ (fun i ω => reciprocalJetEnvelope (fun k => L k i ω) j) :=
  uniformAbsMoments_eval hInv.abs (fun k => (hL k).abs) (absolutePolynomial (reciprocalJetExpression j))

/-- The O(δ) error polynomial has all uniform absolute moments. -/
theorem uniformAbsMoments_reciprocalJetErrorEnvelope
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → ι → Ω → ℝ}
    (hInv : UniformAbsMoments μ (fun i ω => (L 0 i ω)⁻¹))
    (hL : ∀ k, UniformAbsMoments μ (L k)) (j : ℕ) :
    UniformAbsMoments μ (fun i ω => reciprocalJetErrorEnvelope (fun k => L k i ω) j) := by
  have hSq := hInv.abs.mul hInv.abs
  have hE := uniformAbsMoments_eval hInv.abs (fun k => (hL k).abs)
    (reciprocalSensitivity (reciprocalJetExpression j))
  simpa only [reciprocalJetErrorEnvelope, pow_two] using hSq.mul hE

/-- Regularized jets have all moments uniformly in both the original index
and every nonnegative regularization parameter. -/
theorem uniformAbsMoments_regularizedReciprocalJet
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → ι → Ω → ℝ}
    (hNeg : ∀ i, ∀ᵐ ω ∂μ, L 0 i ω < 0)
    (hInv : UniformAbsMoments μ (fun i ω => (L 0 i ω)⁻¹))
    (hL : ∀ k, UniformAbsMoments μ (L k)) (j : ℕ) :
    UniformAbsMoments μ (fun p : ι × ℝ≥0 => fun ω =>
      regularizedReciprocalJet (fun k => L k p.1 ω) (p.2 : ℝ) j) := by
  apply (uniformAbsMoments_reciprocalJetEnvelope hInv hL j).reindex Prod.fst |>.of_ae_abs_le
  · intro p
    exact aemeasurable_eval_expression ((hL 0).aemeasurable p.1 |>.sub_const (p.2 : ℝ) |>.inv)
      (fun k => (hL k).aemeasurable p.1) (reciprocalJetExpression j)
  · intro p
    filter_upwards [hNeg p.1] with ω hω
    rw [abs_of_nonneg (reciprocalJetEnvelope_nonneg _ _)]
    exact regularizedReciprocalJet_abs_le _ p.2.coe_nonneg hω j

/-- Uniform quantitative convergence of every reciprocal jet in every finite
Lp norm. The rate is O(δ), with a constant depending only on the supplied
uniform moments and the jet order. -/
theorem regularizedReciprocalJet_lpNorm_error_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → ι → Ω → ℝ}
    (hNeg : ∀ i, ∀ᵐ ω ∂μ, L 0 i ω < 0)
    (hInv : UniformAbsMoments μ (fun i ω => (L 0 i ω)⁻¹))
    (hL : ∀ k, UniformAbsMoments μ (L k)) (j : ℕ) (r : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (delta : ℝ), 0 ≤ delta → ∀ i,
      MemLp (fun ω => regularizedReciprocalJet (fun k => L k i ω) delta j -
        regularizedReciprocalJet (fun k => L k i ω) 0 j) (r : ℝ≥0∞) μ ∧
      lpNorm (fun ω => regularizedReciprocalJet (fun k => L k i ω) delta j -
        regularizedReciprocalJet (fun k => L k i ω) 0 j) (r : ℝ≥0∞) μ ≤ delta * C := by
  obtain ⟨C, hC, hE⟩ := (uniformAbsMoments_reciprocalJetErrorEnvelope hInv hL j).uniform_lpNorm r
  refine ⟨C, hC, ?_⟩
  intro delta hd i
  have hreg (d : ℝ) : AEMeasurable
      (fun ω => regularizedReciprocalJet (fun k => L k i ω) d j) μ :=
    aemeasurable_eval_expression ((hL 0).aemeasurable i |>.sub_const d |>.inv)
      (fun k => (hL k).aemeasurable i) (reciprocalJetExpression j)
  have hm := ((hreg delta).sub (hreg 0)).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂μ, ‖regularizedReciprocalJet (fun k => L k i ω) delta j -
      regularizedReciprocalJet (fun k => L k i ω) 0 j‖ ≤
      delta * ‖reciprocalJetErrorEnvelope (fun k => L k i ω) j‖ := by
    filter_upwards [hNeg i] with ω hω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (reciprocalJetErrorEnvelope_nonneg _ _)]
    exact regularizedReciprocalJet_sub_abs_le _ hd hω j
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hbound (r : ℝ≥0∞)
  have hfinite : ENNReal.ofReal delta * eLpNorm (fun ω => reciprocalJetErrorEnvelope (fun k => L k i ω) j)
      (r : ℝ≥0∞) μ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hE i).1
  refine ⟨hb.trans_lt hfinite, ?_⟩
  have hreal := ENNReal.toReal_mono (ne_of_lt hfinite) hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd, toReal_eLpNorm] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_left (hE i).2 hd)

/-- Uniform convergence of the finite Lp error norms as δ decreases to zero,
over the entire indexed family. -/
theorem tendstoUniformly_regularizedReciprocalJet_lpNorm
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → ι → Ω → ℝ}
    (hNeg : ∀ i, ∀ᵐ ω ∂μ, L 0 i ω < 0)
    (hInv : UniformAbsMoments μ (fun i ω => (L 0 i ω)⁻¹))
    (hL : ∀ k, UniformAbsMoments μ (L k)) (j : ℕ) (r : ℝ≥0) :
    TendstoUniformly (fun delta : ℝ≥0 => fun i =>
      lpNorm (fun ω => regularizedReciprocalJet (fun k => L k i ω) (delta : ℝ) j -
        regularizedReciprocalJet (fun k => L k i ω) 0 j) (r : ℝ≥0∞) μ)
      (fun _ => 0) (nhds 0) := by
  obtain ⟨C, hC, hb⟩ := regularizedReciprocalJet_lpNorm_error_le hNeg hInv hL j r
  apply Metric.tendstoUniformly_iff.mpr
  intro eps heps
  have hc : Tendsto (fun d : ℝ≥0 => (d : ℝ) * C) (nhds 0) (nhds 0) := by
    simpa only [NNReal.coe_zero, zero_mul] using (NNReal.continuous_coe.tendsto (0 : ℝ≥0)).mul_const C
  filter_upwards [hc.eventually (gt_mem_nhds heps)] with d hd
  intro i
  rw [dist_zero_left, Real.norm_of_nonneg lpNorm_nonneg]
  exact (hb d d.coe_nonneg i).2.trans_lt hd

/-- Bundled Lp class of a regularized reciprocal jet. -/
def regularizedReciprocalJetLp
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → ι → Ω → ℝ}
    (hNeg : ∀ i, ∀ᵐ ω ∂μ, L 0 i ω < 0)
    (hInv : UniformAbsMoments μ (fun i ω => (L 0 i ω)⁻¹))
    (hL : ∀ k, UniformAbsMoments μ (L k)) (j : ℕ) (r : ℝ≥0) (i : ι) (delta : ℝ≥0) :
    Lp ℝ (r : ℝ≥0∞) μ :=
  ((uniformAbsMoments_regularizedReciprocalJet hNeg hInv hL j).memLp r (i, delta)).toLp
    (fun ω => regularizedReciprocalJet (fun k => L k i ω) (delta : ℝ) j)

/-- The approximating jet classes converge in L^r for every finite r≥1. -/
theorem tendsto_regularizedReciprocalJetLp
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → ι → Ω → ℝ}
    (hNeg : ∀ i, ∀ᵐ ω ∂μ, L 0 i ω < 0)
    (hInv : UniformAbsMoments μ (fun i ω => (L 0 i ω)⁻¹))
    (hL : ∀ k, UniformAbsMoments μ (L k)) (j : ℕ) (r : ℝ≥0) [Fact (1 ≤ (r : ℝ≥0∞))] (i : ι) :
    Tendsto (regularizedReciprocalJetLp hNeg hInv hL j r i) (nhds 0)
      (nhds (regularizedReciprocalJetLp hNeg hInv hL j r i 0)) := by
  obtain ⟨C, hC, hb⟩ := regularizedReciprocalJet_lpNorm_error_le hNeg hInv hL j r
  have hNorm : Tendsto (fun delta : ℝ≥0 =>
      lpNorm (fun ω => regularizedReciprocalJet (fun k => L k i ω) (delta : ℝ) j -
        regularizedReciprocalJet (fun k => L k i ω) 0 j) (r : ℝ≥0∞) μ) (nhds 0) (nhds 0) := by
    apply squeeze_zero (fun _ => lpNorm_nonneg) (fun d : ℝ≥0 => (hb (d : ℝ) d.coe_nonneg i).2)
    simpa only [NNReal.coe_zero, zero_mul] using (NNReal.continuous_coe.tendsto (0 : ℝ≥0)).mul_const C
  have hENN := (ENNReal.tendsto_toReal_zero_iff
    (fun d : ℝ≥0 => (hb d d.coe_nonneg i).1.eLpNorm_ne_top)).mp hNorm
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr
  convert hENN using 1
  funext d
  congr 1

lemma coeFn_regularizedReciprocalJetLp
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → ι → Ω → ℝ}
    (hNeg : ∀ i, ∀ᵐ ω ∂μ, L 0 i ω < 0)
    (hInv : UniformAbsMoments μ (fun i ω => (L 0 i ω)⁻¹))
    (hL : ∀ k, UniformAbsMoments μ (L k)) (j : ℕ) (r : ℝ≥0) (i : ι) (delta : ℝ≥0) :
    (regularizedReciprocalJetLp hNeg hInv hL j r i delta : Ω → ℝ) =ᵐ[μ]
      (fun ω => regularizedReciprocalJet (fun k => L k i ω) (delta : ℝ) j) :=
  MemLp.coeFn_toLp _

lemma regularizedReciprocalJetLp_dist_eq
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → ι → Ω → ℝ}
    (hNeg : ∀ i, ∀ᵐ ω ∂μ, L 0 i ω < 0)
    (hInv : UniformAbsMoments μ (fun i ω => (L 0 i ω)⁻¹))
    (hL : ∀ k, UniformAbsMoments μ (L k)) (j : ℕ) (r : ℝ≥0) [Fact (1 ≤ (r : ℝ≥0∞))]
    (i : ι) (delta : ℝ≥0) :
    dist (regularizedReciprocalJetLp hNeg hInv hL j r i 0)
      (regularizedReciprocalJetLp hNeg hInv hL j r i delta) =
      lpNorm (fun ω => regularizedReciprocalJet (fun k => L k i ω) (delta : ℝ) j -
        regularizedReciprocalJet (fun k => L k i ω) 0 j) (r : ℝ≥0∞) μ := by
  rw [dist_comm, dist_eq_norm, Lp.norm_def]
  have he : ((regularizedReciprocalJetLp hNeg hInv hL j r i delta -
      regularizedReciprocalJetLp hNeg hInv hL j r i 0 : Lp ℝ (r : ℝ≥0∞) μ) : Ω → ℝ) =ᵐ[μ]
      (fun ω => regularizedReciprocalJet (fun k => L k i ω) (delta : ℝ) j -
        regularizedReciprocalJet (fun k => L k i ω) 0 j) := by
    filter_upwards [Lp.coeFn_sub (regularizedReciprocalJetLp hNeg hInv hL j r i delta)
      (regularizedReciprocalJetLp hNeg hInv hL j r i 0),
      coeFn_regularizedReciprocalJetLp hNeg hInv hL j r i delta,
      coeFn_regularizedReciprocalJetLp hNeg hInv hL j r i 0] with ω hs hd h0
    simp only [Pi.sub_apply, NNReal.coe_zero] at hs hd h0
    rw [hs, hd, h0]
  rw [eLpNorm_congr_ae he]
  rfl

/-- Uniform convergence of the actual bundled Lp classes, not just their
pointwise representatives or their separate moment integrals. -/
theorem tendstoUniformly_regularizedReciprocalJetLp
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → ι → Ω → ℝ}
    (hNeg : ∀ i, ∀ᵐ ω ∂μ, L 0 i ω < 0)
    (hInv : UniformAbsMoments μ (fun i ω => (L 0 i ω)⁻¹))
    (hL : ∀ k, UniformAbsMoments μ (L k)) (j : ℕ) (r : ℝ≥0) [Fact (1 ≤ (r : ℝ≥0∞))] :
    TendstoUniformly (fun delta : ℝ≥0 => fun i => regularizedReciprocalJetLp hNeg hInv hL j r i delta)
      (fun i => regularizedReciprocalJetLp hNeg hInv hL j r i 0) (nhds 0) := by
  have h := tendstoUniformly_regularizedReciprocalJet_lpNorm hNeg hInv hL j r
  apply Metric.tendstoUniformly_iff.mpr
  intro eps heps
  filter_upwards [Metric.tendstoUniformly_iff.mp h eps heps] with delta hd
  intro i
  rw [regularizedReciprocalJetLp_dist_eq hNeg hInv hL j r i delta]
  have hi := hd i
  simpa only [dist_zero_left, Real.norm_of_nonneg lpNorm_nonneg] using hi



 
theorem hasDerivAt_regularizedReciprocalJet
    {L : ℕ → ℝ → ℝ} {ell delta : ℝ} (hNeg : L 0 ell < 0) (hd : 0 ≤ delta)
    (hL : ∀ k, HasDerivAt (L k) (L (k + 1) ell) ell) (j : ℕ) :
    HasDerivAt (fun s => regularizedReciprocalJet (fun k => L k s) delta j)
      (regularizedReciprocalJet (fun k => L k ell) delta (j + 1)) ell := by
  have hn : L 0 ell - delta ≠ 0 := ne_of_lt (show L 0 ell - delta < 0 by linarith)
  have hI : HasDerivAt (fun s => (L 0 s - delta)⁻¹)
      (-(L 1 ell * ((L 0 ell - delta)⁻¹ * (L 0 ell - delta)⁻¹))) ell := by
    convert ((hL 0).sub_const delta).inv hn using 1
    simp only [Nat.zero_add, pow_two, mul_inv, div_eq_mul_inv]
    ring
  exact hasDerivAt_eval_of_jets
    (d := neg (mul (reciprocalDeriv 1) (mul endpoint endpoint))) hI hL (reciprocalJetExpression j)

/-- Analytic closure step for regularized Banach-valued jets, including Lp:
uniform convergence of derivative jets and pointwise convergence of the jets
passes the derivative identity to δ=0. This theorem assumes only the displayed
regularized derivative identities, not a smooth version of any phase flow. -/
theorem hasDerivAt_of_regularized_jet_limits
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : ℝ≥0 → ℝ → E} {G G' : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s)
    (hDeriv : ∀ delta : ℝ≥0, 0 < delta → ∀ ell ∈ s, HasDerivAt (F delta) (F' delta ell) ell)
    (hF' : TendstoUniformlyOn F' G' (nhdsWithin (0 : ℝ≥0) (Ioi 0)) s)
    (hF : ∀ ell ∈ s, Tendsto (fun delta => F delta ell)
      (nhdsWithin (0 : ℝ≥0) (Ioi 0)) (nhds (G ell)))
    {ell : ℝ} (hell : ell ∈ s) : HasDerivAt G (G' ell) ell := by
  apply hasDerivAt_of_tendstoUniformlyOn hs hF' _ hF hell
  filter_upwards [self_mem_nhdsWithin] with delta hd
  exact hDeriv delta hd

end SineBetaBKT.GaussianIBP
