import JointMoments.MarkedFredholmSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! Dominated convergence of the literal signed Fredholm integral series.
The elementary determinant expansion gives a rank-`k` bound by `I^k`,
where `I = ∫ x, |m x| * d x`. Thus `I < 1` supplies a summable common
majorant without assuming positivity or a projection property of the kernels.
This is the dominated finite-kernel passage in Bufetov, Proposition 2.7. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace JointMoments
noncomputable section



 
theorem abs_det_le_factorial_prod_of_entry_bound {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (hM : ∀ i j, |M i j| ≤ d i * d j) :
    |M.det| ≤ (k.factorial : ℝ) * ∏ i, d i ^ 2 := by
  classical
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), ∏ i, d i ^ 2 := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ i, d (σ i) * d i :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hM _ _)
        _ = ∏ i, d i ^ 2 := by
          simp only [pow_two, Finset.prod_mul_distrib, Equiv.prod_comp (σ : Fin k ≃ Fin k) d]
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- The literal marked determinant integrand used in `annularFredholmTerm`. -/
def fredholmRankIntegrand (K : ℝ × ℝ → ℝ) (m : ℝ → ℝ) (k : ℕ)
    (z : Fin k → ℝ) : ℝ :=
  (∏ i, m (z i)) * (Matrix.of fun i j => K (z i, z j)).det

theorem measurable_fredholmRankIntegrand {K : ℝ × ℝ → ℝ} {m : ℝ → ℝ}
    (hK : Measurable K) (hm : Measurable m) (k : ℕ) :
    Measurable (fredholmRankIntegrand K m k) := by
  classical
  apply Measurable.mul (Finset.measurable_fun_prod _ (fun i _ => hm.comp (measurable_pi_apply i)))
  have hM : Measurable (fun z : Fin k → ℝ => Matrix.of fun i j => K (z i, z j)) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact hK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  exact continuous_id.matrix_det.measurable.comp hM

/-- A common nonnegative diagonal envelope controls each marked determinant,
including tuples with repeated coordinates. -/
theorem abs_fredholmRankIntegrand_le {K : ℝ × ℝ → ℝ} (m d : ℝ → ℝ)
    (hd : ∀ x, 0 ≤ d x)
    (hK : ∀ x y, |K (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (k : ℕ) (z : Fin k → ℝ) :
    |fredholmRankIntegrand K m k z| ≤
      (k.factorial : ℝ) * ∏ i, (|m (z i)| * d (z i)) := by
  classical
  have hdet := abs_det_le_factorial_prod_of_entry_bound
    (Matrix.of fun i j => K (z i, z j)) (fun i => Real.sqrt (d (z i)))
    (fun i j => hK (z i) (z j))
  simp only [Real.sq_sqrt (hd _)] at hdet
  unfold fredholmRankIntegrand
  rw [abs_mul, Finset.abs_prod]
  calc
    _ ≤ (∏ i, |m (z i)|) * ((k.factorial : ℝ) * ∏ i, d (z i)) :=
      mul_le_mul_of_nonneg_left hdet (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = _ := by rw [Finset.prod_mul_distrib]; ring

/-- Integrability of the one-point envelope gives integrability at every rank. -/
theorem integrable_fredholmRankIntegrand {K : ℝ × ℝ → ℝ} {m d : ℝ → ℝ}
    (hK : Measurable K) (hm : Measurable m) (hd : ∀ x, 0 ≤ d x)
    (hbound : ∀ x y, |K (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (hI : Integrable (fun x => |m x| * d x)) (k : ℕ) :
    Integrable (fredholmRankIntegrand K m k) := by
  have hprod : Integrable (fun z : Fin k → ℝ => ∏ i, (|m (z i)| * d (z i))) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun _ => hI)
  exact (hprod.const_mul (k.factorial : ℝ)).mono'
    (measurable_fredholmRankIntegrand hK hm k).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact abs_fredholmRankIntegrand_le m d hd hbound k z)

/-- Cancellation of the determinant's `k!` bound with the Fredholm coefficient. -/
theorem norm_annularFredholmTerm_le {K : ℝ × ℝ → ℝ} {m d : ℝ → ℝ}
    (hK : Measurable K) (hm : Measurable m) (hd : ∀ x, 0 ≤ d x)
    (hbound : ∀ x y, |K (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (hI : Integrable (fun x => |m x| * d x)) (k : ℕ) :
    ‖annularFredholmTerm K m k‖ ≤ (∫ x, |m x| * d x) ^ k := by
  cases k with
  | zero => simp [annularFredholmTerm]
  | succ k =>
    let W (z : Fin (k + 1) → ℝ) := ((k + 1).factorial : ℝ) *
      ∏ i, (|m (z i)| * d (z i))
    have hWi : Integrable W := by
      have hp : Integrable (fun z : Fin (k + 1) → ℝ => ∏ i, (|m (z i)| * d (z i))) := by
        rw [volume_pi]
        exact Integrable.fintype_prod (fun _ => hI)
      exact hp.const_mul _
    have hW (z : Fin (k + 1) → ℝ) : ‖fredholmRankIntegrand K m (k + 1) z‖ ≤ W z := by
      rw [Real.norm_eq_abs]
      exact abs_fredholmRankIntegrand_le m d hd hbound _ z
    change ‖((k + 1).factorial : ℝ)⁻¹ * ∫ z, fredholmRankIntegrand K m (k + 1) z‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((k + 1).factorial : ℝ)⁻¹)]
    have hInt := integral_mono
      (integrable_fredholmRankIntegrand hK hm hd hbound hI (k + 1)).norm hWi hW
    refine (mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans hInt) (by positivity)).trans_eq ?_
    rw [show (∫ z, W z) = ((k + 1).factorial : ℝ) * (∫ x, |m x| * d x) ^ (k + 1) by
      rw [show (∫ z, W z) = ((k + 1).factorial : ℝ) *
          ∫ z : Fin (k + 1) → ℝ, ∏ i, (fun x => |m x| * d x) (z i) by
            exact integral_const_mul _ _,
        integral_fintype_prod_volume_eq_pow (fun x => |m x| * d x), Fintype.card_fin],
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Absolute summability of the literal signed Fredholm series under the
strict one-point integral bound. -/
theorem summable_annularFredholmTerm_of_diagonal_integral_lt_one
    {K : ℝ × ℝ → ℝ} {m d : ℝ → ℝ}
    (hK : Measurable K) (hm : Measurable m) (hd : ∀ x, 0 ≤ d x)
    (hbound : ∀ x y, |K (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (hI : Integrable (fun x => |m x| * d x)) (hsmall : (∫ x, |m x| * d x) < 1) :
    Summable (fun k => annularFredholmTerm K m k) := by
  have hI₀ : 0 ≤ ∫ x, |m x| * d x := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (hd x)
  exact Summable.of_norm_bounded
    (summable_geometric_of_norm_lt_one (by simpa [Real.norm_of_nonneg hI₀] using hsmall))
    (norm_annularFredholmTerm_le hK hm hd hbound hI)

/-- The same majorant gives explicit absolute summability. -/
theorem summable_norm_annularFredholmTerm_of_diagonal_integral_lt_one
    {K : ℝ × ℝ → ℝ} {m d : ℝ → ℝ}
    (hK : Measurable K) (hm : Measurable m) (hd : ∀ x, 0 ≤ d x)
    (hbound : ∀ x y, |K (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (hI : Integrable (fun x => |m x| * d x)) (hsmall : (∫ x, |m x| * d x) < 1) :
    Summable (fun k => ‖annularFredholmTerm K m k‖) := by
  have hI₀ : 0 ≤ ∫ x, |m x| * d x := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (hd x)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_annularFredholmTerm_le hK hm hd hbound hI)
    (summable_geometric_of_norm_lt_one (by simpa [Real.norm_of_nonneg hI₀] using hsmall))

/-- The complete signed series is bounded by the geometric sum. -/
theorem norm_tsum_annularFredholmTerm_le
    {K : ℝ × ℝ → ℝ} {m d : ℝ → ℝ}
    (hK : Measurable K) (hm : Measurable m) (hd : ∀ x, 0 ≤ d x)
    (hbound : ∀ x y, |K (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (hI : Integrable (fun x => |m x| * d x)) (hsmall : (∫ x, |m x| * d x) < 1) :
    ‖∑' k, annularFredholmTerm K m k‖ ≤ (1 - ∫ x, |m x| * d x)⁻¹ := by
  have hI₀ : 0 ≤ ∫ x, |m x| * d x := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (hd x)
  exact tsum_of_norm_bounded
    (hasSum_geometric_of_norm_lt_one (by simpa [Real.norm_of_nonneg hI₀] using hsmall))
    (norm_annularFredholmTerm_le hK hm hd hbound hI)

/-- Rankwise convergence only needs convergence of all entries for almost
every tuple at that rank. This explicitly includes the diagonal entries. -/
theorem tendsto_annularFredholmTerm_of_dominated
    {Kn : ℕ → ℝ × ℝ → ℝ} {K : ℝ × ℝ → ℝ} {m d : ℝ → ℝ}
    (hKn : ∀ n, Measurable (Kn n)) (hm : Measurable m) (hd : ∀ x, 0 ≤ d x)
    (hbound : ∀ n x y, |Kn n (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (hI : Integrable (fun x => |m x| * d x)) (k : ℕ)
    (hlim : ∀ᵐ z : Fin k → ℝ, ∀ i j,
      Tendsto (fun n => Kn n (z i, z j)) atTop (𝓝 (K (z i, z j)))) :
    Tendsto (fun n => annularFredholmTerm (Kn n) m k) atTop
      (𝓝 (annularFredholmTerm K m k)) := by
  classical
  cases k with
  | zero => simp [annularFredholmTerm]
  | succ k =>
    let W (z : Fin (k + 1) → ℝ) := ((k + 1).factorial : ℝ) * ∏ i, (|m (z i)| * d (z i))
    have hWi : Integrable W := by
      have hp : Integrable (fun z : Fin (k + 1) → ℝ => ∏ i, (|m (z i)| * d (z i))) := by
        rw [volume_pi]
        exact Integrable.fintype_prod (fun _ => hI)
      exact hp.const_mul _
    change Tendsto (fun n => ((k + 1).factorial : ℝ)⁻¹ *
      ∫ z, fredholmRankIntegrand (Kn n) m (k + 1) z) atTop
      (𝓝 (((k + 1).factorial : ℝ)⁻¹ * ∫ z, fredholmRankIntegrand K m (k + 1) z))
    apply Tendsto.const_mul
    apply tendsto_integral_of_dominated_convergence W
      (fun n => (measurable_fredholmRankIntegrand (hKn n) hm _).aestronglyMeasurable) hWi
    · intro n
      exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact abs_fredholmRankIntegrand_le m d hd (hbound n) _ z
    · filter_upwards [hlim] with z hz
      have hM : Tendsto (fun n => Matrix.of fun i j => Kn n (z i, z j)) atTop
          (𝓝 (Matrix.of fun i j => K (z i, z j))) :=
        tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hz i j
      exact tendsto_const_nhds.mul
        ((continuous_id.matrix_det : Continuous (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => A.det)).tendsto _ |>.comp hM)

/-- Dominated continuity of the literal signed Fredholm series. Entrywise
convergence is required almost everywhere for each rank, including repeated
coordinates; no assertion about a.e. pairs alone is used for diagonals. -/
theorem tendsto_tsum_annularFredholmTerm_of_dominated_ae
    {Kn : ℕ → ℝ × ℝ → ℝ} {K : ℝ × ℝ → ℝ} {m d : ℝ → ℝ}
    (hKn : ∀ n, Measurable (Kn n)) (hm : Measurable m) (hd : ∀ x, 0 ≤ d x)
    (hbound : ∀ n x y, |Kn n (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (hI : Integrable (fun x => |m x| * d x)) (hsmall : (∫ x, |m x| * d x) < 1)
    (hlim : ∀ k : ℕ, ∀ᵐ z : Fin k → ℝ, ∀ i j,
      Tendsto (fun n => Kn n (z i, z j)) atTop (𝓝 (K (z i, z j)))) :
    Tendsto (fun n => ∑' k, annularFredholmTerm (Kn n) m k) atTop
      (𝓝 (∑' k, annularFredholmTerm K m k)) := by
  have hI₀ : 0 ≤ ∫ x, |m x| * d x := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (hd x)
  exact tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_norm_lt_one (by simpa [Real.norm_of_nonneg hI₀] using hsmall))
    (fun k => tendsto_annularFredholmTerm_of_dominated hKn hm hd hbound hI k (hlim k))
    (Eventually.of_forall fun n k => norm_annularFredholmTerm_le (hKn n) hm hd (hbound n) hI k)

/-- Pointwise kernel convergence implies convergence of the signed Fredholm
series under a common integrable diagonal envelope of integral less than one. -/
theorem tendsto_tsum_annularFredholmTerm_of_dominated
    {Kn : ℕ → ℝ × ℝ → ℝ} {K : ℝ × ℝ → ℝ} {m d : ℝ → ℝ}
    (hKn : ∀ n, Measurable (Kn n)) (hm : Measurable m) (hd : ∀ x, 0 ≤ d x)
    (hbound : ∀ n x y, |Kn n (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (hI : Integrable (fun x => |m x| * d x)) (hsmall : (∫ x, |m x| * d x) < 1)
    (hlim : ∀ p, Tendsto (fun n => Kn n p) atTop (𝓝 (K p))) :
    Tendsto (fun n => ∑' k, annularFredholmTerm (Kn n) m k) atTop
      (𝓝 (∑' k, annularFredholmTerm K m k)) :=
  tendsto_tsum_annularFredholmTerm_of_dominated_ae hKn hm hd hbound hI hsmall
    (fun _ => Eventually.of_forall fun z i j => hlim (z i, z j))

end
end JointMoments
