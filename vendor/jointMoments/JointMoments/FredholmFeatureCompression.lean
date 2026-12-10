import JointMoments.ConditionedKernel
import JointMoments.FredholmFeatureCoordinates
import JointMoments.FredholmDominatedLimit
import JointMoments.FredholmFiniteCompression

/-! Finite-dimensional feature version of Bufetov's determinant
factorization. A row pairing with the exterior resolvent is the interior
kernel obtained after dividing by the void denominator. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace Ring Topology

namespace JointMoments
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The integral Fredholm series with coefficient convention already used
for the marked point-process identities. -/
def signedFredholmSeries (K : ℝ × ℝ → ℝ) (m : ℝ → ℝ) : ℝ :=
  ∑' k, annularFredholmTerm K m k

/-- The Gram kernel of Hilbert-space feature vectors. -/
def featureGramKernel (r : ℝ → H) (z : ℝ × ℝ) : ℝ :=
  ⟪r z.1, r z.2⟫_ℝ

/-- The exterior covariance in feature space. Only the rows on the
exterior enter this operator-norm integral. -/
def featureExteriorCovariance (E : Set ℝ) (r : ℝ → H) : H →L[ℝ] H :=
  featureCovariance volume r (E.indicator (fun _ => 1))

/-- The interposed resolvent on the original feature vectors. On the
support of the interior mark it is the conditioned kernel. -/
def featureResolventKernel (E : Set ℝ) (r : ℝ → H) (z : ℝ × ℝ) : ℝ :=
  ⟪r z.1, (1 - featureExteriorCovariance E r)⁻¹ʳ (r z.2)⟫_ℝ

theorem featureGramKernel_measurable (r : ℝ → H) (hr : StronglyMeasurable r) :
    Measurable (featureGramKernel r) :=
  (continuous_inner.comp_stronglyMeasurable
    ((hr.comp_measurable measurable_fst).prodMk (hr.comp_measurable measurable_snd))).measurable

theorem featureResolventKernel_measurable (E : Set ℝ) (r : ℝ → H) (hr : StronglyMeasurable r) :
    Measurable (featureResolventKernel E r) :=
  (continuous_inner.comp_stronglyMeasurable
    ((hr.comp_measurable measurable_fst).prodMk
      (((1 - featureExteriorCovariance E r)⁻¹ʳ.continuous).comp_stronglyMeasurable
        (hr.comp_measurable measurable_snd)))).measurable

/-- Rank integrals only use the kernel within the nonzero mark region. -/
theorem signedFredholmSeries_congr_kernel {K L : ℝ × ℝ → ℝ} (m : ℝ → ℝ)
    (h : ∀ x y : ℝ, m x ≠ 0 → m y ≠ 0 → K (x, y) = L (x, y)) :
    signedFredholmSeries K m = signedFredholmSeries L m := by
  unfold signedFredholmSeries
  apply tsum_congr
  intro k
  cases k with
  | zero => rfl
  | succ k =>
    simp only [annularFredholmTerm]
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    dsimp only
    by_cases hz : ∀ i, m (z i) ≠ 0
    · have hmat : (Matrix.of fun i j : Fin (k + 1) => K (z i, z j)) =
          (Matrix.of fun i j : Fin (k + 1) => L (z i, z j)) := by
        ext i j
        exact h _ _ (hz i) (hz j)
      rw [hmat]
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      have hzprod : (∏ j, m (z j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (not_ne_iff.mp hi)
      simp only [hzprod, zero_mul]

/-- The absolute mark of an interior statistic together with the exterior
void has disjoint contributions. -/
theorem abs_finiteExteriorMark_eq (E : Set ℝ) (q : ℝ → ℝ)
    (hq : ∀ x ∈ E, q x = 0) (x : ℝ) :
    |finiteExteriorMark E q x| = |q x| + E.indicator (fun _ => 1) x := by
  by_cases hx : x ∈ E
  · simp [finiteExteriorMark, hq x hx, hx]
  · simp [finiteExteriorMark, hx]

private theorem finiteFeatureKernel_eq_gram {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ H)
    (r : ℝ → H) :
    finiteFeatureKernel (fun i x => ⟪b i, r x⟫_ℝ) = featureGramKernel r := by
  funext z
  exact (inner_eq_sum_featureCoords b (r z.1) (r z.2)).symm

private theorem matrixTransformedFeature_eq_inner {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ H)
    (r : ℝ → H) (B : H →L[ℝ] H) (z : ℝ × ℝ) :
    (∑ i : Fin n, ⟪b i, r z.1⟫_ℝ *
      (∑ j : Fin n, featureOperatorMatrix b B i j * ⟪b j, r z.2⟫_ℝ)) =
      ⟪r z.1, B (r z.2)⟫_ℝ := by
  simp_rw [featureOperatorMatrix_mulVec b B]
  exact (inner_eq_sum_featureCoords b (r z.1) (B (r z.2))).symm

private theorem finiteFeatureMomentMatrix_eq_covariance {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ H) (r : ℝ → H) (m : ℝ → ℝ)
    (hr : StronglyMeasurable r) (hm : Measurable m)
    (hi : Integrable (fun x => |m x| * ‖r x‖ ^ 2)) :
    finiteFeatureMomentMatrix (fun i x => ⟪b i, r x⟫_ℝ) m =
      featureOperatorMatrix b (featureCovariance volume r m) := by
  ext i j
  exact (featureOperatorMatrix_covariance volume b r m hr hm hi i j).symm

/-- The finite determinant ratio in orthonormal feature coordinates,
written in the Hilbert-space form used for passage to the limit. -/
theorem signedFredholmSeries_finite_feature_compression {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ H) (E : Set ℝ) (hE : MeasurableSet E)
    (r : ℝ → H) (hr : StronglyMeasurable r) (q : ℝ → ℝ) (hq : Measurable q)
    (hqE : ∀ x ∈ E, q x = 0)
    (hEI : IntegrableOn (fun x => ‖r x‖ ^ 2) E)
    (hqI : Integrable (fun x => |q x| * ‖r x‖ ^ 2))
    (hsmall : (∫ x in E, ‖r x‖ ^ 2) < 1) :
    signedFredholmSeries (featureGramKernel r) (finiteExteriorMark E q) =
      signedFredholmSeries (featureGramKernel r) (finiteExteriorMark E (fun _ => 0)) *
        signedFredholmSeries (featureResolventKernel E r) q := by
  let u (i : Fin n) (x : ℝ) := ⟪b i, r x⟫_ℝ
  let w := E.indicator (fun _ => (1 : ℝ))
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => ∫ x in E, u i x * u j x)
  let T := 1 - featureExteriorCovariance E r
  have hw : Measurable w := measurable_const.indicator hE
  have hwu (x : ℝ) (f : ℝ → ℝ) : |w x| * f x = E.indicator f x := by
    by_cases hx : x ∈ E <;> simp [w, hx]
  have hwf (x : ℝ) (f : ℝ → ℝ) : w x * f x = E.indicator f x := by
    by_cases hx : x ∈ E <;> simp [w, hx]
  have hu (i : Fin n) : Measurable (u i) :=
    ((innerSL ℝ (b i)).continuous.comp_stronglyMeasurable hr).measurable
  have hweighted : (fun x => |w x| * ‖r x‖ ^ 2) = E.indicator (fun x => ‖r x‖ ^ 2) :=
    funext fun x => hwu x (fun y => ‖r y‖ ^ 2)
  have hIw : Integrable (fun x => |w x| * ‖r x‖ ^ 2) := by
    rw [hweighted]
    exact (integrable_indicator_iff hE).mpr hEI
  have hT : IsUnit T := by
    have hb := featureCovariance_norm_le (μ := (volume : Measure ℝ)) r w
    rw [hweighted, integral_indicator hE] at hb
    exact isUnit_one_sub_of_norm_lt_one (hb.trans_lt hsmall)
  have hq' := integrable_marked_feature_products_of_abs_squares u q hu hq
    (integrable_featureCoord_sq volume b r q hr hq hqI)
  have hw' := integrable_marked_feature_products_of_abs_squares u w hu hw
    (integrable_featureCoord_sq volume b r w hr hw hIw)
  have hEI' (i j : Fin n) : IntegrableOn (fun x => u i x * u j x) E := by
    apply (integrable_indicator_iff hE).mp
    exact (hw' i j).congr (Eventually.of_forall fun x => hwf x (fun y => u i y * u j y))
  have hC : C = featureOperatorMatrix b (featureExteriorCovariance E r) := by
    change C = featureOperatorMatrix b (featureCovariance volume r w)
    rw [← finiteFeatureMomentMatrix_eq_covariance b r w hr hw hIw]
    ext i j
    change (∫ x in E, u i x * u j x) = ∫ x, w x * (u i x * u j x)
    rw [← integral_indicator hE]
    exact integral_congr_ae (Eventually.of_forall fun x => (hwf x (fun y => u i y * u j y)).symm)
  have hMatT : featureOperatorMatrix b T = 1 - C := by
    change featureOperatorMatrix b (1 - featureExteriorCovariance E r) = _
    rw [map_sub, map_one, hC]
  have hCunit : IsUnit (1 - C) := hMatT ▸ hT.map (featureOperatorMatrix b)
  have hRatio := tsum_annularFredholmTerm_finiteExteriorMark_ratio u q hE hqE hq' hEI' hCunit
  have hden := tsum_annularFredholmTerm_finiteVoidMark_ne_zero u hE hEI' hCunit
  have hB : (1 - C)⁻¹ʳ = featureOperatorMatrix b T⁻¹ʳ := by
    rw [featureOperatorMatrix_ringInverse b T hT, hMatT]
  have hGram : finiteFeatureKernel u = featureGramKernel r := finiteFeatureKernel_eq_gram b r
  have hCut : (fun p : ℝ × ℝ => ∑ i, u i p.1 *
      (∑ j, ((1 - C)⁻¹ʳ) i j * u j p.2)) = featureResolventKernel E r := by
    funext p
    rw [hB]
    exact matrixTransformedFeature_eq_inner b r T⁻¹ʳ p
  change signedFredholmSeries (finiteFeatureKernel u) (finiteExteriorMark E q) /
    signedFredholmSeries (finiteFeatureKernel u) (finiteExteriorMark E (fun _ => 0)) =
    signedFredholmSeries _ q at hRatio
  rw [hGram, hCut] at hRatio
  have hden' : signedFredholmSeries (featureGramKernel r) (finiteExteriorMark E (fun _ => 0)) ≠ 0 := by
    simpa only [signedFredholmSeries, hGram] using hden
  exact ((div_eq_iff hden').mp hRatio).trans (mul_comm _ _)

end
end JointMoments
