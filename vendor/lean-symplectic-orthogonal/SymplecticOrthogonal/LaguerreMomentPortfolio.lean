import SymplecticOrthogonal.LaguerreCornerLaw
import SymplecticOrthogonal.LaguerreMomentAssembly
import SymplecticOrthogonal.LaguerreSpectralLimit

/-! The inverse-Laguerre inputs to Proposition 1.4. This consumer uses the
pinned legacy matrix law and Bessel boundary modules. -/

open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace SymplecticOrthogonal

open ExchangeableArrays

noncomputable section

private def orderedCornerSpectrum (N : ℕ) (H : InfiniteHermitian) : Fin N → ℝ :=
  (OV.MatrixModel.eigenvalues (hermitianCorner N H)).x

private theorem measurable_orderedCornerSpectrum (N : ℕ) :
    Measurable (orderedCornerSpectrum N) :=
  OV.Tuple.measurable_x.comp
    ((OV.MatrixModel.measurable_eigenvalues N).comp (measurable_hermitianCorner N))

private theorem elementaryOfCorner_eq_ordered (N k : ℕ) (H : InfiniteHermitian) :
    elementaryOfCorner N k H = finiteElementary k (orderedCornerSpectrum N H) := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  let p : Equiv.Perm (Fin N) := e.trans (finCongr (Fintype.card_fin N))
  have h : (corner_isHermitian N H).eigenvalues = orderedCornerSpectrum N H ∘ p := by
    funext i
    simp [orderedCornerSpectrum, OV.MatrixModel.eigenvalues, hermitianCorner,
      Matrix.IsHermitian.eigenvalues, p, e]
  change finiteElementary k (corner_isHermitian N H).eigenvalues = _
  rw [h]
  exact finiteElementary_comp_equiv k (orderedCornerSpectrum N H) p

private theorem re_det_corner_eq_ordered (N : ℕ) (H : InfiniteHermitian) :
    (corner N H).det.re = ∏ i, orderedCornerSpectrum N H i := by
  rw [(corner_isHermitian N H).det_eq_prod_eigenvalues]
  calc
    _ = ∏ i, (corner_isHermitian N H).eigenvalues i := by
      exact congrArg Complex.re (Complex.ofReal_prod _ _).symm
    _ = _ := OV.MatrixModel.prod_eigenvalues (hermitianCorner N H) id

private theorem ae_inverseLaguerre_spectrum_positive (a : ℝ) (N : ℕ) :
    ∀ᵐ y ∂InverseWishart.inverseLaguerreEigenvalueLaw a N, ∀ j, 0 < y j := by
  unfold InverseWishart.inverseLaguerreEigenvalueLaw InverseWishart.normalize
  apply Measure.ae_smul_measure
  refine ((ae_restrict_mem (InverseWishart.measurableSet_positiveChamber N)).mono
    fun _ hy => hy.2).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private theorem memLp_inverseLaguerreMatrixLaw_det (a : ℝ) (ha : -1 < a)
    (n p : ℕ) (hp : 0 < p) (hpa : (p : ℝ) < a + 1) :
    MemLp (fun H => (corner (n + 1) H).det.re) (p : ℝ≥0∞)
      (inverseLaguerreMatrixLaw a ha).toMeasure := by
  let σ := InverseWishart.inverseLaguerreEigenvalueLaw a (n + 1)
  let f (y : Fin (n + 1) → ℝ) : ℝ := ∏ j, y j
  have hf : Measurable f := by unfold f; fun_prop
  have hI := integrable_inverseLaguerre_scaledDetPow (Nat.succ_pos n) p hpa
  have hL : MemLp f (p : ℝ≥0∞) σ := by
    apply (integrable_norm_rpow_iff hf.aestronglyMeasurable
      (by exact_mod_cast hp.ne') (by simp)).mp
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    refine (hI.const_mul (((2 : ℝ) ^ (n + 1)) ^ p)).congr ?_
    filter_upwards [ae_inverseLaguerre_spectrum_positive a (n + 1)] with y hy
    unfold f
    rw [Real.norm_of_nonneg (prod_nonneg fun j _ => (hy j).le), prod_div_distrib, prod_const,
      card_univ, Fintype.card_fin, ← mul_pow]
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ (n + 1) ≠ 0)]
  have hSpec := inverseLaguerreMatrixLaw_map_cornerSpectrumRow a ha n
  change (inverseLaguerreMatrixLaw a ha).toMeasure.map (orderedCornerSpectrum (n + 1)) = σ at hSpec
  rw [← hSpec] at hL
  exact MemLp.ae_eq (ae_of_all _ fun H => (re_det_corner_eq_ordered (n + 1) H).symm)
    (hL.comp_of_map (measurable_orderedCornerSpectrum _).aemeasurable)

private theorem halfCornerVector_eq_spectrum (m N : ℕ) (H : InfiniteHermitian) :
    halfCornerVector m N H = scaledInverseLaguerreElementaryVector m (orderedCornerSpectrum N H) := by
  funext j
  rw [scaledInverseLaguerreElementaryVector_eq_div, finiteElementary_div_const]
  unfold halfCornerVector scaledElementaryOfCorner
  rw [elementaryOfCorner_eq_ordered]
  have hn : (((j.val + 1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  by_cases hN : N = 0
  · simp [hN]
  · have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    field_simp [hn, hNR]


 
theorem proposition1_4 : Proposition1_4 := by
  apply proposition1_4_of_matrix_limits
  intro m a h ν ha hν hlast hH
  have ha' : -1 < a := by linarith
  refine ⟨inverseLaguerreMatrixLaw a ha', inverseLaguerreMatrixLaw_invariant a ha', ?_, ?_, ?_⟩
  · intro j
    let p := ∑ i, h i
    have hp : 0 < p := (Nat.pos_of_ne_zero hlast).trans_le
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last m)))
    have hpa : (p : ℝ) < a + 1 := by simpa [p] using hH
    simpa only [p, Nat.cast_sum] using memLp_inverseLaguerreMatrixLaw_det a ha' j.val p hp hpa
  · intro f
    have hRow (n : ℕ) :
        (∫ H, f (halfCornerVector (m + 1) (n + 1) H) ∂(inverseLaguerreMatrixLaw a ha').toMeasure) =
          ∫ y, f (scaledInverseLaguerreElementaryVector (m + 1) y)
            ∂InverseWishart.inverseLaguerreEigenvalueLaw a (n + 1) := by
      rw [← inverseLaguerreMatrixLaw_map_cornerSpectrumRow a ha' n]
      change _ = ∫ y, f (scaledInverseLaguerreElementaryVector (m + 1) y)
        ∂((inverseLaguerreMatrixLaw a ha').toMeasure.map (orderedCornerSpectrum (n + 1)))
      symm
      calc
        _ = ∫ H, (f ∘ scaledInverseLaguerreElementaryVector (m + 1))
            (orderedCornerSpectrum (n + 1) H) ∂(inverseLaguerreMatrixLaw a ha').toMeasure :=
          integral_map (measurable_orderedCornerSpectrum _).aemeasurable
            (f.continuous.comp (continuous_scaledInverseLaguerreElementaryVector _ _)).aestronglyMeasurable
        _ = _ := by simp only [Function.comp_apply, halfCornerVector_eq_spectrum]
    simpa only [hRow] using tendsto_inverseLaguerre_elementaryVector a ha' hν (m + 1) f
  · intro N hN
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hQ (H : InfiniteHermitian) :
        (∏ j, elementaryOfCorner (n + 1) (j.val + 1) H ^ h j) / (2 : ℝ) ^ elementaryWeight h =
          ∏ j, finiteElementary (j.val + 1) (fun i => orderedCornerSpectrum (n + 1) H i / 2) ^ h j := by
      simp only [finiteElementary_div_const, elementaryOfCorner_eq_ordered, div_pow,
        prod_div_distrib, ← pow_mul, prod_pow_eq_pow_sum, elementaryWeight]
    rw [← integral_div]
    simp_rw [hQ]
    rw [← integral_inverseLaguerre_elementaryMoment_half_eq_laguerre a (Nat.succ_pos n) h,
      ← inverseLaguerreMatrixLaw_map_cornerSpectrumRow a ha' n]
    change _ = ∫ y, ∏ j, finiteElementary (j.val + 1) (fun i => y i / 2) ^ h j
      ∂((inverseLaguerreMatrixLaw a ha').toMeasure.map (orderedCornerSpectrum (n + 1)))
    have hCont : Continuous (fun y : Fin (n + 1) → ℝ =>
        ∏ j, finiteElementary (j.val + 1) (fun i => y i / 2) ^ h j) := by
      unfold finiteElementary
      exact continuous_finsetProd _ fun j _ =>
        (continuous_finsetSum _ fun S _ =>
          continuous_finsetProd _ fun i _ => (continuous_apply i).div_const _).pow _
    exact (integral_map (measurable_orderedCornerSpectrum _).aemeasurable hCont.aestronglyMeasurable).symm

end

end SymplecticOrthogonal
