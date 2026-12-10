module

public import SymplecticOrthogonal.JacobiCountBounds
import InverseWishart.FiniteKernelTransport
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi

/-! Diagonal product bounds for the Jacobi correlation determinants. -/

open Filter MeasureTheory Set InverseWishart
open scoped BigOperators ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The Hadamard inequality for real positive semidefinite matrices. -/
theorem det_le_prod_diag_of_posSemidef {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) : A.det ≤ ∏ i, A i i := by
  have hscaled (ε : ℝ) (hε : 0 < ε) : A.det ≤ ∏ i, (A i i + ε) := by
    let d (i : Fin r) := Real.sqrt (A i i + ε)
    let S := Matrix.diagonal fun i => (d i)⁻¹
    have hpos (i : Fin r) : 0 < A i i + ε := add_pos_of_nonneg_of_pos hA.diag_nonneg hε
    have hs (i : Fin r) : 0 < d i := Real.sqrt_pos.2 (hpos i)
    have hs_sq (i : Fin r) : d i ^ 2 = A i i + ε := Real.sq_sqrt (hpos i).le
    have hSstar : S.conjTranspose = S := by simp [S]
    have hB : (S * A * S).PosSemidef := by
      simpa only [hSstar] using hA.mul_mul_conjTranspose_same S
    have hdiag (i : Fin r) : (S * A * S) i i ≤ 1 := by
      simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul]
      calc
        _ = A i i / (A i i + ε) := by
          rw [← hs_sq i]
          field_simp [(hs i).ne']
        _ ≤ 1 := (div_le_one (hpos i)).mpr (le_add_of_nonneg_right hε.le)
    have h := det_le_pow_of_posSemidef hB hdiag
    have hprod : (∏ i, (d i)⁻¹) * (∏ i, (d i)⁻¹) = (∏ i, (A i i + ε))⁻¹ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [← mul_inv, ← pow_two, hs_sq]
    have hdet : (S * A * S).det = A.det / ∏ i, (A i i + ε) := by
      simp only [S, Matrix.det_mul, Matrix.det_diagonal, div_eq_mul_inv, ← hprod]
      ring
    rw [hdet, one_pow] at h
    exact (div_le_one (Finset.prod_pos fun i _ => hpos i)).mp h
  have he : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hlim : Tendsto (fun N : ℕ => ∏ i, (A i i + (1 : ℝ) / (N : ℝ))) atTop
      (𝓝 (∏ i, A i i)) := by
    simpa only [add_zero] using tendsto_finsetProd Finset.univ (fun i _ => he.const_add (A i i))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact hscaled _ (div_pos zero_lt_one (Nat.cast_pos.mpr hN))

/-- The scaled Jacobi determinant is bounded by a product of one-point intensities. -/
theorem scaledJacobiKernelDet_le_prod_diagonal (a b : ℝ) (N : ℕ) {r : ℕ}
    (x : Fin r → Positive) :
    kernelDet (scaledJacobiKernel a b N) x ≤ ∏ i, scaledJacobiKernel a b N (x i) (x i) :=
  det_le_prod_diag_of_posSemidef (scaledJacobiKernel_posSemidef a b N x)

private theorem finiteFactorialTest_one_of_positive {N : ℕ} (g : Positive → ℝ)
    (x : Fin N → ℝ) (hx : ∀ j, 0 < x j) :
    Draft.finiteFactorialTest (fun z : Fin 1 → Positive => g (z 0)) x =
      ∑ j, g ⟨x j, hx j⟩ := by
  let e := @Equiv.uniqueEmbeddingEquivResult (Fin 1) (Fin N) _
  rw [← e.sum_comp (fun j => g ⟨x j, hx j⟩)]
  unfold Draft.finiteFactorialTest
  apply Finset.sum_congr rfl
  intro f _
  rw [dite_eq_left (fun j => hx (f j))]
  rfl

private theorem scaledJacobiKernel_diag_nonneg (a b : ℝ) (N : ℕ) (x : Positive) :
    0 ≤ scaledJacobiKernel a b N x x :=
  (scaledJacobiKernel_posSemidef a b N (fun _ : Fin 1 => x)).diag_nonneg (i := 0)

private theorem finiteFactorialTest_mono {N r : ℕ} {φ ψ : (Fin r → Positive) → ℝ}
    (hle : ∀ x, φ x ≤ ψ x) (x : Fin N → ℝ) :
    Draft.finiteFactorialTest φ x ≤ Draft.finiteFactorialTest ψ x := by
  unfold Draft.finiteFactorialTest
  apply Finset.sum_le_sum
  intro e _
  by_cases he : ∀ j, 0 < x (e j)
  · simpa only [dite_eq_left he] using hle (fun j => ⟨x (e j), he j⟩)
  · simp [he]

private theorem finiteFactorialTest_nonneg {N r : ℕ} {φ : (Fin r → Positive) → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (x : Fin N → ℝ) : 0 ≤ Draft.finiteFactorialTest φ x := by
  have hzero : Draft.finiteFactorialTest (fun _ : Fin r → Positive => 0) x = 0 := by
    unfold Draft.finiteFactorialTest
    simp
  rw [← hzero]
  exact finiteFactorialTest_mono hφ x

private theorem finiteFactorialTest_eq_cap {N r : ℕ} {φ : (Fin r → Positive) → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (x : Fin N → ℝ) :
    ∃ n : ℕ, Draft.finiteFactorialTest (fun z => min (n : ℝ) (φ z)) x =
      Draft.finiteFactorialTest φ x := by
  obtain ⟨n, hn⟩ := exists_nat_ge (Draft.finiteFactorialTest φ x)
  refine ⟨n, ?_⟩
  unfold Draft.finiteFactorialTest
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : ∀ j, 0 < x (e j)
  · simp only [dite_eq_left he]
    apply min_eq_right
    let term (q : Fin r ↪ Fin N) := if h : ∀ j, 0 < x (q j) then φ (fun j => ⟨x (q j), h j⟩) else 0
    have ht (q : Fin r ↪ Fin N) : 0 ≤ term q := by
      unfold term
      split
      · exact hφ _
      · rfl
    have hle := (Finset.single_le_sum (f := term) (fun q _ => ht q) (Finset.mem_univ e)).trans hn
    simpa only [term, dite_eq_left he] using hle
  · simp [he]

private theorem measurable_smul_row (c : ℝ) (N : ℕ) :
    Measurable (fun x : Fin N → ℝ => c • x) := by
  apply Measurable.of_eval
  intro j
  change Measurable (fun x : Fin N → ℝ => c * x j)
  exact measurable_const.mul (measurable_pi_apply j : Measurable (fun x : Fin N → ℝ => x j))

/-- The Jacobi factorial correlation identity extends to every measurable
nonnegative real test by monotone convergence. -/
theorem lintegral_scaledJacobi_factorial_nonnegative (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {N : ℕ} (hN : 0 < N) {r : ℕ} {φ : (Fin r → Positive) → ℝ}
    (hφ : Measurable φ) (hn : ∀ x, 0 ≤ φ x) :
    (∫⁻ x in {x : Fin r → Positive | ∀ i, (x i).val < (N : ℝ) ^ 2},
      ENNReal.ofReal (correlationTest (scaledJacobiKernel a b N) φ x)
      ∂(Measure.pi fun _ : Fin r => positiveLebesgue)) =
      ∫⁻ x, ENNReal.ofReal (Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x)) ∂jacobiLaw N a b := by
  let c : ℝ := (N : ℝ) ^ 2
  have hc : 0 < c := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  let K := scaledJacobiKernel a b N
  let μ := (Measure.pi fun _ : Fin r => positiveLebesgue).restrict {x | ∀ i, (x i).val < c}
  let Q := jacobiLaw N a b
  let g (n : ℕ) (z : Fin r → Positive) := min (n : ℝ) (φ z)
  let f (n : ℕ) (x : Fin N → ℝ) := Draft.finiteFactorialTest (g n) (c • x)
  have hg (n : ℕ) : Measurable (g n) := measurable_const.min hφ
  have hf (n : ℕ) : Measurable (f n) :=
    (InverseWishart.measurable_finiteFactorialTest (N := N) (hg n)).comp (measurable_smul_row c N)
  have hg₀ (n : ℕ) (z : Fin r → Positive) : 0 ≤ g n z := le_min (Nat.cast_nonneg n) (hn z)
  have hd (z : Fin r → Positive) : 0 ≤ kernelDet K z := (scaledJacobiKernel_posSemidef a b N z).det_nonneg
  have hpoint (n : ℕ) : (∫⁻ z, ENNReal.ofReal (g n z * kernelDet K z) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (f n x) ∂Q := by
    have hnb (z : Fin r → Positive) : ‖g n z‖ ≤ (n : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ n z)]
      exact min_le_left ..
    obtain ⟨hI, hJ, hE⟩ := finiteJacobiScaledPositiveCorrelation_bounded ha hb hc N r (g n) (hg n) hnb
    have hg_nn : ∀ᵐ z ∂μ, 0 ≤ g n z * kernelDet K z :=
      ae_of_all _ fun z => mul_nonneg (hg₀ n z) (hd z)
    have hf_nn : ∀ᵐ x ∂Q, 0 ≤ f n x :=
      ae_of_all _ fun x => finiteFactorialTest_nonneg (hg₀ n) (c • x)
    have hJ' : Integrable (fun z => g n z * kernelDet K z) μ := hJ
    have hI' : Integrable (f n) Q := hI
    calc
      _ = ENNReal.ofReal (∫ z, g n z * kernelDet K z ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hJ' hg_nn).symm
      _ = ENNReal.ofReal (∫ x, f n x ∂Q) := congrArg ENNReal.ofReal hE.symm
      _ = _ := ofReal_integral_eq_lintegral_ofReal hI' hf_nn
  let G (n : ℕ) (z : Fin r → Positive) := ENNReal.ofReal (g n z * kernelDet K z)
  let F (n : ℕ) (x : Fin N → ℝ) := ENNReal.ofReal (f n x)
  have hG (n : ℕ) : Measurable (G n) :=
    (measurable_correlationTest (measurable_scaledJacobiKernel a b N) (hg n)).ennreal_ofReal
  have hF (n : ℕ) : Measurable (F n) := (hf n).ennreal_ofReal
  have hgm : Monotone G := by
    intro m n hmn z
    exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
      (min_le_min (Nat.cast_le.mpr hmn) le_rfl) (hd z)
  have hfm : Monotone F := by
    intro m n hmn x
    exact ENNReal.ofReal_le_ofReal <| finiteFactorialTest_mono
      (fun z => min_le_min (Nat.cast_le.mpr hmn) le_rfl) (c • x)
  have hgsup (z : Fin r → Positive) : (⨆ n, G n z) = ENNReal.ofReal (φ z * kernelDet K z) := by
    obtain ⟨n, hz⟩ := exists_nat_ge (φ z)
    apply le_antisymm
      (iSup_le fun n => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right ..) (hd z)))
    exact (show G n z = _ by simp only [G, g, min_eq_right hz]).ge.trans (le_iSup (G · z) n)
  have hfsup (x : Fin N → ℝ) : (⨆ n, F n x) = ENNReal.ofReal (Draft.finiteFactorialTest φ (c • x)) := by
    obtain ⟨n, hx⟩ := finiteFactorialTest_eq_cap hn (c • x)
    apply le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal
      (finiteFactorialTest_mono (fun z => min_le_right _ _) (c • x)))
    exact (congrArg ENNReal.ofReal hx).ge.trans (le_iSup (F · x) n)
  change (∫⁻ z, ENNReal.ofReal (φ z * kernelDet K z) ∂μ) = _
  calc
    _ = ∫⁻ z, ⨆ n, G n z ∂μ := lintegral_congr fun z => (hgsup z).symm
    _ = ⨆ n, ∫⁻ z, G n z ∂μ := lintegral_iSup hG hgm
    _ = ⨆ n, ∫⁻ x, F n x ∂Q := iSup_congr hpoint
    _ = ∫⁻ x, ⨆ n, F n x ∂Q := (lintegral_iSup hF hfm).symm
    _ = _ := lintegral_congr hfsup

/-- A nonnegative one-point weight on the scaled configuration equals the one-point intensity
integral, including when it is interpreted as an extended integral. -/
theorem lintegral_scaledJacobi_onePoint (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {N : ℕ} (hN : 0 < N) (g : Positive → ℝ) (hg : Measurable g) (hg₀ : ∀ z, 0 ≤ g z) :
    (∫⁻ x in {x : Positive | x.val < (N : ℝ) ^ 2},
      ENNReal.ofReal (g x * scaledJacobiKernel a b N x x) ∂positiveLebesgue) =
      ∫⁻ x, ENNReal.ofReal (Draft.finiteFactorialTest (fun z : Fin 1 → Positive => g (z 0))
        (((N : ℝ) ^ 2) • x)) ∂jacobiLaw N a b := by
  let c : ℝ := (N : ℝ) ^ 2
  have hc : 0 < c := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  let μ₁ := Measure.pi fun _ : Fin 1 => positiveLebesgue
  let S : Set Positive := {x | x.val < c}
  let T : Set (Fin 1 → Positive) := {x | ∀ j, (x j).val < c}
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Positive)
  have he : MeasurePreserving e μ₁ positiveLebesgue := measurePreserving_piUnique _
  have hT : T = e ⁻¹' S := by
    ext x
    change (∀ j, (x j).val < c) ↔ (x 0).val < c
    exact ⟨fun h => h 0, fun h j => by simpa only [Subsingleton.elim j (0 : Fin 1)] using h⟩
  have hmap : (μ₁.restrict T).map e = positiveLebesgue.restrict S := by
    rw [hT, ← e.measurableEmbedding.restrict_map, he.map_eq]
  let φ (z : Fin 1 → Positive) := g (z 0)
  have hφ : Measurable φ := hg.comp (measurable_pi_apply 0)
  have hφ₀ (z : Fin 1 → Positive) : 0 ≤ φ z := hg₀ (z 0)
  change (∫⁻ x, ENNReal.ofReal (g x * scaledJacobiKernel a b N x x) ∂positiveLebesgue.restrict S) = _
  rw [← hmap, e.measurableEmbedding.lintegral_map]
  calc
    _ = ∫⁻ z, ENNReal.ofReal (correlationTest (scaledJacobiKernel a b N) φ z) ∂μ₁.restrict T := by
      apply lintegral_congr
      intro z
      unfold correlationTest
      rw [Matrix.det_fin_one]
      rfl
    _ = ∫⁻ x, ENNReal.ofReal (Draft.finiteFactorialTest φ (c • x)) ∂jacobiLaw N a b :=
      lintegral_scaledJacobi_factorial_nonnegative a b ha hb hN hφ hφ₀

/-- The scaled inverse-power expectation equals the one-point intensity
integral, including when it is interpreted as an extended integral. -/
theorem lintegral_scaledJacobi_onePoint_inversePower (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (∫⁻ x in {x : Positive | x.val < (N : ℝ) ^ 2},
      ENNReal.ofReal (x.val⁻¹ ^ k * scaledJacobiKernel a b N x x) ∂positiveLebesgue) =
      ∫⁻ x, ENNReal.ofReal (scaledJacobiPowerSum k x) ∂jacobiLaw N a b := by
  rw [lintegral_scaledJacobi_onePoint a b ha hb hN (fun x => x.val⁻¹ ^ k)
    (measurable_subtype_coe.inv.pow_const k) (fun z => pow_nonneg (inv_nonneg.mpr z.property.le) _)]
  apply lintegral_congr_ae
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
  congr 1
  exact finiteFactorialTest_one_of_positive (fun z => z.val⁻¹ ^ k) _ fun j =>
    mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hN)) (hx.2 j)

private theorem scaledJacobiPowerSum_le_one_add_first_pow {N k α : ℕ} (hN : 0 < N)
    (hk : 1 ≤ k) (hkα : k ≤ α) {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) :
    scaledJacobiPowerSum k x ≤ 1 + scaledJacobiPowerSum 1 x ^ α := by
  let y : Fin N → ℝ := fun j => (N : ℝ) ^ 2 * x j
  have hY (j : Fin N) : 0 < y j := mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hN)) (hx j)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  refine (finitePowerSum_le_first_pow y hY j).trans ?_
  have hy : 0 ≤ finitePowerSum 1 y := nonneg_finitePowerSum 1 y (fun i => (hY i).le)
  change finitePowerSum 1 y ^ (j + 1) ≤ 1 + finitePowerSum 1 y ^ α
  by_cases h : finitePowerSum 1 y ≤ 1
  · exact (pow_le_one₀ hy h).trans (le_add_of_nonneg_right (pow_nonneg hy _))
  · exact (pow_le_pow_right₀ (le_of_not_ge h) hkα).trans (le_add_of_nonneg_left zero_le_one)

private theorem lintegral_scaledJacobiPowerSum_le (a b : ℝ) {N : ℕ} (hN : 0 < N)
    (ha : -1 < a) (hb : -1 < b) {k α : ℕ} (hk : 1 ≤ k) (hkα : k ≤ α) (D : NNReal)
    (hD : (∫⁻ x, ENNReal.ofReal (Real.rpow (scaledJacobiPowerSum 1 x) α) ∂jacobiLaw N a b) ≤ D) :
    (∫⁻ x, ENNReal.ofReal (scaledJacobiPowerSum k x) ∂jacobiLaw N a b) ≤
      ENNReal.ofReal (1 + (D : ℝ)) := by
  let : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  let F (x : Fin N → ℝ) := scaledJacobiPowerSum 1 x ^ α
  have hFm : Measurable F := by
    change Measurable (fun x : Fin N → ℝ => scaledJacobiPowerSum 1 x ^ α)
    simp_rw [scaledJacobiPowerSum_eq]
    exact ((measurable_finitePowerSum N 1).div_const _).pow_const α
  have hDF : (∫⁻ x, ENNReal.ofReal (F x) ∂jacobiLaw N a b) ≤ (D : ℝ≥0∞) := by
    change (∫⁻ x, ENNReal.ofReal (scaledJacobiPowerSum 1 x ^ (α : ℝ)) ∂jacobiLaw N a b) ≤ _ at hD
    simpa only [F, Real.rpow_natCast] using hD
  calc
    _ ≤ ∫⁻ x, 1 + ENNReal.ofReal (F x) ∂jacobiLaw N a b := by
      apply lintegral_mono_ae
      filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
      have hFx : 0 ≤ F x := by
        apply pow_nonneg
        rw [scaledJacobiPowerSum_eq]
        exact div_nonneg (nonneg_finitePowerSum 1 x (fun i => (hx.2 i).le)) (by positivity)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hFx]
      exact ENNReal.ofReal_le_ofReal (scaledJacobiPowerSum_le_one_add_first_pow hN hk hkα hx.2)
    _ ≤ 1 + (D : ℝ≥0∞) := by
      rw [lintegral_add_right _ hFm.ennreal_ofReal, lintegral_const, measure_univ, mul_one]
      exact add_le_add_right hDF 1
    _ = _ := by simp [ENNReal.ofReal_add]

/-- The uniform bound on the first scaled power sum bounds every positive
integer one-point weight up to the same exponent. -/
theorem scaledJacobi_onePoint_inversePower_bound (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    (α : ℕ) (hα : 1 ≤ α) (hαa : (α : ℝ) < a + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ (k : ℕ), 1 ≤ k → k ≤ α →
      IntegrableOn (fun x : Positive => x.val⁻¹ ^ k * scaledJacobiKernel a b N x x)
        {x | x.val < (N : ℝ) ^ 2} positiveLebesgue ∧
      (∫ x in {x : Positive | x.val < (N : ℝ) ^ 2},
        x.val⁻¹ ^ k * scaledJacobiKernel a b N x x ∂positiveLebesgue) ≤ C := by
  have ha' : -1 < a := by linarith
  obtain ⟨D, hD⟩ := jacobi_uniformInverseMean a b α ha hb (by exact_mod_cast hα) hαa
  let C := 1 + (D : ℝ)
  have hC : 0 ≤ C := add_nonneg zero_le_one D.coe_nonneg
  refine ⟨C, hC, ?_⟩
  intro N hN k hk hkα
  let W : Set Positive := {x | x.val < (N : ℝ) ^ 2}
  let g (x : Positive) := x.val⁻¹ ^ k * scaledJacobiKernel a b N x x
  have hInv : Measurable (fun x : Positive => x.val⁻¹ ^ k) :=
    ((measurable_subtype_coe : Measurable (fun x : Positive => x.val)).inv).pow_const k
  have hDiag : Measurable (fun x : Positive => scaledJacobiKernel a b N x x) := by
    change Measurable ((fun p : Positive × Positive => scaledJacobiKernel a b N p.1 p.2) ∘ Function.diag)
    exact (measurable_scaledJacobiKernel a b N).comp measurable_diag
  have hg : Measurable g := hInv.mul hDiag
  have hgn : ∀ᵐ x ∂positiveLebesgue.restrict W, 0 ≤ g x :=
    ae_of_all _ fun x => mul_nonneg (pow_nonneg (inv_nonneg.mpr x.property.le) _)
      (scaledJacobiKernel_diag_nonneg a b N x)
  have hmass : (∫⁻ x in W, ENNReal.ofReal (g x) ∂positiveLebesgue) ≤ ENNReal.ofReal C :=
    (lintegral_scaledJacobi_onePoint_inversePower a b ha' hb hN k).le.trans
      (lintegral_scaledJacobiPowerSum_le a b hN ha' hb hk hkα D (hD N))
  have hI : IntegrableOn g W positiveLebesgue :=
    (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hgn).mp
      (hmass.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨hI, (ENNReal.ofReal_le_ofReal_iff hC).mp
    ((ofReal_integral_eq_lintegral_ofReal hI hgn).le.trans hmass)⟩

/-- The weighted Jacobi projection integral factors into bounded one-point
integrals after the Hadamard inequality. -/
private theorem integral_scaledJacobi_weighted_correlation_le (a b : ℝ)
    (N r : ℕ) (w : Fin r → Positive → ℝ)
    (hw : ∀ i, Measurable (w i)) (hw₀ : ∀ i z, 0 ≤ w i z) {C : ℝ}
    (hOne : ∀ i,
      IntegrableOn (fun z => w i z * scaledJacobiKernel a b N z z)
        {x : Positive | x.val < (N : ℝ) ^ 2} positiveLebesgue ∧
      (∫ z in {x : Positive | x.val < (N : ℝ) ^ 2},
        w i z * scaledJacobiKernel a b N z z ∂positiveLebesgue) ≤ C) :
      IntegrableOn (fun x : Fin r → Positive =>
        (∏ i, w i (x i)) * kernelDet (scaledJacobiKernel a b N) x)
        {x | ∀ i, (x i).val < (N : ℝ) ^ 2}
        (Measure.pi fun _ : Fin r => positiveLebesgue) ∧
      (∫ x in {x : Fin r → Positive | ∀ i, (x i).val < (N : ℝ) ^ 2},
        (∏ i, w i (x i)) * kernelDet (scaledJacobiKernel a b N) x
        ∂(Measure.pi fun _ : Fin r => positiveLebesgue)) ≤ C ^ r := by
  let S : Set Positive := {x | x.val < (N : ℝ) ^ 2}
  let K := scaledJacobiKernel a b N
  let g (i : Fin r) (z : Positive) := w i z * K z z
  let φ (x : Fin r → Positive) := ∏ i, w i (x i)
  let μ : Measure (Fin r → Positive) := Measure.pi fun _ : Fin r => positiveLebesgue.restrict S
  have hSet : {x : Fin r → Positive | ∀ i, (x i).val < (N : ℝ) ^ 2} = univ.pi (fun _ => S) := by
    ext x
    simp [S]
  have hg (i : Fin r) : IntegrableOn (g i) S positiveLebesgue ∧
      (∫ x in S, g i x ∂positiveLebesgue) ≤ C := hOne i
  have hg_nn (i : Fin r) (z : Positive) : 0 ≤ g i z :=
    mul_nonneg (hw₀ i z) (scaledJacobiKernel_diag_nonneg a b N z)
  have hG : Integrable (fun x => ∏ i, g i (x i)) μ :=
    Integrable.fintype_prod fun i => (hg i).1
  have hφ : Measurable φ := Finset.measurable_prod _ fun i _ =>
    (hw i).comp (measurable_pi_apply i)
  have hdom (x : Fin r → Positive) : ‖φ x * kernelDet K x‖ ≤ ∏ i, g i (x i) := by
    have hφ_nn : 0 ≤ φ x := Finset.prod_nonneg fun i _ => hw₀ i (x i)
    have hDet : 0 ≤ kernelDet K x := (scaledJacobiKernel_posSemidef a b N x).det_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hφ_nn hDet)]
    calc
      _ ≤ φ x * ∏ i, K (x i) (x i) := by
        exact mul_le_mul_of_nonneg_left (scaledJacobiKernelDet_le_prod_diagonal a b N x) hφ_nn
      _ = _ := by simp [φ, g, Finset.prod_mul_distrib]
  have hI : Integrable (fun x => φ x * kernelDet K x) μ := hG.mono'
    (measurable_correlationTest (measurable_scaledJacobiKernel a b N) hφ).aestronglyMeasurable
    (ae_of_all _ hdom)
  rw [hSet]
  change Integrable _ ((Measure.pi fun _ : Fin r => positiveLebesgue).restrict _) ∧
    (∫ x, φ x * kernelDet K x ∂((Measure.pi fun _ : Fin r => positiveLebesgue).restrict _)) ≤ C ^ r
  rw [Measure.restrict_pi_pi]
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ x, ∏ i, g i (x i) ∂μ := integral_mono hI hG fun x => (le_abs_self _).trans (hdom x)
    _ = ∏ i, ∫ x in S, g i x ∂positiveLebesgue := integral_fintype_prod_eq_prod g
    _ ≤ ∏ _ : Fin r, C := Finset.prod_le_prod₀ (fun i _ => integral_nonneg (hg_nn i))
      (fun i _ => (hg i).2)
    _ = C ^ r := by simp

/-- Products of nonnegative weights on distinct labelled Jacobi particles have
the same uniform exponential bound as their weighted correlation integrals. -/
theorem integral_scaledJacobi_weighted_factorial_le (a b : ℝ)
    (ha : -1 < a) (hb : -1 < b) (N r : ℕ) (hN : 0 < N) (w : Fin r → Positive → ℝ)
    (hw : ∀ i, Measurable (w i)) (hw₀ : ∀ i z, 0 ≤ w i z) {C : ℝ} (hC : 0 ≤ C)
    (hOne : ∀ i,
      IntegrableOn (fun z => w i z * scaledJacobiKernel a b N z z)
        {x : Positive | x.val < (N : ℝ) ^ 2} positiveLebesgue ∧
      (∫ z in {x : Positive | x.val < (N : ℝ) ^ 2},
        w i z * scaledJacobiKernel a b N z z ∂positiveLebesgue) ≤ C) :
      let φ (x : Fin r → Positive) := ∏ i, w i (x i)
      Integrable (fun x => Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x)) (jacobiLaw N a b) ∧
      (∫ x, Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x) ∂jacobiLaw N a b) ≤ C ^ r := by
  intro φ
  let f (x : Fin N → ℝ) := Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x)
  let T : Set (Fin r → Positive) := {x | ∀ i, (x i).val < (N : ℝ) ^ 2}
  let μ := (Measure.pi fun _ : Fin r => positiveLebesgue).restrict T
  let g := correlationTest (scaledJacobiKernel a b N) φ
  have hφ : Measurable φ := Finset.measurable_prod _ fun i _ =>
    (hw i).comp (measurable_pi_apply i)
  have hφ₀ (x : Fin r → Positive) : 0 ≤ φ x := Finset.prod_nonneg fun i _ => hw₀ i (x i)
  have hfm : Measurable f :=
    (InverseWishart.measurable_finiteFactorialTest (N := N) hφ).comp (measurable_smul_row _ N)
  have hf₀ : ∀ᵐ x ∂jacobiLaw N a b, 0 ≤ f x :=
    ae_of_all _ fun x => finiteFactorialTest_nonneg hφ₀ _
  have hg₀ : ∀ᵐ x ∂μ, 0 ≤ g x := ae_of_all _ fun x =>
    mul_nonneg (hφ₀ x) (scaledJacobiKernel_posSemidef a b N x).det_nonneg
  obtain ⟨hI, hbound⟩ := integral_scaledJacobi_weighted_correlation_le a b N r w hw hw₀ hOne
  have hI' : Integrable g μ := hI
  have hEq : (∫⁻ x, ENNReal.ofReal (f x) ∂jacobiLaw N a b) =
      ENNReal.ofReal (∫ x, g x ∂μ) :=
    (lintegral_scaledJacobi_factorial_nonnegative a b ha hb hN hφ hφ₀).symm.trans
      (ofReal_integral_eq_lintegral_ofReal hI' hg₀).symm
  have hfI : Integrable f (jacobiLaw N a b) :=
    (lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable hf₀).mp (hEq.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hfI, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hC _)).mp
  exact (ofReal_integral_eq_lintegral_ofReal hfI hf₀).le.trans (hEq.le.trans (ENNReal.ofReal_le_ofReal hbound))

/-- The weighted Jacobi projection integral factors into bounded one-point
integrals after the Hadamard inequality. -/
theorem integral_scaledJacobi_inversePower_correlation_le (a b : ℝ)
    (ha : 0 < a) (hb : -1 < b) (α : ℕ) (hα : 1 ≤ α) (hαa : (α : ℝ) < a + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ (r : ℕ) (θ : Fin r → ℕ),
      (∀ i, 1 ≤ θ i ∧ θ i ≤ α) →
      IntegrableOn (fun x : Fin r → Positive =>
        (∏ i, (x i).val⁻¹ ^ θ i) * kernelDet (scaledJacobiKernel a b N) x)
        {x | ∀ i, (x i).val < (N : ℝ) ^ 2}
        (Measure.pi fun _ : Fin r => positiveLebesgue) ∧
      (∫ x in {x : Fin r → Positive | ∀ i, (x i).val < (N : ℝ) ^ 2},
        (∏ i, (x i).val⁻¹ ^ θ i) * kernelDet (scaledJacobiKernel a b N) x
        ∂(Measure.pi fun _ : Fin r => positiveLebesgue)) ≤ C ^ r := by
  obtain ⟨C, hC, hOne⟩ := scaledJacobi_onePoint_inversePower_bound a b ha hb α hα hαa
  refine ⟨C, hC, fun N hN r θ hθ => ?_⟩
  exact integral_scaledJacobi_weighted_correlation_le a b N r
    (fun i z => z.val⁻¹ ^ θ i) (fun i => measurable_subtype_coe.inv.pow_const (θ i))
    (fun i z => pow_nonneg (inv_nonneg.mpr z.property.le) _)
    (fun i => hOne N hN (θ i) (hθ i).1 (hθ i).2)

/-- Products of inverse powers on distinct labelled Jacobi particles have
the same uniform exponential bound as their weighted correlation integrals. -/
theorem integral_scaledJacobi_inversePower_factorial_le (a b : ℝ)
    (ha : 0 < a) (hb : -1 < b) (α : ℕ) (hα : 1 ≤ α) (hαa : (α : ℝ) < a + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ (r : ℕ) (θ : Fin r → ℕ),
      (∀ i, 1 ≤ θ i ∧ θ i ≤ α) →
      let φ (x : Fin r → Positive) := ∏ i, (x i).val⁻¹ ^ θ i
      Integrable (fun x => Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x)) (jacobiLaw N a b) ∧
      (∫ x, Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x) ∂jacobiLaw N a b) ≤ C ^ r := by
  obtain ⟨C, hC, hOne⟩ := scaledJacobi_onePoint_inversePower_bound a b ha hb α hα hαa
  refine ⟨C, hC, fun N hN r θ hθ => ?_⟩
  exact integral_scaledJacobi_weighted_factorial_le a b (by linarith) hb N r hN
    (fun i z => z.val⁻¹ ^ θ i) (fun i => measurable_subtype_coe.inv.pow_const (θ i))
    (fun i z => pow_nonneg (inv_nonneg.mpr z.property.le) _) hC
    (fun i => hOne N hN (θ i) (hθ i).1 (hθ i).2)

/-- The one-point weight dominates both the first reciprocal and its admissible
real power. The first power controls the small reciprocals. -/
def jacobiReciprocalEnvelope (q : ℝ) (u : ℝ) : ℝ := max u (u ^ q)

theorem measurable_jacobiReciprocalEnvelope (q : ℝ) :
    Measurable (jacobiReciprocalEnvelope q) :=
  measurable_id.max (measurable_id.pow_const q)

theorem jacobiReciprocalEnvelope_nonneg (q : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ jacobiReciprocalEnvelope q u :=
  hu.trans (le_max_left _ _)

private theorem sum_jacobiReciprocalEnvelope_le {q : ℝ} (hq : 1 ≤ q) {N : ℕ}
    (u : Fin N → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (∑ i, jacobiReciprocalEnvelope q (u i)) ≤ (∑ i, u i) + (∑ i, u i) ^ q := by
  have hs : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => hu i
  have hpow (v : ℝ) (hv : 0 ≤ v) : v ^ q = v * v ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    rw [Real.rpow_add' hv (by linarith), Real.rpow_one, mul_comm]
  calc
    _ ≤ ∑ i, (u i + u i ^ q) := Finset.sum_le_sum fun i _ => max_le
      (le_add_of_nonneg_right (Real.rpow_nonneg (hu i) q)) (le_add_of_nonneg_left (hu i))
    _ = (∑ i, u i) + ∑ i, u i ^ q := Finset.sum_add_distrib
    _ ≤ _ := by
      apply add_le_add_right
      rw [hpow _ hs, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [hpow _ (hu i)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hu i)
          (Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)) (by linarith)) (hu i)

theorem scaledJacobi_onePoint_envelope_bound (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    (q : ℝ) (hq : 1 ≤ q) (hqa : q < a + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N →
      IntegrableOn (fun x : Positive => jacobiReciprocalEnvelope q x.val⁻¹ *
        scaledJacobiKernel a b N x x)
        {x | x.val < (N : ℝ) ^ 2} positiveLebesgue ∧
      (∫ x in {x : Positive | x.val < (N : ℝ) ^ 2},
        jacobiReciprocalEnvelope q x.val⁻¹ * scaledJacobiKernel a b N x x
        ∂positiveLebesgue) ≤ C := by
  obtain ⟨D, hD⟩ := jacobi_uniformInverseMean a b q ha hb hq hqa
  obtain ⟨D₁, hD₁⟩ := jacobi_uniformInverseMean a b 1 ha hb le_rfl (by linarith)
  refine ⟨(D₁ : ℝ) + (D : ℝ), by positivity, fun N hN => ?_⟩
  let S : Set Positive := {x | x.val < (N : ℝ) ^ 2}
  let w (z : Positive) := jacobiReciprocalEnvelope q z.val⁻¹
  let g (z : Positive) := w z * scaledJacobiKernel a b N z z
  let F (x : Fin N → ℝ) := scaledJacobiPowerSum 1 x
  have hF : Measurable F := by
    simp_rw [F, scaledJacobiPowerSum_eq]
    exact (measurable_finitePowerSum N 1).div_const _
  have hw : Measurable w := (measurable_jacobiReciprocalEnvelope q).comp measurable_subtype_coe.inv
  have hw₀ (z : Positive) : 0 ≤ w z := jacobiReciprocalEnvelope_nonneg q
    (inv_nonneg.mpr z.property.le)
  have hdiag : Measurable (fun x : Positive => scaledJacobiKernel a b N x x) := by
    change Measurable ((fun p : Positive × Positive => scaledJacobiKernel a b N p.1 p.2) ∘ Function.diag)
    exact (measurable_scaledJacobiKernel a b N).comp measurable_diag
  have hg : Measurable g := hw.mul hdiag
  have hg₀ : ∀ᵐ x ∂positiveLebesgue.restrict S, 0 ≤ g x :=
    ae_of_all _ fun x => mul_nonneg (hw₀ x) (scaledJacobiKernel_diag_nonneg a b N x)
  have hD₁' : (∫⁻ x, ENNReal.ofReal (F x) ∂jacobiLaw N a b) ≤ (D₁ : ℝ≥0∞) := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal (Real.rpow (scaledJacobiPowerSum 1 x) 1) ∂jacobiLaw N a b :=
        lintegral_congr fun x => congrArg ENNReal.ofReal (Real.rpow_one _).symm
      _ ≤ _ := hD₁ N
  have hmass : (∫⁻ x in S, ENNReal.ofReal (g x) ∂positiveLebesgue) ≤
      ENNReal.ofReal ((D₁ : ℝ) + (D : ℝ)) := by
    change (∫⁻ x in S, ENNReal.ofReal (w x * scaledJacobiKernel a b N x x) ∂positiveLebesgue) ≤ _
    rw [lintegral_scaledJacobi_onePoint a b (show -1 < a by linarith) hb hN w hw hw₀]
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (F x) + ENNReal.ofReal (F x ^ q) ∂jacobiLaw N a b := by
        apply lintegral_mono_ae
        filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
        let y : Fin N → ℝ := ((N : ℝ) ^ 2) • x
        have hy (j : Fin N) : 0 < y j :=
          mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hN)) (hx.2 j)
        have hFy : F x = ∑ i, (y i)⁻¹ := by
          simp only [F, scaledJacobiPowerSum, finitePowerSum, pow_one, y, Pi.smul_apply, smul_eq_mul]
        have hF₀ : 0 ≤ F x := hFy ▸ Finset.sum_nonneg fun j _ => inv_nonneg.mpr (hy j).le
        rw [← ENNReal.ofReal_add hF₀ (Real.rpow_nonneg hF₀ _)]
        apply ENNReal.ofReal_le_ofReal
        rw [finiteFactorialTest_one_of_positive w y hy, hFy]
        exact sum_jacobiReciprocalEnvelope_le hq (fun j => (y j)⁻¹)
          (fun j => inv_nonneg.mpr (hy j).le)
      _ ≤ (D₁ : ℝ≥0∞) + (D : ℝ≥0∞) := by
        rw [lintegral_add_right _ (hF.pow_const q).ennreal_ofReal]
        exact add_le_add hD₁' (hD N)
      _ = _ := by simp [ENNReal.ofReal_add]
  have hI : IntegrableOn g S positiveLebesgue :=
    (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hg₀).mp
      (hmass.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hI, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal hI hg₀).le.trans hmass

end SymplecticOrthogonal
