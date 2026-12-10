import JointMoments.ConfigurationFromISDE
import JointMoments.TwoPointVariance
import JointMoments.ExteriorSecondMoment
import JointMoments.ConfigurationReflection
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Fin.Tuple.Embedding

/-! The conditional variance argument in AKW, arXiv:2005.13961v2,
Lemma 2.14, equations (21)--(23). The existence of the conditioned
projection and its exact configuration factorial identities are inputs.
The lemmas here retain the signed two-point term and the actual cutoff
limit, rather than replacing the conditional law by an unrelated law. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace JointMoments
noncomputable section

/-- Fatou transfers a uniform square-error bound to an actual almost-sure limit. -/
theorem integral_sq_sub_limit_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (T : ℕ → Ω → ℝ) (L : Ω → ℝ) (hT : ∀ n, Measurable (T n))
    (hL : Measurable L) (hT2 : ∀ n, MemLp (T n) 2 ν)
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun n => T n ω) atTop (𝓝 (L ω)))
    (N n : ℕ) (b : ℝ)
    (hbound : ∀ m, N ≤ m → (∫ ω, (T n ω - T m ω) ^ 2 ∂ν) ≤ b) :
    Integrable (fun ω => (T n ω - L ω) ^ 2) ν ∧
      (∫ ω, (T n ω - L ω) ^ 2 ∂ν) ≤ b := by
  let F : ℕ → Ω → ℝ≥0∞ := fun m ω => ENNReal.ofReal ((T n ω - T m ω) ^ 2)
  let f : Ω → ℝ := fun ω => (T n ω - L ω) ^ 2
  have hf : Measurable f := ((hT n).sub hL).pow_const 2
  have hm (m : ℕ) : Measurable (F m) := (((hT n).sub (hT m)).pow_const 2).ennreal_ofReal
  have hfatou : (∫⁻ ω, ENNReal.ofReal (f ω) ∂ν) ≤
      liminf (fun m => ∫⁻ ω, F m ω ∂ν) atTop := by
    calc
      _ = ∫⁻ ω, liminf (fun m => F m ω) atTop ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with ω hω
        exact ((ENNReal.continuous_ofReal.tendsto _).comp
          ((tendsto_const_nhds.sub hω).pow 2)).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le hm
  have hB : liminf (fun m => ∫⁻ ω, F m ω ∂ν) atTop ≤ ENNReal.ofReal b := by
    apply liminf_le_of_frequently_le'
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop N] with m hmN
    have hi : Integrable (fun ω => (T n ω - T m ω) ^ 2) ν :=
      ((hT2 n).sub (hT2 m)).integrable_sq
    change (∫⁻ ω, ENNReal.ofReal ((T n ω - T m ω) ^ 2) ∂ν) ≤ ENNReal.ofReal b
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun ω => sq_nonneg _) ]
    exact ENNReal.ofReal_le_ofReal (hbound m hmN)
  have hfinite : (∫⁻ ω, ENNReal.ofReal (f ω) ∂ν) < ∞ :=
    lt_of_le_of_lt (hfatou.trans hB) ENNReal.ofReal_lt_top
  have hi : Integrable f ν := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)).mpr hfinite⟩
  refine ⟨hi, ?_⟩
  have hb0 : 0 ≤ b := (integral_nonneg fun ω => sq_nonneg (T n ω - T N ω)).trans (hbound N le_rfl)
  have he := hfatou.trans hB
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun ω => sq_nonneg _)] at he
  exact (ENNReal.ofReal_le_ofReal_iff hb0).mp he

/-- A variance bound for cutoff differences and an actual a.s. cutoff limit
imply convergence in the conditional second moment. -/
theorem cutoff_L2_convergence_of_square_cauchy {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (T : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (hT : ∀ n, Measurable (T n)) (hL : Measurable L)
    (hT2 : ∀ n, MemLp (T n) 2 ν)
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun n => T n ω) atTop (𝓝 (L ω)))
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hbound : ∀ N n m, N ≤ n → N ≤ m → (∫ ω, (T n ω - T m ω) ^ 2 ∂ν) ≤ b N) :
    MemLp L 2 ν ∧ Tendsto (fun n => ∫ ω, (T n ω - L ω) ^ 2 ∂ν) atTop (𝓝 0) := by
  have herror (N n : ℕ) (hn : N ≤ n) := integral_sq_sub_limit_le ν T L hT hL hT2 hlim N n (b N)
    (fun m hm => hbound N n m hn hm)
  have hsub : MemLp (fun ω => T 0 ω - L ω) 2 ν :=
    (memLp_two_iff_integrable_sq (((hT 0).sub hL).aestronglyMeasurable)).mpr (herror 0 0 le_rfl).1
  have hL2 : MemLp L 2 ν := by
    have hh := (hT2 0).sub hsub
    convert hh using 1
    funext ω
    change L ω = T 0 ω - (T 0 ω - L ω)
    ring
  refine ⟨hL2, ?_⟩
  exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _)
    (fun n => (herror n n le_rfl).2) hb

/-- The final strict inequality in (23), after the projection marginal
identity identifies the first weighted two-point integral with the diagonal. -/
theorem conditional_secondMoment_pos_of_projection_formula {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (L : Ω → ℝ) (K : ℝ × ℝ → ℝ) (D : ℝ)
    (hsym : ∀ z, K z.swap = K z)
    (hnonzero : ¬ K =ᵐ[(volume : Measure ℝ).prod volume] 0)
    (hsq : Integrable (fun z => z.1 ^ 2 * K z ^ 2) ((volume : Measure ℝ).prod volume))
    (hcross : Integrable (fun z => z.1 * z.2 * K z ^ 2) ((volume : Measure ℝ).prod volume))
    (hprojection : (∫ z, z.1 ^ 2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume) = D)
    (hformula : (∫ ω, L ω ^ 2 ∂ν) = D -
      ∫ z, z.1 * z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume) :
    0 < ∫ ω, L ω ^ 2 ∂ν := by
  have hstrict := twoPointKernel_strict_inequality K hsym hnonzero hsq hcross
  rw [hprojection] at hstrict
  rw [hformula]
  linarith

/-- Positive conditional second moment excludes an almost-surely zero principal value. -/
theorem not_ae_zero_of_secondMoment_pos {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (L : Ω → ℝ) (hpos : 0 < ∫ ω, L ω ^ 2 ∂ν) :
    ¬ L =ᵐ[ν] 0 := by
  intro he
  have hi : (∫ ω, L ω ^ 2 ∂ν) = 0 := by
    calc
      _ = ∫ ω, (0 : ℝ) ∂ν := integral_congr_ae (he.mono fun ω hω => by simp [hω])
      _ = 0 := integral_zero _ _
  linarith

private theorem sum_embeddings_two {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) :
    (∑ e : Fin 2 ↪ α, f (e 0) * f (e 1)) =
      ∑ a : α, ∑ b : α, if a ≠ b then f a * f b else 0 := by
  classical
  have he := (Function.Embedding.twoEmbeddingEquiv (α := α)).sum_comp
    (fun p : {p : α × α // p.1 ≠ p.2} => f p.val.1 * f p.val.2)
  change (∑ e : Fin 2 ↪ α, f (e 0) * f (e 1)) = _ at he
  rw [he]
  rw [← Finset.sum_subtype ((Finset.univ : Finset (α × α)).filter (fun p => p.1 ≠ p.2))
    (fun p => by simp) (fun p : α × α => f p.1 * f p.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

private theorem sq_sum_eq_diag_add_embeddings {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ a : α, f a) ^ 2 = (∑ a : α, f a ^ 2) +
      ∑ e : Fin 2 ↪ α, f (e 0) * f (e 1) := by
  classical
  rw [sum_embeddings_two, pow_two, Fintype.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have he (b : α) : f a * f b = (if a = b then f a ^ 2 else 0) +
      (if a ≠ b then f a * f b else 0) := by
    by_cases h : a = b
    · simp [h, pow_two]
    · simp [h]
  rw [Finset.sum_congr rfl (fun b _ => he b), Finset.sum_add_distrib]
  simp

/-- The exact finite signed square expansion, with ordered distinct pairs.
There is no factor 1/2 in the two-point factorial statistic. -/
theorem Configuration.pointTestSum_sq (C : Configuration) (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) :
    (C.pointTestSum ε hε f) ^ 2 = C.pointTestSum ε hε (fun x => f x ^ 2) +
      C.factorialStatistic 2 ε hε (fun z => f (z 0) * f (z 1)) := by
  rw [C.factorialStatistic_eq_sum_embeddings]
  have h := sq_sum_eq_diag_add_embeddings (fun x : C.tail ε hε => f x.val)
  rw [Finset.sum_coe_sort (C.tail ε hε) f,
    Finset.sum_coe_sort (C.tail ε hε) (fun x => f x ^ 2)] at h
  exact h

/-- The signed factorial identities give the square moment before the
reflection cancellation and projection marginal are used. -/
theorem integral_pointTestSum_sq_of_factorial_identities
    (ν : Measure Configuration) (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ)
    (D P : ℝ)
    (hdiag : Integrable (fun C : Configuration => C.pointTestSum ε hε (fun x => f x ^ 2)) ν)
    (hpair : Integrable (fun C : Configuration =>
      C.factorialStatistic 2 ε hε (fun z => f (z 0) * f (z 1))) ν)
    (hD : (∫ C, C.pointTestSum ε hε (fun x => f x ^ 2) ∂ν) = D)
    (hP : (∫ C, C.factorialStatistic 2 ε hε (fun z => f (z 0) * f (z 1)) ∂ν) = P) :
    Integrable (fun C : Configuration => (C.pointTestSum ε hε f) ^ 2) ν ∧
      (∫ C, (C.pointTestSum ε hε f) ^ 2 ∂ν) = D + P := by
  have he : (fun C : Configuration => (C.pointTestSum ε hε f) ^ 2) =
      (fun C : Configuration => C.pointTestSum ε hε (fun x => f x ^ 2)) +
        (fun C : Configuration => C.factorialStatistic 2 ε hε (fun z => f (z 0) * f (z 1))) := by
    funext C
    exact C.pointTestSum_sq ε hε f
  rw [he]
  exact ⟨hdiag.add hpair, by rw [integral_add' hdiag hpair, hD, hP]⟩

private theorem norm_toLp_sq_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (f : Ω → ℝ) (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def]
  simp only [RCLike.re_to_real, inner_self_eq_norm_sq_to_K]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  simp [hω, pow_two]

/-- Convergence in the actual squared error implies convergence of square
moments; the argument uses the L² norm, so no unproved exchange of limits remains. -/
theorem tendsto_integral_sq_of_L2_error {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (T : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (hT2 : ∀ n, MemLp (T n) 2 ν) (hL2 : MemLp L 2 ν)
    (herror : Tendsto (fun n => ∫ ω, (T n ω - L ω) ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, T n ω ^ 2 ∂ν) atTop (𝓝 (∫ ω, L ω ^ 2 ∂ν)) := by
  have hnorm (n : ℕ) : ‖(hT2 n).toLp (T n) - hL2.toLp L‖ =
      Real.sqrt (∫ ω, (T n ω - L ω) ^ 2 ∂ν) := by
    rw [← (hT2 n).toLp_sub hL2]
    have hs := norm_toLp_sq_eq_integral_sq ν (T n - L) ((hT2 n).sub hL2)
    change ‖((hT2 n).sub hL2).toLp (T n - L)‖ ^ 2 =
      ∫ ω, (T n ω - L ω) ^ 2 ∂ν at hs
    rw [← hs, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hLp : Tendsto (fun n => (hT2 n).toLp (T n)) atTop (𝓝 (hL2.toLp L)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp_rw [hnorm]
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp herror
  have hh := hLp.norm.pow 2
  simpa only [norm_toLp_sq_eq_integral_sq] using hh

/-- The explicit conditional square-Cauchy estimate proves exactly the
square-moment limit required before equation (23). -/
theorem cutoff_secondMoments_tendsto_of_square_cauchy {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (T : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (hT : ∀ n, Measurable (T n)) (hL : Measurable L)
    (hT2 : ∀ n, MemLp (T n) 2 ν)
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun n => T n ω) atTop (𝓝 (L ω)))
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hbound : ∀ N n m, N ≤ n → N ≤ m → (∫ ω, (T n ω - T m ω) ^ 2 ∂ν) ≤ b N) :
    MemLp L 2 ν ∧ Tendsto (fun n => ∫ ω, T n ω ^ 2 ∂ν) atTop (𝓝 (∫ ω, L ω ^ 2 ∂ν)) := by
  obtain ⟨hL2, he⟩ := cutoff_L2_convergence_of_square_cauchy ν T L hT hL hT2 hlim b hb hbound
  exact ⟨hL2, tendsto_integral_sq_of_L2_error ν T L hT2 hL2 he⟩

/-- The weighted projection marginal turns diagonal integrability into
integrability of x² K(x,y)² on the full two-point space. -/
theorem integrable_weightedKernelSquare_of_projection (K : ℝ × ℝ → ℝ)
    (hK : Measurable K)
    (hprojection : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => K (x, y) ^ 2) ∧
      (∫ y : ℝ, K (x, y) ^ 2) = K (x, x))
    (hdiag : Integrable (fun x : ℝ => x ^ 2 * K (x, x))) :
    Integrable (fun z => z.1 ^ 2 * K z ^ 2) ((volume : Measure ℝ).prod volume) := by
  have hf : Measurable (fun z : ℝ × ℝ => z.1 ^ 2 * K z ^ 2) :=
    (measurable_fst.pow_const 2).mul (hK.pow_const 2)
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hprojection] with x hx
    exact hx.1.const_mul _
  · have he : (fun x : ℝ => x ^ 2 * K (x, x)) =ᵐ[volume]
        (fun x : ℝ => ∫ y : ℝ, ‖x ^ 2 * K (x, y) ^ 2‖) := by
      filter_upwards [hprojection] with x hx
      simp only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg _))]
      rw [integral_const_mul, hx.2]
    exact hdiag.congr he

/-- The precise domination used in AKW p.22: the signed cross term is
bounded by the average of the two diagonal-weighted squares. -/
theorem abs_kernel_cross_le (x y k : ℝ) :
    |x * y * k ^ 2| ≤ (x ^ 2 * k ^ 2 + y ^ 2 * k ^ 2) / 2 := by
  have hy : |x| * |y| ≤ (x ^ 2 + y ^ 2) / 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  calc
    _ = |x| * |y| * k ^ 2 := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k)]
    _ ≤ ((x ^ 2 + y ^ 2) / 2) * k ^ 2 := mul_le_mul_of_nonneg_right hy (sq_nonneg k)
    _ = _ := by ring

/-- Symmetry transports the weighted square bound to the second coordinate. -/
theorem integrable_second_weightedKernelSquare (K : ℝ × ℝ → ℝ)
    (hsym : ∀ z, K z.swap = K z)
    (hsq : Integrable (fun z => z.1 ^ 2 * K z ^ 2) ((volume : Measure ℝ).prod volume)) :
    Integrable (fun z => z.2 ^ 2 * K z ^ 2) ((volume : Measure ℝ).prod volume) := by
  have he : (fun z : ℝ × ℝ => z.2 ^ 2 * K z ^ 2) =
      (fun z : ℝ × ℝ => z.1 ^ 2 * K z ^ 2) ∘ Prod.swap := by
    funext z
    simp [hsym]
  rw [he]
  exact (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr hsq

/-- Consequently the full signed two-point term is integrable. -/
theorem integrable_kernel_cross_of_weightedSquare (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hsym : ∀ z, K z.swap = K z)
    (hsq : Integrable (fun z => z.1 ^ 2 * K z ^ 2) ((volume : Measure ℝ).prod volume)) :
    Integrable (fun z => z.1 * z.2 * K z ^ 2) ((volume : Measure ℝ).prod volume) := by
  have hy := integrable_second_weightedKernelSquare K hsym hsq
  refine ((hsq.add hy).div_const 2).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((measurable_fst.mul measurable_snd).mul (hK.pow_const 2)).aestronglyMeasurable
  · change ‖z.1 * z.2 * K z ^ 2‖ ≤ (z.1 ^ 2 * K z ^ 2 + z.2 ^ 2 * K z ^ 2) / 2
    simpa only [Real.norm_eq_abs] using abs_kernel_cross_le z.1 z.2 (K z)

/-- Dominated convergence of the signed two-point cutoff term, using the
same symmetric weighted-square majorant as the paper. -/
theorem tendsto_kernel_cutoff_cross (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hsym : ∀ z, K z.swap = K z)
    (hsq : Integrable (fun z => z.1 ^ 2 * K z ^ 2) ((volume : Measure ℝ).prod volume))
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Measurable (f n))
    (hbound : ∀ n x, |f n x| ≤ |x|)
    (hlim : ∀ x : ℝ, Tendsto (fun n => f n x) atTop (𝓝 x)) :
    Tendsto (fun n => ∫ z, f n z.1 * f n z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume)
      atTop (𝓝 (∫ z, z.1 * z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume)) := by
  have hy := integrable_second_weightedKernelSquare K hsym hsq
  apply tendsto_integral_of_dominated_convergence
    (fun z : ℝ × ℝ => (z.1 ^ 2 * K z ^ 2 + z.2 ^ 2 * K z ^ 2) / 2)
  · intro n
    exact (((hf n).comp measurable_fst).mul ((hf n).comp measurable_snd)).mul
      (hK.pow_const 2) |>.aestronglyMeasurable
  · exact (hsq.add hy).div_const 2
  · intro n
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (K z))]
      calc
        |f n z.1| * |f n z.2| * K z ^ 2 ≤ |z.1| * |z.2| * K z ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hbound n z.1) (hbound n z.2) (abs_nonneg _) (abs_nonneg _))
            (sq_nonneg _)
        _ = |z.1 * z.2 * K z ^ 2| := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (K z))]
        _ ≤ _ := abs_kernel_cross_le z.1 z.2 (K z)
  · exact Eventually.of_forall fun z => ((hlim z.1).mul (hlim z.2)).mul tendsto_const_nhds

/-- Dominated convergence of the diagonal square term for the same cutoffs. -/
theorem tendsto_kernel_cutoff_diagonal (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hnonneg : ∀ᵐ x : ℝ ∂volume, 0 ≤ K (x, x))
    (hdiag : Integrable (fun x : ℝ => x ^ 2 * K (x, x)))
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Measurable (f n))
    (hbound : ∀ n x, |f n x| ≤ |x|)
    (hlim : ∀ x : ℝ, Tendsto (fun n => f n x) atTop (𝓝 x)) :
    Tendsto (fun n => ∫ x : ℝ, f n x ^ 2 * K (x, x))
      atTop (𝓝 (∫ x : ℝ, x ^ 2 * K (x, x))) := by
  apply tendsto_integral_of_dominated_convergence (fun x : ℝ => x ^ 2 * K (x, x))
  · intro n
    exact ((hf n).pow_const 2).mul (hK.comp (measurable_id.prodMk measurable_id)) |>.aestronglyMeasurable
  · exact hdiag
  · intro n
    filter_upwards [hnonneg] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hx)]
    apply mul_le_mul_of_nonneg_right _ hx
    nlinarith [hbound n x, abs_nonneg (f n x), abs_nonneg x, sq_abs (f n x), sq_abs x]
  · exact Eventually.of_forall fun x => ((hlim x).pow 2).mul tendsto_const_nhds

/-- The exact annular factorial law extends to signed bounded tests by
subtracting their positive and negative parts. -/
theorem IsAnnularDeterminantalLaw.signed_test {K : ℝ × ℝ → ℝ} {ν : Measure Configuration}
    (hν : IsAnnularDeterminantalLaw K ν) (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (f : Row k → ℝ) (hk : 0 < k) (hf : Measurable f)
    (hbound : ∃ M : ℝ, ∀ z, |f z| ≤ M)
    (hsupport : ∀ z, (¬ ∀ i, ε < |z i| ∧ |z i| < R) → f z = 0) :
    Integrable (fun C => C.factorialStatistic k ε hε f) ν ∧
      Integrable (fun z => f z * (Matrix.of fun i j => K (z i, z j)).det) ∧
      (∫ C, C.factorialStatistic k ε hε f ∂ν) =
        ∫ z, f z * (Matrix.of fun i j => K (z i, z j)).det := by
  obtain ⟨M, hM⟩ := hbound
  let fpos : Row k → ℝ := fun z => max (f z) 0
  let fneg : Row k → ℝ := fun z => max (-f z) 0
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hfp : Measurable fpos := hf.max measurable_const
  have hfn : Measurable fneg := hf.neg.max measurable_const
  have hp0 (z : Row k) : 0 ≤ fpos z := le_max_right _ _
  have hn0 (z : Row k) : 0 ≤ fneg z := le_max_right _ _
  have hpM : ∃ B : ℝ, ∀ z, fpos z ≤ B :=
    ⟨M, fun z => max_le ((le_abs_self _).trans (hM z)) hM0⟩
  have hnM : ∃ B : ℝ, ∀ z, fneg z ≤ B :=
    ⟨M, fun z => max_le ((neg_le_abs _).trans (hM z)) hM0⟩
  have hps : ∀ z, (¬ ∀ i, ε < |z i| ∧ |z i| < R) → fpos z = 0 := by
    intro z hz
    simp [fpos, hsupport z hz]
  have hns : ∀ z, (¬ ∀ i, ε < |z i| ∧ |z i| < R) → fneg z = 0 := by
    intro z hz
    simp [fneg, hsupport z hz]
  obtain ⟨hpi, hpk, hpe⟩ := hν k ε R hε fpos hk hfp hp0 hpM hps
  obtain ⟨hni, hnk, hne⟩ := hν k ε R hε fneg hk hfn hn0 hnM hns
  have hsplit (z : Row k) : f z = fpos z - fneg z := by
    by_cases hz : 0 ≤ f z
    · simp [fpos, fneg, max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]
    · have hz' : f z ≤ 0 := le_of_not_ge hz
      simp [fpos, fneg, max_eq_right hz', max_eq_left (neg_nonneg.mpr hz')]
  have hstat : (fun C : Configuration => C.factorialStatistic k ε hε f) =
      (fun C : Configuration => C.factorialStatistic k ε hε fpos) -
        (fun C : Configuration => C.factorialStatistic k ε hε fneg) := by
    funext C
    change C.factorialStatistic k ε hε f =
      C.factorialStatistic k ε hε fpos - C.factorialStatistic k ε hε fneg
    unfold Configuration.factorialStatistic
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z hz => hsplit z
  have hdensity : (fun z : Row k => f z * (Matrix.of fun i j => K (z i, z j)).det) =
      (fun z : Row k => fpos z * (Matrix.of fun i j => K (z i, z j)).det) -
        (fun z : Row k => fneg z * (Matrix.of fun i j => K (z i, z j)).det) := by
    funext z
    change f z * _ = fpos z * _ - fneg z * _
    rw [hsplit z, sub_mul]
  rw [hstat, hdensity]
  exact ⟨hpi.sub hni, hpk.sub hnk, by
    rw [integral_sub' hpi hni, integral_sub' hpk hnk, hpe, hne]⟩

/-- The signed first correlation identity on the actual configuration carrier. -/
theorem IsAnnularDeterminantalLaw.signed_first {K : ℝ × ℝ → ℝ} {ν : Measure Configuration}
    (hν : IsAnnularDeterminantalLaw K ν) (ε R : ℝ) (hε : 0 < ε)
    (f : ℝ → ℝ) (hf : Measurable f) (hbound : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hsupport : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → f x = 0) :
    Integrable (fun C => C.pointTestSum ε hε f) ν ∧
      Integrable (fun x : ℝ => f x * K (x, x)) ∧
      (∫ C, C.pointTestSum ε hε f ∂ν) = ∫ x : ℝ, f x * K (x, x) := by
  have hfs : ∀ z : Row 1, (¬ ∀ i, ε < |z i| ∧ |z i| < R) → f (z 0) = 0 := by
    intro z hz
    apply hsupport
    simpa only [Fin.forall_fin_one] using hz
  obtain ⟨hi, hk, he⟩ := hν.signed_test 1 ε R hε (fun z => f (z 0)) (by norm_num)
    (hf.comp (measurable_pi_apply 0)) (by
      obtain ⟨M, hM⟩ := hbound
      exact ⟨M, fun z => hM (z 0)⟩) hfs
  simp only [Matrix.det_unique, Matrix.of_apply] at hk he
  have hs : (fun C : Configuration => C.pointTestSum ε hε f) =
      (fun C => C.factorialStatistic 1 ε hε (fun z => f (z 0))) := by
    funext C
    exact pointTestSum_eq_factorial C ε hε f
  rw [hs]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have hki : Integrable (fun x : ℝ => f x * K (x, x)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mp hk
  exact ⟨hi, hki, he.trans (hmp.integral_comp e.measurableEmbedding (fun x : ℝ => f x * K (x, x)))⟩

/-- The signed two-point factorial identity, transported from Fin 2 tuples
to the actual ordered pair of real locations. -/
theorem IsAnnularDeterminantalLaw.signed_pair {K : ℝ × ℝ → ℝ} {ν : Measure Configuration}
    (hν : IsAnnularDeterminantalLaw K ν) (ε R : ℝ) (hε : 0 < ε)
    (f : ℝ → ℝ) (hf : Measurable f) (hbound : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hsupport : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → f x = 0) :
    Integrable (fun C => C.factorialStatistic 2 ε hε (fun z => f (z 0) * f (z 1))) ν ∧
      Integrable (fun z : ℝ × ℝ => f z.1 * f z.2 *
        (K (z.1, z.1) * K (z.2, z.2) - K z * K z.swap)) ((volume : Measure ℝ).prod volume) ∧
      (∫ C, C.factorialStatistic 2 ε hε (fun z => f (z 0) * f (z 1)) ∂ν) =
        ∫ z : ℝ × ℝ, f z.1 * f z.2 *
          (K (z.1, z.1) * K (z.2, z.2) - K z * K z.swap) ∂(volume : Measure ℝ).prod volume := by
  obtain ⟨M, hM⟩ := hbound
  have hprodBound : ∃ B : ℝ, ∀ z : Row 2, |f (z 0) * f (z 1)| ≤ B := by
    refine ⟨M ^ 2, fun z => ?_⟩
    rw [abs_mul, pow_two]
    exact mul_le_mul (hM _) (hM _) (abs_nonneg _) ((abs_nonneg (f 0)).trans (hM 0))
  have hfs : ∀ z : Row 2, (¬ ∀ i, ε < |z i| ∧ |z i| < R) → f (z 0) * f (z 1) = 0 := by
    intro z hz
    obtain ⟨i, hi⟩ := not_forall.mp hz
    have hi0 := hsupport (z i) hi
    fin_cases i <;> simp_all
  obtain ⟨hi, hk, he⟩ := hν.signed_test 2 ε R hε (fun z => f (z 0) * f (z 1))
    (by norm_num) ((hf.comp (measurable_pi_apply 0)).mul (hf.comp (measurable_pi_apply 1)))
    hprodBound hfs
  simp only [Matrix.det_fin_two, Matrix.of_apply] at hk he
  let e := (MeasurableEquiv.finTwoArrow : Row 2 ≃ᵐ ℝ × ℝ)
  let F : ℝ × ℝ → ℝ := fun z => f z.1 * f z.2 *
    (K (z.1, z.1) * K (z.2, z.2) - K z * K z.swap)
  have hmp := volume_preserving_finTwoArrow ℝ
  have hki : Integrable F ((volume : Measure ℝ).prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mp hk
  exact ⟨hi, hki, he.trans (hmp.integral_comp e.measurableEmbedding F)⟩

/-- Exact signed pair/variance formula for every bounded annular linear
statistic under the conditional factorial law. -/
theorem IsAnnularDeterminantalLaw.pointTestSum_secondMoment {K : ℝ × ℝ → ℝ}
    {ν : Measure Configuration} [IsProbabilityMeasure ν]
    (hν : IsAnnularDeterminantalLaw K ν) (hsym : ∀ z, K z.swap = K z)
    (ε R : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Measurable f)
    (hbound : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hsupport : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → f x = 0) :
    MemLp (fun C => C.pointTestSum ε hε f) 2 ν ∧
      Integrable (fun x : ℝ => f x * K (x, x)) ∧
      Integrable (fun x : ℝ => f x ^ 2 * K (x, x)) ∧
      Integrable (fun z => f z.1 * f z.2 * K z ^ 2) ((volume : Measure ℝ).prod volume) ∧
      (∫ C, C.pointTestSum ε hε f ∂ν) = ∫ x : ℝ, f x * K (x, x) ∧
      (∫ C, (C.pointTestSum ε hε f) ^ 2 ∂ν) =
        (∫ x : ℝ, f x ^ 2 * K (x, x)) + (∫ x : ℝ, f x * K (x, x)) ^ 2 -
          ∫ z, f z.1 * f z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume := by
  obtain ⟨M, hM⟩ := hbound
  have hf2bound : ∃ B : ℝ, ∀ x, |f x ^ 2| ≤ B := by
    refine ⟨M ^ 2, fun x => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have hMx := hM x
    nlinarith [abs_nonneg (f x), sq_abs (f x)]
  have hf2support : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → f x ^ 2 = 0 := by
    intro x hx
    simp [hsupport x hx]
  obtain ⟨hsi, hgi, hmean⟩ := hν.signed_first ε R hε f hf ⟨M, hM⟩ hsupport
  obtain ⟨hdi, hdensity, hdiagEq⟩ := hν.signed_first ε R hε (fun x => f x ^ 2)
    (hf.pow_const 2) hf2bound hf2support
  obtain ⟨hpi, hpairInt, hpairEq⟩ := hν.signed_pair ε R hε f hf ⟨M, hM⟩ hsupport
  let g : ℝ → ℝ := fun x => f x * K (x, x)
  let cross : ℝ × ℝ → ℝ := fun z => f z.1 * f z.2 * K z ^ 2
  let pair : ℝ × ℝ → ℝ := fun z => f z.1 * f z.2 *
    (K (z.1, z.1) * K (z.2, z.2) - K z * K z.swap)
  have hpairDecomp : pair = (fun z : ℝ × ℝ => g z.1 * g z.2) - cross := by
    funext z
    simp only [pair, g, cross, Pi.sub_apply, hsym]
    ring
  have hcross : Integrable cross ((volume : Measure ℝ).prod volume) := by
    have hi := (hgi.mul_prod hgi).sub hpairInt
    convert hi using 1
    funext z
    simp only [cross, Pi.sub_apply, hsym]
    ring
  have hpairE : (∫ C, C.factorialStatistic 2 ε hε (fun z => f (z 0) * f (z 1)) ∂ν) =
      (∫ x : ℝ, f x * K (x, x)) ^ 2 - ∫ z, cross z ∂(volume : Measure ℝ).prod volume := by
    rw [hpairEq]
    change (∫ z, pair z ∂(volume : Measure ℝ).prod volume) = _
    rw [hpairDecomp, integral_sub' (hgi.mul_prod hgi) hcross]
    have hp := integral_prod_mul g g (μ := (volume : Measure ℝ)) (ν := volume)
    rw [hp]
    simp only [g, pow_two]
  obtain ⟨hSq, he⟩ := integral_pointTestSum_sq_of_factorial_identities ν ε hε f _ _ hdi hpi
    hdiagEq hpairE
  have hmeas := measurable_pointTestSum ε R hε f hf hsupport
  refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hSq,
    hgi, hdensity, hcross, hmean, ?_⟩
  rw [he]
  ring

/-- Subtracting the squared mean gives the conditional DPP variance formula. -/
theorem IsAnnularDeterminantalLaw.pointTestSum_variance {K : ℝ × ℝ → ℝ}
    {ν : Measure Configuration} [IsProbabilityMeasure ν]
    (hν : IsAnnularDeterminantalLaw K ν) (hsym : ∀ z, K z.swap = K z)
    (ε R : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Measurable f)
    (hbound : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hsupport : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → f x = 0) :
    Var[(fun C => C.pointTestSum ε hε f); ν] =
      (∫ x : ℝ, f x ^ 2 * K (x, x)) -
        ∫ z, f z.1 * f z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume := by
  obtain ⟨h2, _, _, _, hm, he⟩ := hν.pointTestSum_secondMoment hsym ε R hε f hf hbound hsupport
  rw [variance_eq_sub h2]
  change (∫ C, (C.pointTestSum ε hε f) ^ 2 ∂ν) -
    (∫ C, C.pointTestSum ε hε f ∂ν) ^ 2 = _
  rw [he, hm]
  ring

/-- The projection marginal identity for an arbitrary measurable test
weight, including the signed difference of two cutoffs. -/
theorem testWeightedKernelSquare_projection (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hprojection : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => K (x, y) ^ 2) ∧
      (∫ y : ℝ, K (x, y) ^ 2) = K (x, x))
    (f : ℝ → ℝ) (hf : Measurable f)
    (hdiag : Integrable (fun x : ℝ => f x ^ 2 * K (x, x))) :
    Integrable (fun z => f z.1 ^ 2 * K z ^ 2) ((volume : Measure ℝ).prod volume) ∧
      (∫ z, f z.1 ^ 2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume) =
        ∫ x : ℝ, f x ^ 2 * K (x, x) := by
  have hmeas : Measurable (fun z : ℝ × ℝ => f z.1 ^ 2 * K z ^ 2) :=
    ((hf.comp measurable_fst).pow_const 2).mul (hK.pow_const 2)
  have he : (fun x : ℝ => ∫ y : ℝ, ‖f x ^ 2 * K (x, y) ^ 2‖) =ᵐ[volume]
      (fun x : ℝ => f x ^ 2 * K (x, x)) := by
    filter_upwards [hprojection] with x hx
    simp only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [integral_const_mul, hx.2]
  have hi : Integrable (fun z => f z.1 ^ 2 * K z ^ 2) ((volume : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hprojection] with x hx
      change Integrable (fun y : ℝ => f x ^ 2 * K (x, y) ^ 2)
      exact hx.1.const_mul (f x ^ 2)
    · exact hdiag.congr he.symm
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hprojection] with x hx
  rw [integral_const_mul, hx.2]

/-- The projection identity and symmetry bound the absolute signed
quadratic two-point term by its diagonal counterpart. -/
theorem abs_integral_test_kernel_cross_le (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hsym : ∀ z, K z.swap = K z)
    (hprojection : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => K (x, y) ^ 2) ∧
      (∫ y : ℝ, K (x, y) ^ 2) = K (x, x))
    (f : ℝ → ℝ) (hf : Measurable f)
    (hdiag : Integrable (fun x : ℝ => f x ^ 2 * K (x, x)))
    (hcross : Integrable (fun z => f z.1 * f z.2 * K z ^ 2) ((volume : Measure ℝ).prod volume)) :
    |∫ z, f z.1 * f z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume| ≤
      ∫ x : ℝ, f x ^ 2 * K (x, x) := by
  obtain ⟨hxi, hxe⟩ := testWeightedKernelSquare_projection K hK hprojection f hf hdiag
  let g : ℝ × ℝ → ℝ := fun z => f z.1 ^ 2 * K z ^ 2
  let h : ℝ × ℝ → ℝ := fun z => f z.2 ^ 2 * K z ^ 2
  have hswap : h = g ∘ Prod.swap := by funext z; simp [g, h, hsym]
  have hmp : MeasurePreserving Prod.swap ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod volume) := Measure.measurePreserving_swap
  have hyi : Integrable h ((volume : Measure ℝ).prod volume) := by
    rw [hswap]
    exact (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hxi
  have hye : (∫ z, h z ∂(volume : Measure ℝ).prod volume) =
      ∫ x : ℝ, f x ^ 2 * K (x, x) := by
    rw [hswap]
    exact (hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding g).trans hxe
  have hbound : Integrable (fun z => (g z + h z) / 2) ((volume : Measure ℝ).prod volume) :=
    (hxi.add hyi).div_const 2
  calc
    _ ≤ ∫ z, |f z.1 * f z.2 * K z ^ 2| ∂(volume : Measure ℝ).prod volume := abs_integral_le_integral_abs
    _ ≤ ∫ z, (g z + h z) / 2 ∂(volume : Measure ℝ).prod volume :=
      integral_mono hcross.abs hbound (fun z => abs_kernel_cross_le (f z.1) (f z.2) (K z))
    _ = _ := by
      rw [integral_div, integral_add hxi hyi, hxe, hye]
      ring

/-- A zero-mean annular statistic has second moment at most twice its
weighted diagonal integral. Applied to cutoff differences this is the
conditional L² Cauchy bound used before (23). -/
theorem IsAnnularDeterminantalLaw.pointTestSum_sq_le_twice_diagonal
    {K : ℝ × ℝ → ℝ} {ν : Measure Configuration} [IsProbabilityMeasure ν]
    (hν : IsAnnularDeterminantalLaw K ν) (hK : Measurable K) (hsym : ∀ z, K z.swap = K z)
    (hprojection : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => K (x, y) ^ 2) ∧
      (∫ y : ℝ, K (x, y) ^ 2) = K (x, x))
    (ε R : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Measurable f)
    (hbound : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hsupport : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → f x = 0)
    (hmean : (∫ x : ℝ, f x * K (x, x)) = 0) :
    (∫ C, (C.pointTestSum ε hε f) ^ 2 ∂ν) ≤ 2 * ∫ x : ℝ, f x ^ 2 * K (x, x) := by
  obtain ⟨h2, _, hdi, hci, _, he⟩ := hν.pointTestSum_secondMoment hsym ε R hε f hf hbound hsupport
  have hc := abs_integral_test_kernel_cross_le K hK hsym hprojection f hf hdi hci
  rw [he, hmean]
  have hl := neg_le_abs (∫ z, f z.1 * f z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume)
  linarith

/-- Lowering the finite point cutoff does not alter a test which already
vanishes below the larger cutoff. -/
theorem Configuration.pointTestSum_lower_cutoff (C : Configuration) (δ ε : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) (hδε : δ ≤ ε) (f : ℝ → ℝ)
    (hf : ∀ x, ¬ ε < |x| → f x = 0) :
    C.pointTestSum δ hδ f = C.pointTestSum ε hε f := by
  classical
  have hsub : C.tail ε hε ⊆ C.tail δ hδ := by
    intro x hx
    have hh := (C.finite_tail ε hε).mem_toFinset.mp hx
    exact (C.finite_tail δ hδ).mem_toFinset.mpr ⟨hh.1, hδε.trans_lt hh.2⟩
  symm
  apply Finset.sum_subset hsub
  intro x hx hxnot
  apply hf
  intro hxe
  apply hxnot
  have hh := (C.finite_tail δ hδ).mem_toFinset.mp hx
  exact (C.finite_tail ε hε).mem_toFinset.mpr ⟨hh.1, hxe⟩

/-- The literal annular linear test from the cutoff in Lemma 2.14. -/
def annularLinearTest (ε R : ℝ) : ℝ → ℝ :=
  {x : ℝ | ε < |x| ∧ |x| < R}.indicator id

private theorem measurable_annularLinearTest (ε R : ℝ) : Measurable (annularLinearTest ε R) :=
  measurable_id.indicator ((isOpen_lt continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet)

private theorem annularLinearTest_support (ε R : ℝ) :
    ∀ x, ¬ (ε < |x| ∧ |x| < R) → annularLinearTest ε R x = 0 :=
  by
    intro x hx
    change ({x : ℝ | ε < |x| ∧ |x| < R}.indicator id) x = 0
    exact Set.indicator_of_notMem (show x ∉ {y : ℝ | ε < |y| ∧ |y| < R} from hx) id

private theorem abs_annularLinearTest_le (ε R x : ℝ) : |annularLinearTest ε R x| ≤ |x| := by
  unfold annularLinearTest
  by_cases hx : ε < |x| ∧ |x| < R <;> simp [hx]

private theorem annularLinearTest_bounded (ε R : ℝ) :
    ∃ M : ℝ, ∀ x, |annularLinearTest ε R x| ≤ M := by
  refine ⟨|R|, fun x => ?_⟩
  by_cases hx : ε < |x| ∧ |x| < R
  · unfold annularLinearTest
    rw [Set.indicator_of_mem (show x ∈ {y : ℝ | ε < |y| ∧ |y| < R} from hx)]
    exact hx.2.le.trans (le_abs_self R)
  · simp [annularLinearTest_support ε R x hx]

/-- A difference of two cutoff sums is exactly a single signed annular
statistic at the common lower cutoff. -/
theorem Configuration.annularLinearSum_sub (C : Configuration) (ε δ R : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    C.pointTestSum ε hε (annularLinearTest ε R) - C.pointTestSum δ hδ (annularLinearTest δ R) =
      C.pointTestSum (min ε δ) (lt_min hε hδ)
        (fun x => annularLinearTest ε R x - annularLinearTest δ R x) := by
  rw [← C.pointTestSum_lower_cutoff (min ε δ) ε (lt_min hε hδ) hε (min_le_left _ _) _
    (fun x hx => annularLinearTest_support ε R x (fun h => hx h.1)),
    ← C.pointTestSum_lower_cutoff (min ε δ) δ (lt_min hε hδ) hδ (min_le_right _ _) _
    (fun x hx => annularLinearTest_support δ R x (fun h => hx h.1))]
  unfold Configuration.pointTestSum
  symm
  exact Finset.sum_sub_distrib (s := C.tail (min ε δ) (lt_min hε hδ))
    (f := annularLinearTest ε R) (g := annularLinearTest δ R)

private theorem annularLinearTest_sub_support (ε δ R : ℝ) :
    ∀ x, ¬ (min ε δ < |x| ∧ |x| < R) →
      annularLinearTest ε R x - annularLinearTest δ R x = 0 := by
  intro x hx
  have hεx : ¬ (ε < |x| ∧ |x| < R) := fun h => hx ⟨(min_le_left _ _).trans_lt h.1, h.2⟩
  have hδx : ¬ (δ < |x| ∧ |x| < R) := fun h => hx ⟨(min_le_right _ _).trans_lt h.1, h.2⟩
  rw [annularLinearTest_support _ _ _ hεx, annularLinearTest_support _ _ _ hδx, sub_self]

private theorem annularLinearTest_sub_bound (ε δ R : ℝ) :
    ∃ M : ℝ, ∀ x, |annularLinearTest ε R x - annularLinearTest δ R x| ≤ M := by
  obtain ⟨M, hM⟩ := annularLinearTest_bounded ε R
  obtain ⟨L, hL⟩ := annularLinearTest_bounded δ R
  exact ⟨M + L, fun x => (abs_sub _ _).trans (add_le_add (hM x) (hL x))⟩

private theorem annularLinearTest_sub_sq_le (ε δ a R x : ℝ) (hε : ε ≤ a) (hδ : δ ≤ a) :
    (annularLinearTest ε R x - annularLinearTest δ R x) ^ 2 ≤
      {x : ℝ | |x| ≤ a}.indicator (fun x => x ^ 2) x := by
  by_cases hx : |x| ≤ a
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ a} from hx)]
    unfold annularLinearTest
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp [sq_nonneg]
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | |y| ≤ a} from hx)]
    have ha : a < |x| := lt_of_not_ge hx
    by_cases hR : |x| < R
    · have he : ε < |x| ∧ |x| < R := ⟨hε.trans_lt ha, hR⟩
      have hd : δ < |x| ∧ |x| < R := ⟨hδ.trans_lt ha, hR⟩
      simp [annularLinearTest, he, hd]
    · simp [annularLinearTest, hR]

/-- The small diagonal tail tends to zero, including at x=0 because of
the squared spatial weight. -/
theorem tendsto_nearZero_weighted_diagonal (K : ℝ × ℝ → ℝ)
    (hdiag : Integrable (fun x : ℝ => x ^ 2 * K (x, x)))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : ℝ, {x : ℝ | |x| ≤ a n}.indicator
      (fun x => x ^ 2 * K (x, x)) x) atTop (𝓝 0) := by
  have hm (n : ℕ) : MeasurableSet {x : ℝ | |x| ≤ a n} := isClosed_le continuous_abs continuous_const |>.measurableSet
  have ht := tendsto_integral_of_dominated_convergence
    (f := fun _ : ℝ => (0 : ℝ)) (fun x : ℝ => ‖x ^ 2 * K (x, x)‖)
    (fun n => hdiag.aestronglyMeasurable.indicator (hm n)) hdiag.norm
    (fun n => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _) ?_
  · simpa only [integral_zero] using ht
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x = 0
    · simp [hx, Set.indicator_apply]
    · have he : ∀ᶠ n in atTop, a n < |x| := ha.eventually (gt_mem_nhds (abs_pos.mpr hx))
      exact tendsto_const_nhds.congr' (he.mono fun n hn => (Set.indicator_of_notMem
        (show x ∉ {y : ℝ | |y| ≤ a n} from not_le.mpr hn) _).symm)

/-- The actual annular cutoff differences satisfy the conditional L²
Cauchy estimate bounded by twice a vanishing diagonal tail. -/
theorem IsAnnularDeterminantalLaw.annularLinearSum_square_cauchy
    {K : ℝ × ℝ → ℝ} {ν : Measure Configuration} [IsProbabilityMeasure ν]
    (hν : IsAnnularDeterminantalLaw K ν) (hK : Measurable K) (hsym : ∀ z, K z.swap = K z)
    (hprojection : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => K (x, y) ^ 2) ∧
      (∫ y : ℝ, K (x, y) ^ 2) = K (x, x))
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hamono : Antitone a) (R : ℝ)
    (hmean : ∀ n, (∫ x : ℝ, annularLinearTest (a n) R x * K (x, x)) = 0)
    (hdiag : Integrable (fun x : ℝ => x ^ 2 * K (x, x))) :
    ∀ N n m : ℕ, N ≤ n → N ≤ m →
      (∫ C, (C.pointTestSum (a n) (ha n) (annularLinearTest (a n) R) -
        C.pointTestSum (a m) (ha m) (annularLinearTest (a m) R)) ^ 2 ∂ν) ≤
      2 * ∫ x : ℝ, {x : ℝ | |x| ≤ a N}.indicator (fun x => x ^ 2 * K (x, x)) x := by
  intro N n m hn hm
  let f := fun x => annularLinearTest (a n) R x - annularLinearTest (a m) R x
  have hf : Measurable f := (measurable_annularLinearTest _ _).sub (measurable_annularLinearTest _ _)
  have hfb := annularLinearTest_sub_bound (a n) (a m) R
  have hfs := annularLinearTest_sub_support (a n) (a m) R
  have hiN := (hν.signed_first (a n) R (ha n) _ (measurable_annularLinearTest _ _)
    (annularLinearTest_bounded _ _) (annularLinearTest_support _ _)).2.1
  have hiM := (hν.signed_first (a m) R (ha m) _ (measurable_annularLinearTest _ _)
    (annularLinearTest_bounded _ _) (annularLinearTest_support _ _)).2.1
  have hfmean : (∫ x : ℝ, f x * K (x, x)) = 0 := by
    simp only [f, sub_mul]
    rw [integral_sub hiN hiM, hmean n, hmean m, sub_self]
  have hb := hν.pointTestSum_sq_le_twice_diagonal hK hsym hprojection (min (a n) (a m)) R
    (lt_min (ha n) (ha m)) f hf hfb hfs hfmean
  have hdi := (hν.pointTestSum_secondMoment hsym (min (a n) (a m)) R
    (lt_min (ha n) (ha m)) f hf hfb hfs).2.2.1
  have hnonneg : ∀ᵐ x : ℝ ∂volume, 0 ≤ K (x, x) := by
    filter_upwards [hprojection] with x hx
    rw [← hx.2]
    exact integral_nonneg fun y => sq_nonneg _
  have htail : Integrable ({x : ℝ | |x| ≤ a N}.indicator (fun x => x ^ 2 * K (x, x))) :=
    hdiag.indicator (isClosed_le continuous_abs continuous_const).measurableSet
  have hdiBound : (∫ x : ℝ, f x ^ 2 * K (x, x)) ≤
      ∫ x : ℝ, {x : ℝ | |x| ≤ a N}.indicator (fun x => x ^ 2 * K (x, x)) x := by
    apply integral_mono_ae hdi htail
    filter_upwards [hnonneg] with x hx
    calc
      _ ≤ ({x : ℝ | |x| ≤ a N}.indicator (fun x => x ^ 2) x) * K (x, x) :=
        mul_le_mul_of_nonneg_right
          (annularLinearTest_sub_sq_le (a n) (a m) (a N) R x (hamono hn) (hamono hm)) hx
      _ = _ := by
        by_cases he : |x| ≤ a N <;> simp [he]
  have he : (fun C : Configuration => (C.pointTestSum (a n) (ha n) (annularLinearTest (a n) R) -
        C.pointTestSum (a m) (ha m) (annularLinearTest (a m) R)) ^ 2) =
      (fun C : Configuration => (C.pointTestSum (min (a n) (a m)) (lt_min (ha n) (ha m)) f) ^ 2) := by
    funext C
    rw [C.annularLinearSum_sub (a n) (a m) R (ha n) (ha m)]
  rw [he]
  exact hb.trans (mul_le_mul_of_nonneg_left hdiBound (by norm_num))

private theorem tendsto_annularLinearTest (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (R x : ℝ) (hxR : |x| < R) :
    Tendsto (fun n => annularLinearTest (a n) R x) atTop (𝓝 x) := by
  by_cases hx : x = 0
  · simp [hx, annularLinearTest, Set.indicator_apply]
  · have he : ∀ᶠ n in atTop, a n < |x| := ha.eventually (gt_mem_nhds (abs_pos.mpr hx))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    simp [annularLinearTest, hn, hxR]

/-- Dominated convergence of the exact annular pair term for a kernel
supported on the conditioned interval. -/
theorem tendsto_annular_kernel_cross (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hsym : ∀ z, K z.swap = K z)
    (hsq : Integrable (fun z => z.1 ^ 2 * K z ^ 2) ((volume : Measure ℝ).prod volume))
    (R : ℝ) (hsupport : ∀ z, ¬ (|z.1| < R ∧ |z.2| < R) → K z = 0)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, annularLinearTest (a n) R z.1 * annularLinearTest (a n) R z.2 * K z ^ 2
      ∂(volume : Measure ℝ).prod volume) atTop
      (𝓝 (∫ z, z.1 * z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume)) := by
  have hy := integrable_second_weightedKernelSquare K hsym hsq
  apply tendsto_integral_of_dominated_convergence
    (fun z : ℝ × ℝ => (z.1 ^ 2 * K z ^ 2 + z.2 ^ 2 * K z ^ 2) / 2)
  · intro n
    exact (((measurable_annularLinearTest _ _).comp measurable_fst).mul
      ((measurable_annularLinearTest _ _).comp measurable_snd)).mul (hK.pow_const 2)
      |>.aestronglyMeasurable
  · exact (hsq.add hy).div_const 2
  · intro n
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (K z))]
      calc
        _ ≤ |z.1| * |z.2| * K z ^ 2 := mul_le_mul_of_nonneg_right
          (mul_le_mul (abs_annularLinearTest_le _ _ _) (abs_annularLinearTest_le _ _ _)
            (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
        _ = |z.1 * z.2 * K z ^ 2| := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (K z))]
        _ ≤ _ := abs_kernel_cross_le z.1 z.2 (K z)
  · refine Eventually.of_forall fun z => ?_
    by_cases hz : |z.1| < R ∧ |z.2| < R
    · exact ((tendsto_annularLinearTest a ha R z.1 hz.1).mul
        (tendsto_annularLinearTest a ha R z.2 hz.2)).mul tendsto_const_nhds
    · simp only [hsupport z hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
      exact tendsto_const_nhds

/-- Dominated convergence of the exact annular diagonal-square term. -/
theorem tendsto_annular_kernel_diagonal (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hnonneg : ∀ᵐ x : ℝ ∂volume, 0 ≤ K (x, x))
    (hdiag : Integrable (fun x : ℝ => x ^ 2 * K (x, x)))
    (R : ℝ) (hsupport : ∀ z, ¬ (|z.1| < R ∧ |z.2| < R) → K z = 0)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : ℝ, annularLinearTest (a n) R x ^ 2 * K (x, x))
      atTop (𝓝 (∫ x : ℝ, x ^ 2 * K (x, x))) := by
  apply tendsto_integral_of_dominated_convergence (fun x : ℝ => x ^ 2 * K (x, x))
  · intro n
    exact ((measurable_annularLinearTest _ _).pow_const 2).mul
      (hK.comp (measurable_id.prodMk measurable_id)) |>.aestronglyMeasurable
  · exact hdiag
  · intro n
    filter_upwards [hnonneg] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hx)]
    apply mul_le_mul_of_nonneg_right _ hx
    nlinarith [abs_annularLinearTest_le (a n) R x,
      abs_nonneg (annularLinearTest (a n) R x), abs_nonneg x,
      sq_abs (annularLinearTest (a n) R x), sq_abs x]
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : |x| < R
    · exact ((tendsto_annularLinearTest a ha R x hx).pow 2).mul tendsto_const_nhds
    · have he := hsupport (x, x) (by simpa only [and_self] using hx)
      simp only [he, mul_zero]
      exact tendsto_const_nhds

/-- The complete conditional variance-to-positivity step of (21)--(23).
The law and kernel are the actual conditioned factorial law; the a.s.
limit is the actual cutoff limit supplied in the application. -/
theorem IsAnnularDeterminantalLaw.cutoff_limit_secondMoment_positive
    {K : ℝ × ℝ → ℝ} {ν : Measure Configuration} [IsProbabilityMeasure ν]
    (hν : IsAnnularDeterminantalLaw K ν) (hK : Measurable K) (hsym : ∀ z, K z.swap = K z)
    (hprojection : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => K (x, y) ^ 2) ∧
      (∫ y : ℝ, K (x, y) ^ 2) = K (x, x))
    (hnonzero : ¬ K =ᵐ[(volume : Measure ℝ).prod volume] 0)
    (hdiag : Integrable (fun x : ℝ => x ^ 2 * K (x, x)))
    (R : ℝ) (hsupport : ∀ z, ¬ (|z.1| < R ∧ |z.2| < R) → K z = 0)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hamono : Antitone a) (ha0 : Tendsto a atTop (𝓝 0))
    (hmean : ∀ n, (∫ x : ℝ, annularLinearTest (a n) R x * K (x, x)) = 0)
    (L : Configuration → ℝ) (hL : Measurable L)
    (hlim : ∀ᵐ C ∂ν, Tendsto (fun n => C.pointTestSum (a n) (ha n) (annularLinearTest (a n) R))
      atTop (𝓝 (L C))) :
    MemLp L 2 ν ∧
      (∫ C, L C ^ 2 ∂ν) = (∫ x : ℝ, x ^ 2 * K (x, x)) -
        ∫ z, z.1 * z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume ∧
      0 < ∫ C, L C ^ 2 ∂ν ∧ ¬ L =ᵐ[ν] 0 := by
  let T : ℕ → Configuration → ℝ := fun n C =>
    C.pointTestSum (a n) (ha n) (annularLinearTest (a n) R)
  have hTm (n : ℕ) : Measurable (T n) := measurable_pointTestSum _ R (ha n) _
    (measurable_annularLinearTest _ _) (annularLinearTest_support _ _)
  have hT2 (n : ℕ) : MemLp (T n) 2 ν :=
    (hν.pointTestSum_secondMoment hsym _ R (ha n) _ (measurable_annularLinearTest _ _)
      (annularLinearTest_bounded _ _) (annularLinearTest_support _ _)).1
  have hb := (tendsto_nearZero_weighted_diagonal K hdiag a ha0).const_mul 2
  obtain ⟨hL2, hMom⟩ := cutoff_secondMoments_tendsto_of_square_cauchy ν T L hTm hL hT2 hlim
    (fun n => 2 * ∫ x : ℝ, {x : ℝ | |x| ≤ a n}.indicator (fun x => x ^ 2 * K (x, x)) x)
    (by simpa only [mul_zero] using hb)
    (hν.annularLinearSum_square_cauchy hK hsym hprojection a ha hamono R hmean hdiag)
  have hnonneg : ∀ᵐ x : ℝ ∂volume, 0 ≤ K (x, x) := by
    filter_upwards [hprojection] with x hx
    rw [← hx.2]
    exact integral_nonneg fun y => sq_nonneg _
  obtain ⟨hsq, hproj⟩ := testWeightedKernelSquare_projection K hK hprojection id measurable_id hdiag
  have hcross := integrable_kernel_cross_of_weightedSquare K hK hsym hsq
  have hD := tendsto_annular_kernel_diagonal K hK hnonneg hdiag R hsupport a ha0
  have hC := tendsto_annular_kernel_cross K hK hsym hsq R hsupport a ha0
  have hKernel : Tendsto (fun n => ∫ C, T n C ^ 2 ∂ν) atTop
      (𝓝 ((∫ x : ℝ, x ^ 2 * K (x, x)) -
        ∫ z, z.1 * z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume)) := by
    convert hD.sub hC using 1
    funext n
    have he := (hν.pointTestSum_secondMoment hsym _ R (ha n) _ (measurable_annularLinearTest _ _)
      (annularLinearTest_bounded _ _) (annularLinearTest_support _ _)).2.2.2.2.2
    simpa only [hmean n, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using he
  have hEq := tendsto_nhds_unique hMom hKernel
  have hpos := conditional_secondMoment_pos_of_projection_formula ν L K
    (∫ x : ℝ, x ^ 2 * K (x, x)) hsym hnonzero hsq hcross hproj hEq
  exact ⟨hL2, hEq, hpos, not_ae_zero_of_secondMoment_pos ν L hpos⟩

/-- On a configuration contained in the open conditioning interval, the
annular linear statistic is the paper's actual absolute-cutoff sum. -/
theorem Configuration.annularLinearSum_eq_cutoffSum (C : Configuration) (R : ℝ)
    (hCR : ∀ x ∈ C.points, |x| < R) (n : ℕ) :
    C.pointTestSum (1 / ((n : ℝ) + 1) ^ 2) (by positivity)
      (annularLinearTest (1 / ((n : ℝ) + 1) ^ 2) R) = C.cutoffSum n := by
  unfold Configuration.pointTestSum Configuration.cutoffSum
  apply Finset.sum_congr rfl
  intro x hx
  have hh := (C.finite_tail (1 / ((n : ℝ) + 1) ^ 2) (by positivity)).mem_toFinset.mp hx
  unfold annularLinearTest
  rw [Set.indicator_of_mem (show x ∈ {y : ℝ | 1 / ((n : ℝ) + 1) ^ 2 < |y| ∧ |y| < R}
    from ⟨hh.2, hCR x hh.1⟩)]
  rfl

private theorem antitone_principal_cutoff_radius :
    Antitone (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  intro n m hnm
  apply one_div_le_one_div_of_le (by positivity)
  have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

private theorem tendsto_principal_cutoff_radius :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  simpa only [div_pow, one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hh

/-- Lemma 2.14 (23), on the literal Configuration principal value and
cutoff schedule of Definition 1.1, under the exact conditional projection
hypotheses. The restriction/renormalization step (22) is kept separate. -/
theorem IsAnnularDeterminantalLaw.principalValue_secondMoment_positive
    {K : ℝ × ℝ → ℝ} {ν : Measure Configuration} [IsProbabilityMeasure ν]
    (hν : IsAnnularDeterminantalLaw K ν) (hK : Measurable K) (hsym : ∀ z, K z.swap = K z)
    (hprojection : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => K (x, y) ^ 2) ∧
      (∫ y : ℝ, K (x, y) ^ 2) = K (x, x))
    (hnonzero : ¬ K =ᵐ[(volume : Measure ℝ).prod volume] 0)
    (hdiag : Integrable (fun x : ℝ => x ^ 2 * K (x, x)))
    (R : ℝ) (hsupport : ∀ z, ¬ (|z.1| < R ∧ |z.2| < R) → K z = 0)
    (hCR : ∀ᵐ C ∂ν, ∀ x ∈ C.points, |x| < R)
    (hmean : ∀ n : ℕ, (∫ x : ℝ,
      annularLinearTest (1 / ((n : ℝ) + 1) ^ 2) R x * K (x, x)) = 0)
    (hlim : ∀ᵐ C ∂ν, Tendsto C.cutoffSum atTop (𝓝 C.principalValue)) :
    MemLp Configuration.principalValue 2 ν ∧
      (∫ C, C.principalValue ^ 2 ∂ν) = (∫ x : ℝ, x ^ 2 * K (x, x)) -
        ∫ z, z.1 * z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume ∧
      0 < ∫ C, C.principalValue ^ 2 ∂ν ∧ ¬ Configuration.principalValue =ᵐ[ν] 0 := by
  apply hν.cutoff_limit_secondMoment_positive hK hsym hprojection hnonzero hdiag R hsupport
    (fun n => 1 / ((n : ℝ) + 1) ^ 2) (fun n => by positivity)
    antitone_principal_cutoff_radius tendsto_principal_cutoff_radius hmean
    Configuration.principalValue Configuration.measurable_principalValue
  filter_upwards [hCR, hlim] with C hC hL
  convert hL using 1
  funext n
  exact C.annularLinearSum_eq_cutoffSum R hC n

private theorem odd_annularLinearTest (ε R : ℝ) : Function.Odd (annularLinearTest ε R) := by
  intro x
  by_cases hx : ε < |x| ∧ |x| < R <;>
    simp [annularLinearTest, abs_neg, hx]

/-- Reflection of the actual conditional configuration law supplies the
zero signed first moments needed in the variance calculation. -/
theorem IsAnnularDeterminantalLaw.annular_firstMoment_eq_zero_of_reflection
    {K : ℝ × ℝ → ℝ} {ν : Measure Configuration}
    (hν : IsAnnularDeterminantalLaw K ν)
    (hreflect : MeasurePreserving Configuration.reflect ν ν)
    (ε R : ℝ) (hε : 0 < ε) :
    (∫ x : ℝ, annularLinearTest ε R x * K (x, x)) = 0 := by
  have hf := measurable_annularLinearTest ε R
  have hs := annularLinearTest_support ε R
  have hm := measurable_pointTestSum ε R hε _ hf hs
  have he := (hν.signed_first ε R hε _ hf (annularLinearTest_bounded ε R) hs).2.2
  have hI : (∫ C, C.pointTestSum ε hε (annularLinearTest ε R) ∂ν) =
      ∫ C, C.reflect.pointTestSum ε hε (annularLinearTest ε R) ∂ν := by
    rw [← integral_map Configuration.measurable_reflect.aemeasurable hm.aestronglyMeasurable,
      hreflect.map_eq]
  simp only [Configuration.pointTestSum_reflect_of_odd _ ε hε _ (odd_annularLinearTest ε R),
    integral_neg] at hI
  rw [← he]
  linarith

/-- The source conditional variance argument with reflection symmetry as
input, rather than an assumed vanishing first moment. -/
theorem IsAnnularDeterminantalLaw.principalValue_secondMoment_positive_of_reflection
    {K : ℝ × ℝ → ℝ} {ν : Measure Configuration} [IsProbabilityMeasure ν]
    (hν : IsAnnularDeterminantalLaw K ν) (hK : Measurable K) (hsym : ∀ z, K z.swap = K z)
    (hprojection : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => K (x, y) ^ 2) ∧
      (∫ y : ℝ, K (x, y) ^ 2) = K (x, x))
    (hnonzero : ¬ K =ᵐ[(volume : Measure ℝ).prod volume] 0)
    (hdiag : Integrable (fun x : ℝ => x ^ 2 * K (x, x)))
    (R : ℝ) (hsupport : ∀ z, ¬ (|z.1| < R ∧ |z.2| < R) → K z = 0)
    (hCR : ∀ᵐ C ∂ν, ∀ x ∈ C.points, |x| < R)
    (hreflect : MeasurePreserving Configuration.reflect ν ν)
    (hlim : ∀ᵐ C ∂ν, Tendsto C.cutoffSum atTop (𝓝 C.principalValue)) :
    MemLp Configuration.principalValue 2 ν ∧
      (∫ C, C.principalValue ^ 2 ∂ν) = (∫ x : ℝ, x ^ 2 * K (x, x)) -
        ∫ z, z.1 * z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume ∧
      0 < ∫ C, C.principalValue ^ 2 ∂ν ∧ ¬ Configuration.principalValue =ᵐ[ν] 0 :=
  hν.principalValue_secondMoment_positive hK hsym hprojection hnonzero hdiag R hsupport hCR
    (fun n => hν.annular_firstMoment_eq_zero_of_reflection hreflect _ R (by positivity)) hlim

/-- Explicit conditional L² convergence of the annular cutoffs. This is
the justified interchange of the square moment and limit preceding (22). -/
theorem IsAnnularDeterminantalLaw.annularLinearSum_L2_converges
    {K : ℝ × ℝ → ℝ} {ν : Measure Configuration} [IsProbabilityMeasure ν]
    (hν : IsAnnularDeterminantalLaw K ν) (hK : Measurable K) (hsym : ∀ z, K z.swap = K z)
    (hprojection : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => K (x, y) ^ 2) ∧
      (∫ y : ℝ, K (x, y) ^ 2) = K (x, x))
    (hdiag : Integrable (fun x : ℝ => x ^ 2 * K (x, x)))
    (R : ℝ) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hamono : Antitone a) (ha0 : Tendsto a atTop (𝓝 0))
    (hmean : ∀ n, (∫ x : ℝ, annularLinearTest (a n) R x * K (x, x)) = 0)
    (L : Configuration → ℝ) (hL : Measurable L)
    (hlim : ∀ᵐ C ∂ν, Tendsto (fun n => C.pointTestSum (a n) (ha n) (annularLinearTest (a n) R))
      atTop (𝓝 (L C))) :
    MemLp L 2 ν ∧ Tendsto (fun n => ∫ C,
      (C.pointTestSum (a n) (ha n) (annularLinearTest (a n) R) - L C) ^ 2 ∂ν) atTop (𝓝 0) := by
  let T : ℕ → Configuration → ℝ := fun n C => C.pointTestSum (a n) (ha n) (annularLinearTest (a n) R)
  have hTm (n : ℕ) : Measurable (T n) := measurable_pointTestSum _ R (ha n) _
    (measurable_annularLinearTest _ _) (annularLinearTest_support _ _)
  have hT2 (n : ℕ) : MemLp (T n) 2 ν :=
    (hν.pointTestSum_secondMoment hsym _ R (ha n) _ (measurable_annularLinearTest _ _)
      (annularLinearTest_bounded _ _) (annularLinearTest_support _ _)).1
  have hb := (tendsto_nearZero_weighted_diagonal K hdiag a ha0).const_mul 2
  exact cutoff_L2_convergence_of_square_cauchy ν T L hTm hL hT2 hlim
    (fun n => 2 * ∫ x : ℝ, {x : ℝ | |x| ≤ a n}.indicator (fun x => x ^ 2 * K (x, x)) x)
    (by simpa only [mul_zero] using hb)
    (hν.annularLinearSum_square_cauchy hK hsym hprojection a ha hamono R hmean hdiag)

end
end JointMoments
