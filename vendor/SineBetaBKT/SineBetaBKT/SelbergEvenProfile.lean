module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The exact even-coupling Selberg profile from Forrester §13.2 and Fang (1)–(4).
The published finite-to-bulk formula and large-distance asymptotics are not assumed here. -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg

abbrev EvenCoordinates (m : ℕ) := Fin (2 * m) → ℝ

noncomputable def productVolume (m : ℕ) : Measure (EvenCoordinates m) :=
  Measure.pi (fun _ : Fin (2 * m) => (volume : Measure ℝ))

def openUnitCube (m : ℕ) : Set (EvenCoordinates m) :=
  Set.univ.pi (fun _ => Ioo (0 : ℝ) 1)

noncomputable def betaExponent (m : ℕ) : ℝ := 1 / (m : ℝ) - 1
noncomputable def differenceExponent (m : ℕ) : ℝ := 2 / (m : ℝ)

noncomputable def betaFactor (m : ℕ) (t : ℝ) : ℝ := (t * (1 - t)) ^ betaExponent m

noncomputable def betaProduct (m : ℕ) (u : EvenCoordinates m) : ℝ :=
  ∏ j, betaFactor m (u j)

noncomputable def differenceProduct (m : ℕ) (u : EvenCoordinates m) : ℝ :=
  ∏ j, ∏ k ∈ Finset.univ.filter (j < ·), |u j - u k| ^ differenceExponent m

/-- The weight is zero on the cube boundary and outside the cube. -/
noncomputable def evenWeight (m : ℕ) : EvenCoordinates m → ℝ :=
  (openUnitCube m).indicator (fun u => betaProduct m u * differenceProduct m u)

noncomputable def normalization (m : ℕ) : ℝ := ∫ u, evenWeight m u ∂productVolume m

noncomputable def fourierNumerator (m : ℕ) (x : ℝ) : ℂ :=
  ∫ u, Complex.exp (Complex.I * (x : ℂ) * ((∑ j, u j : ℝ) : ℂ)) * (evenWeight m u : ℂ)
    ∂productVolume m

/-- The exact normalized, centered Fourier integral `G_m`. -/
noncomputable def centeredFourier (m : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) *
    (fourierNumerator m x / (normalization m : ℂ))

/-- The explicit Forrester–Fang normalization in the source profile `S_m`. -/
noncomputable def profileCoefficient (m : ℕ) : ℝ :=
  (m : ℝ) ^ (2 * m) * (m.factorial : ℝ) ^ 3 /
    (((2 * m).factorial : ℝ) * ((3 * m).factorial : ℝ))

noncomputable def evenProfile (m : ℕ) (x : ℝ) : ℝ :=
  profileCoefficient m * x ^ (2 * m) * (centeredFourier m x).re

theorem mem_openUnitCube {m : ℕ} {u : EvenCoordinates m} :
    u ∈ openUnitCube m ↔ ∀ j, 0 < u j ∧ u j < 1 := by simp [openUnitCube]

theorem isOpen_openUnitCube (m : ℕ) : IsOpen (openUnitCube m) := by
  exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

theorem measurable_evenWeight (m : ℕ) : Measurable (evenWeight m) := by
  apply Measurable.indicator _ (isOpen_openUnitCube m).measurableSet
  unfold betaProduct betaFactor differenceProduct
  fun_prop

theorem evenWeight_nonneg (m : ℕ) (u : EvenCoordinates m) : 0 ≤ evenWeight m u := by
  by_cases hu : u ∈ openUnitCube m
  · rw [evenWeight, indicator_of_mem hu]
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro j _
      exact Real.rpow_nonneg (mul_nonneg (mem_openUnitCube.mp hu j).1.le
        (sub_nonneg.mpr (mem_openUnitCube.mp hu j).2.le)) _
    · apply Finset.prod_nonneg
      intro j _
      apply Finset.prod_nonneg
      intro k _
      exact Real.rpow_nonneg (abs_nonneg _) _
  · simp only [evenWeight, indicator_of_notMem hu, le_refl]

theorem norm_fourier_integrand (m : ℕ) (x : ℝ) (u : EvenCoordinates m) :
    ‖Complex.exp (Complex.I * (x : ℂ) * ((∑ j, u j : ℝ) : ℂ)) * (evenWeight m u : ℂ)‖ =
      |evenWeight m u| := by
  simp [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]

/-- Dominated continuity of the oscillatory Selberg integral; the singular weight is the
majorant, and no parameter-dependent domination is needed. -/
theorem continuous_fourierNumerator_of_integrable (m : ℕ)
    (hW : Integrable (evenWeight m) (productVolume m)) : Continuous (fourierNumerator m) := by
  apply continuous_of_dominated (bound := fun u => |evenWeight m u|)
  · intro x
    apply AEStronglyMeasurable.mul
    · exact (by fun_prop : Continuous (fun u : EvenCoordinates m =>
        Complex.exp (Complex.I * (x : ℂ) * ((∑ j, u j : ℝ) : ℂ)))).aestronglyMeasurable
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable hW.aestronglyMeasurable
  · intro x
    exact Eventually.of_forall (fun u => (norm_fourier_integrand m x u).le)
  · simpa only [Real.norm_eq_abs] using hW.norm
  · exact Eventually.of_forall (fun u => by fun_prop)

theorem continuous_centeredFourier_of_integrable (m : ℕ)
    (hW : Integrable (evenWeight m) (productVolume m)) : Continuous (centeredFourier m) := by
  unfold centeredFourier
  apply Continuous.mul
  · fun_prop
  · exact (continuous_fourierNumerator_of_integrable m hW).div_const _

theorem continuous_evenProfile_of_integrable (m : ℕ)
    (hW : Integrable (evenWeight m) (productVolume m)) : Continuous (evenProfile m) := by
  exact (continuous_const.mul (continuous_id.pow _)).mul
    (Complex.continuous_re.comp (continuous_centeredFourier_of_integrable m hW))

/-- The one-coordinate endpoint singularities are integrable by the Beta integral. -/
theorem integrableOn_betaFactor {m : ℕ} (hm : 0 < m) :
    IntegrableOn (betaFactor m) (Ioo (0 : ℝ) 1) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hu : 0 < (1 / (m : ℝ)) := one_div_pos.mpr hmR
  have hbeta := Complex.betaIntegral_convergent
    (u := ((1 / (m : ℝ) : ℝ) : ℂ)) (v := ((1 / (m : ℝ) : ℝ) : ℂ))
    (by simpa only [Complex.ofReal_re] using hu) (by simpa only [Complex.ofReal_re] using hu)
  have hi0 : IntegrableOn (fun t : ℝ =>
      (t : ℂ) ^ (((1 / (m : ℝ) : ℝ) : ℂ) - 1) *
        (1 - (t : ℂ)) ^ (((1 / (m : ℝ) : ℝ) : ℂ) - 1)) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hbeta
  have hiNorm : IntegrableOn (fun t : ℝ =>
      ‖(t : ℂ) ^ (((1 / (m : ℝ) : ℝ) : ℂ) - 1) *
        (1 - (t : ℂ)) ^ (((1 / (m : ℝ) : ℝ) : ℂ) - 1)‖) (Ioc (0 : ℝ) 1) := hi0.norm
  have hi := hiNorm.mono_set (Ioo_subset_Ioc_self : Ioo (0 : ℝ) 1 ⊆ Ioc 0 1)
  apply hi.congr_fun _ measurableSet_Ioo
  intro t ht
  dsimp only
  have hone : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, hone, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  unfold betaFactor betaExponent
  rw [Real.mul_rpow ht.1.le (sub_pos.mpr ht.2).le]

/-- The product of Beta factors is integrable over the product-volume cube. -/
theorem integrableOn_betaProduct {m : ℕ} (hm : 0 < m) :
    IntegrableOn (betaProduct m) (openUnitCube m) (productVolume m) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  change Integrable (fun u : EvenCoordinates m => ∏ j, betaFactor m (u j))
    ((Measure.pi (fun _ : Fin (2 * m) => (volume : Measure ℝ))).restrict
      (Set.univ.pi (fun _ => Ioo (0 : ℝ) 1)))
  rw [Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (fun _ => integrableOn_betaFactor hm)

theorem betaProduct_nonneg_of_mem {m : ℕ} {u : EvenCoordinates m} (hu : u ∈ openUnitCube m) :
    0 ≤ betaProduct m u := by
  apply Finset.prod_nonneg
  intro j _
  exact Real.rpow_nonneg (mul_nonneg (mem_openUnitCube.mp hu j).1.le
    (sub_nonneg.mpr (mem_openUnitCube.mp hu j).2.le)) _

theorem differenceProduct_nonneg (m : ℕ) (u : EvenCoordinates m) : 0 ≤ differenceProduct m u := by
  apply Finset.prod_nonneg
  intro j _
  apply Finset.prod_nonneg
  intro k _
  exact Real.rpow_nonneg (abs_nonneg _) _

/-- The Vandermonde product is bounded above by one throughout the unit cube. -/
theorem differenceProduct_le_one {m : ℕ} (_hm : 0 < m) {u : EvenCoordinates m}
    (hu : u ∈ openUnitCube m) : differenceProduct m u ≤ 1 := by
  have hexp : 0 ≤ differenceExponent m := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  apply Finset.prod_le_one₀
  · intro j _
    apply Finset.prod_nonneg
    intro k _
    exact Real.rpow_nonneg (abs_nonneg _) _
  · intro j _
    apply Finset.prod_le_one₀
    · intro k _
      exact Real.rpow_nonneg (abs_nonneg _) _
    · intro k _
      apply Real.rpow_le_one (abs_nonneg _) _ hexp
      apply abs_le.mpr
      constructor <;> linarith [(mem_openUnitCube.mp hu j).1, (mem_openUnitCube.mp hu j).2,
        (mem_openUnitCube.mp hu k).1, (mem_openUnitCube.mp hu k).2]

/-- The full singular Selberg weight is integrable; no Selberg evaluation is needed. -/
theorem integrable_evenWeight {m : ℕ} (hm : 0 < m) :
    Integrable (evenWeight m) (productVolume m) := by
  apply (integrable_indicator_iff (isOpen_openUnitCube m).measurableSet).mpr
  apply (integrableOn_betaProduct hm).mono'
  · apply Measurable.aestronglyMeasurable
    unfold betaProduct betaFactor differenceProduct
    fun_prop
  · filter_upwards [ae_restrict_mem (isOpen_openUnitCube m).measurableSet] with u hu
    change ‖betaProduct m u * differenceProduct m u‖ ≤ betaProduct m u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (betaProduct_nonneg_of_mem hu) (differenceProduct_nonneg m u))]
    have h := mul_le_mul_of_nonneg_left (differenceProduct_le_one hm hu) (betaProduct_nonneg_of_mem hu)
    simpa only [mul_one] using h

/-- The source even-coupling profile is continuous, with the singular integral fully justified. -/
theorem continuous_evenProfile {m : ℕ} (hm : 0 < m) : Continuous (evenProfile m) :=
  continuous_evenProfile_of_integrable m (integrable_evenWeight hm)

theorem continuousOn_betaProduct (m : ℕ) : ContinuousOn (betaProduct m) (openUnitCube m) := by
  change ContinuousOn (fun u : EvenCoordinates m => ∏ j, (u j * (1 - u j)) ^ betaExponent m) _
  apply continuousOn_finsetProd
  intro j _
  apply ContinuousOn.rpow_const ((continuous_apply j).continuousOn.mul
    (continuousOn_const.sub (continuous_apply j).continuousOn))
  intro u hu
  exact Or.inl (ne_of_gt (mul_pos (mem_openUnitCube.mp hu j).1 (sub_pos.mpr (mem_openUnitCube.mp hu j).2)))

theorem continuous_differenceProduct (m : ℕ) : Continuous (differenceProduct m) := by
  have hexp : 0 ≤ differenceExponent m := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  unfold differenceProduct
  apply continuous_finsetProd
  intro j _
  apply continuous_finsetProd
  intro k _
  exact (((continuous_apply j).sub (continuous_apply k)).abs).rpow_const (fun _ => Or.inr hexp)

/-- The weight is continuous at every interior point, although it has integrable endpoint
singularities at the boundary. -/
theorem continuousAt_evenWeight_of_mem {m : ℕ} {u : EvenCoordinates m}
    (hu : u ∈ openUnitCube m) : ContinuousAt (evenWeight m) u := by
  have hc := ((continuousOn_betaProduct m).mul (continuous_differenceProduct m).continuousOn).continuousAt
    ((isOpen_openUnitCube m).mem_nhds hu)
  have heq : evenWeight m =ᶠ[𝓝 u] (fun v => betaProduct m v * differenceProduct m v) := by
    filter_upwards [(isOpen_openUnitCube m).mem_nhds hu] with v hv
    exact indicator_of_mem hv _
  exact hc.congr_of_eventuallyEq heq

theorem evenWeight_pos_of_mem_injective {m : ℕ} {u : EvenCoordinates m}
    (hu : u ∈ openUnitCube m) (hinj : Function.Injective u) : 0 < evenWeight m u := by
  rw [evenWeight, indicator_of_mem hu]
  apply mul_pos
  · apply Finset.prod_pos
    intro j _
    exact Real.rpow_pos_of_pos
      (mul_pos (mem_openUnitCube.mp hu j).1 (sub_pos.mpr (mem_openUnitCube.mp hu j).2)) _
  · apply Finset.prod_pos
    intro j _
    apply Finset.prod_pos
    intro k hk
    have hjk : j < k := (Finset.mem_filter.mp hk).2
    have hne : u j ≠ u k := fun h => (ne_of_lt hjk) (hinj h)
    exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) _

/-- One strictly ordered interior configuration used only to establish positive mass. -/
noncomputable def interiorGrid (m : ℕ) : EvenCoordinates m :=
  fun j => ((j.val : ℝ) + 1) / ((2 * m : ℕ) + 1 : ℝ)

theorem interiorGrid_mem (m : ℕ) : interiorGrid m ∈ openUnitCube m := by
  apply mem_openUnitCube.mpr
  intro j
  have hden : (0 : ℝ) < (2 * m : ℕ) + 1 := by positivity
  have hj : (j.val : ℝ) < (2 * m : ℕ) := by exact_mod_cast j.isLt
  refine ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr ?_⟩
  linarith

theorem interiorGrid_injective (m : ℕ) : Function.Injective (interiorGrid m) := by
  intro j k h
  have hden : ((2 * m : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  have h' := (div_left_inj' hden).mp h
  apply Fin.ext
  have heq : (j.val : ℝ) = (k.val : ℝ) := by linarith
  exact_mod_cast heq

/-- The exact Selberg normalization is strictly positive. -/
theorem normalization_pos {m : ℕ} (hm : 0 < m) : 0 < normalization m := by
  have : Measure.IsOpenPosMeasure (productVolume m) := by
    unfold productVolume
    infer_instance
  have hpos := evenWeight_pos_of_mem_injective (interiorGrid_mem m) (interiorGrid_injective m)
  have hcont := continuousAt_evenWeight_of_mem (interiorGrid_mem m)
  have hnh : {u : EvenCoordinates m | 0 < evenWeight m u} ∈ 𝓝 (interiorGrid m) :=
    hcont.tendsto.eventually (Ioi_mem_nhds hpos)
  have hsupp : Function.support (evenWeight m) ∈ 𝓝 (interiorGrid m) :=
    mem_of_superset hnh (fun _ hu => ne_of_gt hu)
  exact (integral_pos_iff_support_of_nonneg (evenWeight_nonneg m) (integrable_evenWeight hm)).mpr
    (Measure.measure_pos_of_mem_nhds (productVolume m) hsupp)

/-- Finiteness of the positive weight mass, stated without relying on totalized real integrals. -/
theorem normalization_mass_finite {m : ℕ} (hm : 0 < m) :
    (∫⁻ u, ENNReal.ofReal (evenWeight m u) ∂productVolume m) < ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_evenWeight hm)
    (Eventually.of_forall (evenWeight_nonneg m))]
  exact ENNReal.ofReal_lt_top

theorem normalization_eq_cubeIntegral (m : ℕ) : normalization m =
    ∫ u in openUnitCube m, betaProduct m u * differenceProduct m u ∂productVolume m := by
  rw [normalization, evenWeight, integral_indicator (isOpen_openUnitCube m).measurableSet]

/-- The normalized Selberg Fourier transform has the characteristic-function bound. -/
theorem norm_centeredFourier_le_one {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ‖centeredFourier m x‖ ≤ 1 := by
  have hZ := normalization_pos hm
  have hnum : ‖fourierNumerator m x‖ ≤ normalization m := by
    calc
      _ ≤ ∫ u, ‖Complex.exp (Complex.I * (x : ℂ) * ((∑ j, u j : ℝ) : ℂ)) *
          (evenWeight m u : ℂ)‖ ∂productVolume m := norm_integral_le_integral_norm _
      _ = _ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro u
        dsimp only
        rw [norm_fourier_integrand, abs_of_nonneg (evenWeight_nonneg m u)]
  have hphase : ‖Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  rw [centeredFourier, norm_mul, hphase, one_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hZ]
  exact (div_le_one hZ).mpr hnum

end SineBetaBKT.Selberg
