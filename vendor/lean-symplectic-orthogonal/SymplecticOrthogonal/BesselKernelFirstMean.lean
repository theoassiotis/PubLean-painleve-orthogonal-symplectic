module

public import SymplecticOrthogonal.BesselMeanReduction
public import SymplecticOrthogonal.LaguerreKernelFirstMean
import InverseWishart.CorrelationLimit
import InverseWishart.FiniteKernelTransport
import InverseWishart.LaguerreFixedWindow
import InverseWishart.LaguerreHardEdge
import InverseWishart.UniformSmallParticles

/-! The scalar Bessel integral follows from the finite Laguerre first means,
the compact hard-edge limit, and the two weighted tail bounds. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open InverseWishart InverseWishart.Draft

private def weightedFiniteKernel (a : ℝ) (N : ℕ) (x : Positive) : ℝ :=
  x.val / 2 * scaledInverseLaguerreKernel a N x x

private def weightedLimitKernel (a : ℝ) (x : Positive) : ℝ :=
  x.val / 2 * inverseBesselKernel a x x

private theorem weightedFiniteKernel_nonneg {a : ℝ} (ha : -1 < a) (N : ℕ) (x : Positive) :
    0 ≤ weightedFiniteKernel a N x := by
  by_cases hN : 0 < N
  · have hK := scaledInverseLaguerreKernelDet_nonneg a ha hN (fun _ : Fin 1 => x)
    apply mul_nonneg (div_nonneg x.property.le (by norm_num))
    simpa [kernelDet, Matrix.det_fin_one] using hK
  · simp [weightedFiniteKernel, scaledInverseLaguerreKernel, hN]

private theorem weightedLimitKernel_nonneg {a : ℝ} (ha : -1 < a) (x : Positive) :
    0 ≤ weightedLimitKernel a x := by
  have hK := inverseBesselKernelDet_nonneg_of_limit
    (inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit) a ha (fun _ : Fin 1 => x)
  apply mul_nonneg (div_nonneg x.property.le (by norm_num))
  simpa [kernelDet, Matrix.det_fin_one] using hK

private theorem measurable_weightedFiniteKernel {a : ℝ} (ha : -1 < a) (N : ℕ) :
    Measurable (weightedFiniteKernel a N) := by
  exact (measurable_subtype_coe.div_const 2).mul
    ((continuous_scaledInverseLaguerreKernel a ha N).measurable.comp
      (measurable_id.prodMk measurable_id))

private theorem measurable_weightedLimitKernel {a : ℝ} (ha : -1 < a) :
    Measurable (weightedLimitKernel a) := by
  exact (measurable_subtype_coe.div_const 2).mul
    ((measurable_inverseBesselKernel_of_limit
      (inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit) a ha).comp
      (measurable_id.prodMk measurable_id))

private theorem weightedKernel_tendsto {a : ℝ} (ha : -1 < a) (x : Positive) :
    Tendsto (fun N => weightedFiniteKernel a N x) atTop (𝓝 (weightedLimitKernel a x)) :=
  (tendsto_inverseBesselKernel_of_limit
    (inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit) a ha x x).const_mul _

private theorem weightedFiniteKernel_upper {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 0 < N → ∀ (x : Positive), 2 ≤ x.val →
      weightedFiniteKernel a N x ≤ C * x.val ^ (-a - 1) := by
  have ha' : -1 < a := by linarith
  obtain ⟨B, hB, hsmall⟩ := laguerreWavefunction_smallArgument_bound a ha'
  let D := max B (Real.Gamma (a + 1))⁻¹
  have hD : 0 < D := hB.trans_le (le_max_left ..)
  refine ⟨D * (2 : ℝ) ^ a, mul_pos hD (by positivity), ?_⟩
  intro N hN x hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let c := 2 / (N : ℝ)
  have hc : 0 < c := div_pos (by norm_num) hN'
  let y := reciprocalPositive hc x
  have hyN : y.val * (N : ℝ) = 2 / x.val := by
    change (2 / (N : ℝ) / x.val) * (N : ℝ) = _
    field_simp [hN'.ne', x.property.ne']
  have hy2 : y.val ≤ 2 / x.val := by
    rw [← hyN]
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact le_mul_of_one_le_right y.property.le hN₁
  have hwave (i : Fin N) : laguerreWavefunction a i.val y ^ 2 ≤ D * (2 / x.val) ^ a := by
    rw [laguerreWavefunction, div_pow, mul_pow, Real.sq_sqrt (laguerreWeight_pos a y).le,
      Real.sq_sqrt (laguerreNormSq_pos ha' i.val).le, mul_comm (laguerreWeight a y.val)]
    change laguerreWavefunctionSq a i.val y.val ≤ _
    by_cases hi : i.val = 0
    · have hΓ : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hzero : laguerreWavefunctionSq a 0 y.val =
          (y.val ^ a * Real.exp (-y.val)) / Real.Gamma (a + 1) := by
        simp [laguerreWavefunctionSq, laguerreNormSq, laguerreWeight, monicLaguerre, hΓ.ne']
      rw [hi, hzero]
      calc
        _ ≤ y.val ^ a / Real.Gamma (a + 1) := by
          apply div_le_div_of_nonneg_right _ hΓ.le
          exact mul_le_of_le_one_right (Real.rpow_nonneg y.property.le _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr y.property.le))
        _ = (Real.Gamma (a + 1))⁻¹ * y.val ^ a := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ _ := mul_le_mul (le_max_right ..) (Real.rpow_le_rpow y.property.le hy2 ha.le)
          (Real.rpow_nonneg y.property.le _) hD.le
    · have hi' : 0 < i.val := Nat.pos_of_ne_zero hi
      have hiR : (0 : ℝ) < i.val := by exact_mod_cast hi'
      have hiN : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
      have hyi : y.val * (i.val : ℝ) ≤ 2 / x.val := by
        rw [← hyN]
        exact mul_le_mul_of_nonneg_left hiN y.property.le
      have hcut : y.val ≤ (i.val : ℝ)⁻¹ := by
        rw [← one_div]
        apply (le_div_iff₀ hiR).mpr
        exact hyi.trans ((div_le_one x.property).mpr hx)
      calc
        _ ≤ B * y.val ^ a * (i.val : ℝ) ^ a := hsmall i.val hi' y.val y.property hcut
        _ = B * (y.val * (i.val : ℝ)) ^ a := by
          rw [Real.mul_rpow y.property.le hiR.le, mul_assoc]
        _ ≤ _ := mul_le_mul (le_max_left ..)
          (Real.rpow_le_rpow (mul_nonneg y.property.le hiR.le) hyi ha.le)
          (Real.rpow_nonneg (mul_nonneg y.property.le hiR.le) _) hD.le
  have hproj : laguerreKernel a N y y ≤ (N : ℝ) * (D * (2 / x.val) ^ a) := by
    rw [laguerreKernel_eq_projection a ha']
    calc
      _ ≤ ∑ _ : Fin N, D * (2 / x.val) ^ a := by
        exact Finset.sum_le_sum fun i _ => by simpa only [pow_two] using hwave i
      _ = _ := by simp [nsmul_eq_mul]
  unfold weightedFiniteKernel
  rw [scaledKernel_eq_reciprocal a hN hc rfl]
  change x.val / 2 * (c / (x.val * x.val) * laguerreKernel a N y y) ≤ _
  calc
    _ ≤ x.val / 2 * (c / (x.val * x.val) * ((N : ℝ) * (D * (2 / x.val) ^ a))) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg x.property.le (by norm_num))
      exact mul_le_mul_of_nonneg_left hproj (div_nonneg hc.le (mul_nonneg x.property.le x.property.le))
    _ = D * (2 / x.val) ^ a / x.val := by
      dsimp only [c]
      field_simp [hN'.ne', x.property.ne']
    _ = _ := by
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) x.property.le,
        show -a - 1 = -(a + 1) by ring, Real.rpow_neg x.property.le,
        Real.rpow_add x.property, Real.rpow_one]
      field_simp [x.property.ne', (Real.rpow_pos_of_pos x.property a).ne']

private theorem weightedFiniteKernel_largeTail {a : ℝ} (ha : 0 < a) (d ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 2 < R ∧ d < R ∧ ∀ {N : ℕ}, 0 < N →
      (∫ x in {x : Positive | R < x.val}, weightedFiniteKernel a N x ∂positiveLebesgue) < ε := by
  obtain ⟨C, hC, htail⟩ := weightedFiniteKernel_upper ha
  have hlim : Tendsto (fun R : ℝ => C * R ^ (-a) / a) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_atTop ha).inv_tendsto_atTop.const_mul C).div_const a
    rw [mul_zero, zero_div] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [Real.rpow_neg hR]
    rfl
  have hsmall : ∀ᶠ R : ℝ in atTop, C * R ^ (-a) / a < ε :=
    hlim.eventually_lt tendsto_const_nhds hε
  obtain ⟨R, hR₂, hdR, hRsmall⟩ :=
    ((eventually_gt_atTop (2 : ℝ)).and ((eventually_gt_atTop d).and hsmall)).exists
  have hR : 0 < R := by linarith
  refine ⟨R, hR₂, hdR, fun {N} hN => ?_⟩
  let S : Set Positive := {x | R < x.val}
  let μ := positiveLebesgue.restrict S
  let g : ℝ → ℝ := fun x => C * x ^ (-a - 1)
  have hm := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
  have hmap : μ.map Subtype.val = volume.restrict (Ioi R) := by
    change (positiveLebesgue.restrict (Subtype.val ⁻¹' Ioi R)).map Subtype.val = _
    rw [← hm.restrict_map, positiveLebesgue_map_coe, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hR.le)]
  have hg : Integrable (g ∘ (Subtype.val : Positive → ℝ)) μ := by
    rw [← hm.integrable_map_iff, hmap]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : -a - 1 < -1) hR).const_mul C
  have hF := (integral_scaledInverseLaguerreKernel_firstMean a ha hN).1
  apply lt_of_le_of_lt (integral_mono_ae (hF.integrableOn (s := S)) hg ?_)
  · change (∫ x, g (x : ℝ) ∂μ) < ε
    rw [← hm.integral_map, hmap, show g = (fun x => C * x ^ (-a - 1)) from rfl,
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -a - 1 < -1) hR,
      show -a - 1 + 1 = -a by ring]
    convert hRsmall using 1
    ring
  · filter_upwards [ae_restrict_mem (μ := positiveLebesgue)
      (measurableSet_Ioi.preimage measurable_subtype_coe : MeasurableSet S)] with x hx
    exact htail hN x (hR₂.le.trans hx.le)

private theorem weightedFiniteKernel_smallTail {a : ℝ} (ha : -1 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {N : ℕ}, 0 < N →
      (∫ x in {x : Positive | x.val < d}, weightedFiniteKernel a N x ∂positiveLebesgue) < ε := by
  obtain ⟨d, hd, h⟩ := uniformSmallParticles_of_wavefunctionBounds
    (laguerreWavefunctionBounds_of_intermediate laguerreIntermediateWavefunctionBounds) a ha (2 * ε)
      (by positivity)
  refine ⟨d, hd, fun {N} hN => ?_⟩
  have hEq : weightedFiniteKernel a N = fun x => (1 / 2 : ℝ) * (x.val * scaledInverseLaguerreKernel a N x x) := by
    funext x
    simp only [weightedFiniteKernel]
    ring
  rw [hEq, integral_const_mul]
  linarith [(h N hN).2]

private theorem weightedKernel_integral_tendsto_compact {a : ℝ} (ha : -1 < a)
    {f : Positive → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Tendsto (fun N => ∫ x, f x * scaledInverseLaguerreKernel a N x x ∂positiveLebesgue) atTop
      (𝓝 (∫ x, f x * inverseBesselKernel a x x ∂positiveLebesgue)) := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Positive)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin 1 => positiveLebesgue) positiveLebesgue :=
    measurePreserving_piUnique _
  let φ := fun z : Fin 1 → Positive => f (z 0)
  have hφ : Continuous φ := hf.comp (continuous_apply 0)
  have hφs : HasCompactSupport φ := hfs.comp_homeomorph (Homeomorph.piUnique (fun _ : Fin 1 => Positive))
  have h := (correlationIntegral_tendsto_of_hardEdge laguerreHardEdgeLimit a ha hφ hφs).2
  have heq (K : Positive → Positive → ℝ) :
      (∫ z, correlationTest K φ z ∂(Measure.pi fun _ : Fin 1 => positiveLebesgue)) =
        ∫ x, f x * K x x ∂positiveLebesgue := by
    have hfun : correlationTest K φ = (fun x => f x * K x x) ∘ e := by
      funext z
      unfold correlationTest
      rw [Matrix.det_fin_one]
      rfl
    rw [hfun]
    exact he.integral_comp' (fun x => f x * K x x)
  simpa only [heq] using h

/-- The weighted diagonal integral at the native reciprocal scale is `1/a`. -/
theorem lintegral_inverseBesselKernel_firstMean (a : ℝ) (ha : 0 < a) :
    (∫⁻ x : Positive, ENNReal.ofReal (x.val / 2 * inverseBesselKernel a x x) ∂positiveLebesgue) =
      ENNReal.ofReal (1 / a) := by
  have ha' : -1 < a := by linarith
  let F := weightedFiniteKernel a
  let G := weightedLimitKernel a
  have hFn (N) (x) : 0 ≤ F N x := weightedFiniteKernel_nonneg ha' N x
  have hGn (x) : 0 ≤ G x := weightedLimitKernel_nonneg ha' x
  have hFm N : Measurable (F N) := measurable_weightedFiniteKernel ha' N
  have hGm : Measurable G := measurable_weightedLimitKernel ha'
  have hE {N : ℕ} (hN : 0 < N) : Integrable (F N) positiveLebesgue ∧
      (∫ x, F N x ∂positiveLebesgue) = 1 / a :=
    integral_scaledInverseLaguerreKernel_firstMean a ha hN
  have hmeanT : Tendsto (fun N => ∫⁻ x, ENNReal.ofReal (F N x) ∂positiveLebesgue) atTop
      (𝓝 (ENNReal.ofReal (1 / a))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [← ofReal_integral_eq_lintegral_ofReal (hE hN).1 (ae_of_all _ (hFn N)), (hE hN).2]
  have hEn : (∫⁻ x, ENNReal.ofReal (G x) ∂positiveLebesgue) ≤ ENNReal.ofReal (1 / a) := by
    calc
      _ = ∫⁻ x, liminf (fun N => ENNReal.ofReal (F N x)) atTop ∂positiveLebesgue :=
        lintegral_congr fun x => (ENNReal.tendsto_ofReal (weightedKernel_tendsto ha' x)).liminf_eq.symm
      _ ≤ liminf (fun N => ∫⁻ x, ENNReal.ofReal (F N x) ∂positiveLebesgue) atTop :=
        lintegral_liminf_le fun N => (hFm N).ennreal_ofReal
      _ = _ := hmeanT.liminf_eq
  have hGI : Integrable G positiveLebesgue :=
    (lintegral_ofReal_ne_top_iff_integrable hGm.aestronglyMeasurable (ae_of_all _ hGn)).mp
      (hEn.trans_lt ENNReal.ofReal_lt_top).ne
  have hle : 1 / a ≤ ∫ x, G x ∂positiveLebesgue := by
    by_contra! hlt
    let ε : ℝ := (1 / a - ∫ x, G x ∂positiveLebesgue) / 3
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
    obtain ⟨d, hd, hsmall⟩ := weightedFiniteKernel_smallTail ha' ε hε
    obtain ⟨R, _, hdR, hlarge⟩ := weightedFiniteKernel_largeTail ha d ε hε
    let C : Set Positive := Subtype.val ⁻¹' Icc d R
    have hC : IsCompact C := by
      rw [Subtype.isCompact_iff]
      have hC' : Subtype.val '' C = Icc d R := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          exact ⟨⟨x, hd.trans_le hx.1⟩, hx, rfl⟩
      rw [hC']
      exact isCompact_Icc
    have hloc : LocallyCompactSpace Positive := isOpen_Ioi.locallyCompactSpace
    obtain ⟨φ, hφone, hφS, _, hφ⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hC isOpen_univ (subset_univ C)
    have hT : Tendsto (fun N => ∫ x, φ x * F N x ∂positiveLebesgue) atTop
        (𝓝 (∫ x, φ x * G x ∂positiveLebesgue)) := by
      let f (x : Positive) := φ x * (x.val / 2)
      have hf : Continuous f := φ.continuous.mul (continuous_subtype_val.div_const 2)
      have hfs : HasCompactSupport f :=
        HasCompactSupport.mul_right (f' := fun x : Positive => x.val / 2) hφS
      simpa only [f, F, G, weightedFiniteKernel, weightedLimitKernel, mul_assoc] using
        weightedKernel_integral_tendsto_compact ha' hf hfs
    have hLower (N : ℕ) (hN : 0 < N) :
        (1 / a - 2 * ε) ≤ (∫ x, φ x * F N x ∂positiveLebesgue) := by
      let S : Set Positive := {x | x.val < d}
      let T : Set Positive := {x | R < x.val}
      have hTm : MeasurableSet T := measurableSet_Ioi.preimage measurable_subtype_coe
      have hdis : Disjoint S T := Set.disjoint_left.mpr fun x hx hy =>
        (not_lt_of_ge hdR.le) (lt_trans hy hx)
      have hcomp : Cᶜ = S ∪ T := by
        ext x
        change ¬ (d ≤ x.val ∧ x.val ≤ R) ↔ x.val < d ∨ R < x.val
        constructor
        · intro hn
          by_cases hx : d ≤ x.val
          · exact Or.inr (lt_of_not_ge fun hR => hn ⟨hx, hR⟩)
          · exact Or.inl (lt_of_not_ge hx)
        · rintro (h | h) ⟨h₁, h₂⟩
          · exact h.not_ge h₁
          · exact h.not_ge h₂
      have hPart := integral_add_compl hC.isClosed.measurableSet (hE hN).1
      rw [hcomp, setIntegral_union hdis hTm (hE hN).1.integrableOn (hE hN).1.integrableOn,
        (hE hN).2] at hPart
      have hN' : 1 / a - 2 * ε ≤ ∫ x in C, F N x ∂positiveLebesgue := by
        linarith [hsmall hN, hlarge hN]
      refine hN'.trans ?_
      calc
        _ = ∫ x in C, φ x * F N x ∂positiveLebesgue := by
          apply setIntegral_congr_fun hC.isClosed.measurableSet
          intro x hx
          change F N x = φ x * F N x
          rw [hφone hx, Pi.one_apply, one_mul]
        _ ≤ _ := by
          apply setIntegral_le_integral
          · apply (hE hN).1.mono' (φ.continuous.measurable.mul (hFm N)).aestronglyMeasurable
            exact ae_of_all _ fun x => by
              change ‖φ x * F N x‖ ≤ F N x
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ x).1 (hFn N x))]
              exact mul_le_of_le_one_left (hFn N x) (hφ x).2
          · exact ae_of_all _ fun x => mul_nonneg (hφ x).1 (hFn N x)
    have hLim := ge_of_tendsto hT ((eventually_gt_atTop (0 : ℕ)).mono hLower)
    have hMono : (∫ x, φ x * G x ∂positiveLebesgue) ≤ ∫ x, G x ∂positiveLebesgue := by
      have hφGI : Integrable (fun x => φ x * G x) positiveLebesgue := by
        apply hGI.mono' (φ.continuous.measurable.mul hGm).aestronglyMeasurable
        exact ae_of_all _ fun x => by
          change ‖φ x * G x‖ ≤ G x
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ x).1 (hGn x))]
          exact mul_le_of_le_one_left (hGn x) (hφ x).2
      exact integral_mono_ae hφGI hGI <| ae_of_all _ fun x =>
        mul_le_of_le_one_left (hGn x) (hφ x).2
    have hbound := hLim.trans hMono
    dsimp only [ε] at hbound
    linarith only [hbound, hlt]
  exact le_antisymm hEn <| (ENNReal.ofReal_le_ofReal hle).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hGI (ae_of_all _ hGn))

theorem bessel_kernelFirstMean : BesselKernelFirstMean :=
  lintegral_inverseBesselKernel_firstMean

theorem bessel_firstInverseMean : BesselFirstInverseMean :=
  bessel_firstInverseMean_of_kernel bessel_kernelFirstMean

end SymplecticOrthogonal
