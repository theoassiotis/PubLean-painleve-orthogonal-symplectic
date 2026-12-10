import DistinguishedPainleve.Section2Endpoint
import DistinguishedPainleve.Section2LaguerreAnalytic
import DistinguishedPainleve.Section2NormalFamily

/-! Positivity of the characteristic functions in the proof of Theorem 1.2,
following the two cases after (55) and the comparison in (56). -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

theorem continuous_phi (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    Continuous (phi s hs) := by
  rw [funext (phi_eq_charFun s hs)]
  exact continuous_charFun.comp (by fun_prop)

theorem continuous_finitePhi (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    Continuous (JointMoments.normalizedTraceCharacteristic (n + 1) s) := by
  rw [finiteTraceLaw_charFun s hs n]
  exact continuous_charFun.comp (by fun_prop)

theorem finitePhi_even (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    Function.Even (JointMoments.normalizedTraceCharacteristic (n + 1) s) := by
  intro t
  rw [finiteTraceLaw_charFun s hs n, finiteTraceLaw_toMeasure]
  let μ := (JointMoments.huaPickrell (n + 1) s).map JointMoments.normalizedTrace
  change charFun μ (-t / 2) = charFun μ (t / 2)
  calc
    _ = charFun (μ.map fun x => (-1 : ℝ) * x) (t / 2) := by rw [charFun_map_mul]; congr 1; ring
    _ = _ := by
      simpa only [neg_one_mul] using
        congrArg (fun ρ : Measure ℝ => charFun ρ (t / 2))
          (JointMoments.map_neg_normalizedTraceLaw s hs n)

theorem finitePhi_im_eq_zero (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) (t : ℝ) :
    (JointMoments.normalizedTraceCharacteristic (n + 1) s t).im = 0 := by
  have h := finitePhi_even s hs n t
  rw [finiteTraceLaw_charFun s hs n] at h ⊢
  dsimp only at h ⊢
  rw [neg_div, charFun_neg] at h
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  linarith

theorem finitePhi_zero (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    JointMoments.normalizedTraceCharacteristic (n + 1) s 0 = 1 := by
  rw [finiteTraceLaw_charFun s hs n]
  simp

/-- The real form of (43), after removing the exponential prefactor. -/
theorem exp_mul_finitePhi_re_eq_laguerreIntegral (hfinite : FiniteIntegralRepresentation)
    (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : -(1 / 2 : ℝ) < s) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t / 2) * (JointMoments.normalizedTraceCharacteristic N s t).re =
      (∫ y in positiveRows N, laguerreRealIntegrand N s (t / (N : ℝ)) y) /
        laguerreMassConstant N s := by
  rw [hfinite N s t hN hs ht, laguerrePhi_ofReal_eq N s ht, Complex.ofReal_re,
    ← mul_assoc, ← mul_div_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  ring

private theorem laguerreRealIntegrand_le_of_shift {N : ℕ} {s u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) (hpow : ∀ {a b : ℝ}, 0 < a → a ≤ b → a ^ s ≤ b ^ s)
    {y : JointMoments.Row N} (hy : y ∈ positiveRows N) :
    laguerreRealIntegrand N s u y ≤ laguerreRealIntegrand N s v y := by
  unfold laguerreRealIntegrand
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.prod_le_prod₀
  · intro j _
    have hj := hy j
    have hju : 0 < y j + u := by linarith
    positivity
  · intro j _
    have hj := hy j
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hpow (by linarith) (add_le_add_right huv _))
        (Real.rpow_nonneg hj.le _)) (Real.exp_pos _).le

private theorem laguerreRealIntegrand_ge_of_shift {N : ℕ} {s u v : ℝ} (hs : s ≤ 0)
    (hu : 0 ≤ u) (huv : u ≤ v) {y : JointMoments.Row N} (hy : y ∈ positiveRows N) :
    laguerreRealIntegrand N s v y ≤ laguerreRealIntegrand N s u y := by
  unfold laguerreRealIntegrand
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.prod_le_prod₀
  · intro j _
    have hj := hy j
    have hjv : 0 < y j + v := by linarith
    positivity
  · intro j _
    have hj := hy j
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by linarith) (add_le_add_right huv _) hs)
        (Real.rpow_nonneg hj.le _)) (Real.exp_pos _).le

private theorem re_pos_of_weighted_antitone {A : ℂ → ℂ} {U : ℝ → ℂ}
    (hA : AnalyticOnNhd ℂ A rightHalfPlane) (hreal : ∀ t : ℝ, 0 < t → A t = U t)
    (hU : Continuous U) (hU₀ : U 0 = 1) (hIm : ∀ t : ℝ, (U t).im = 0)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (t / 2) * (U t).re)
    (hanti : AntitoneOn (fun t : ℝ => Real.exp (t / 2) * (U t).re) (Ici 0))
    (t : ℝ) (ht : 0 ≤ t) : 0 < (U t).re := by
  by_contra! h
  have htail (u : ℝ) (hu : t < u) : A u = 0 := by
    rw [hreal u (ht.trans_lt hu)]
    apply Complex.ext
    · have h₀ := nonneg_of_mul_nonneg_right (hnonneg u (ht.trans hu.le)) (Real.exp_pos (u / 2))
      have h₁ := nonpos_of_mul_nonpos_right
        ((hanti ht (ht.trans hu.le) hu.le).trans
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h)) (Real.exp_pos (u / 2))
      simpa only [Complex.zero_re] using h₁.antisymm h₀
    · simpa using hIm u
  have hAz := rightHalfPlane_eqOn_of_eq_realTail ht hA
    (analyticOnNhd_const (v := (0 : ℂ))) htail
  have hnear : ∀ᶠ u : ℝ in 𝓝 0, 0 < (U u).re := by
    have hU₀' : 0 < (U 0).re := by simp [hU₀]
    exact (Complex.continuous_re.comp hU).continuousAt.eventually (lt_mem_nhds hU₀')
  have hnear' := hnear.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have : NeBot (𝓝[Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
  have hpos : ∀ᶠ x : ℝ in 𝓝[Ioi (0 : ℝ)] 0, x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨u, hu, huPos⟩ := (hpos.and hnear').exists
  have hu' : 0 < u := hu
  have huC : (u : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using hu'
  have hUz : U u = 0 := (hreal u hu').symm.trans (hAz huC)
  simp [hUz] at huPos

/-- In (56) a positive tilt gives the lower bound `Real.exp (-t / 2)`.
For nonpositive tilt the integral decreases, and a zero would force an
analytic continuation to vanish on the entire right half-plane. -/
theorem finitePhi_phi_re_pos (hfinite : FiniteIntegralRepresentation) (h24 : Proposition2_4)
    (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    (∀ n t, 0 < (JointMoments.normalizedTraceCharacteristic (n + 1) s t).re) ∧
      ∀ t, 0 < (phi s hs t).re := by
  obtain ⟨A, hA, hF, hreal, _⟩ := h24 s hs
  let W (U : ℝ → ℂ) (t : ℝ) := Real.exp (t / 2) * (U t).re
  let F (n : ℕ) := JointMoments.normalizedTraceCharacteristic (n + 1) s
  have hW (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
      W (F n) t = (∫ y in positiveRows (n + 1),
        laguerreRealIntegrand (n + 1) s (t / ((n + 1 : ℕ) : ℝ)) y) /
          laguerreMassConstant (n + 1) s :=
    exp_mul_finitePhi_re_eq_laguerreIntegral hfinite _ (Nat.succ_pos _) s hs ht
  have hWlim (t : ℝ) : Tendsto (fun n => W (F n) t) atTop (𝓝 (W (phi s hs) t)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_finitePhi s hs t)).const_mul _
  have hneg (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ W (F n) t := by
    rw [hW n ht]
    exact div_nonneg (setIntegral_nonneg (measurableSet_positiveRows _)
      (fun _ hy => laguerreRealIntegrand_nonneg _ _ (by positivity) hy))
      (laguerreMassConstant_pos _ hs).le
  have hMono (h : 0 ≤ s) (n : ℕ) : MonotoneOn (W (F n)) (Ici 0) := by
    intro a ha b hb hab
    rw [hW n ha, hW n hb]
    have ha' : 0 ≤ a / ((n + 1 : ℕ) : ℝ) := div_nonneg ha (by positivity)
    have hb' : 0 ≤ b / ((n + 1 : ℕ) : ℝ) := div_nonneg hb (by positivity)
    apply div_le_div_of_nonneg_right _ (laguerreMassConstant_pos _ hs).le
    apply setIntegral_mono_on (integrableOn_laguerreRealIntegrand _ hs ha')
      (integrableOn_laguerreRealIntegrand _ hs hb') (measurableSet_positiveRows _)
    exact fun _ hy => laguerreRealIntegrand_le_of_shift ha'
      (div_le_div_of_nonneg_right hab (by positivity)) (fun ha hab => Real.rpow_le_rpow ha.le hab h) hy
  have hAnti (h : s ≤ 0) (n : ℕ) : AntitoneOn (W (F n)) (Ici 0) := by
    intro a ha b hb hab
    rw [hW n ha, hW n hb]
    have ha' : 0 ≤ a / ((n + 1 : ℕ) : ℝ) := div_nonneg ha (by positivity)
    have hb' : 0 ≤ b / ((n + 1 : ℕ) : ℝ) := div_nonneg hb (by positivity)
    apply div_le_div_of_nonneg_right _ (laguerreMassConstant_pos _ hs).le
    apply setIntegral_mono_on (integrableOn_laguerreRealIntegrand _ hs hb')
      (integrableOn_laguerreRealIntegrand _ hs ha') (measurableSet_positiveRows _)
    exact fun _ hy => laguerreRealIntegrand_ge_of_shift h ha'
      (div_le_div_of_nonneg_right hab (by positivity)) hy
  have hPos : (∀ n t, 0 ≤ t → 0 < (F n t).re) ∧ ∀ t, 0 ≤ t → 0 < (phi s hs t).re := by
    by_cases h : 0 < s
    · have hl (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : 1 ≤ W (F n) t := by
        have hzero : (0 : ℝ) ∈ Ici 0 := Set.mem_Ici.mpr le_rfl
        simpa [W, F, finitePhi_zero s hs n] using hMono h.le n hzero ht ht
      have hlimit (t : ℝ) (ht : 0 ≤ t) : 1 ≤ W (phi s hs) t :=
        ge_of_tendsto (hWlim t) (Eventually.of_forall fun n => hl n t ht)
      exact ⟨fun n t ht => pos_of_mul_pos_right (zero_lt_one.trans_le (hl n t ht)) (Real.exp_pos _).le,
        fun t ht => pos_of_mul_pos_right (zero_lt_one.trans_le (hlimit t ht)) (Real.exp_pos _).le⟩
    · have h' := le_of_not_gt h
      have hAntiLim : AntitoneOn (W (phi s hs)) (Ici 0) := fun a ha b hb hab =>
        le_of_tendsto_of_tendsto (hWlim b) (hWlim a)
          (Eventually.of_forall fun n => hAnti h' n ha hb hab)
      have hnegLim (t : ℝ) (ht : 0 ≤ t) : 0 ≤ W (phi s hs) t :=
        ge_of_tendsto (hWlim t) (Eventually.of_forall fun n => hneg n t ht)
      exact ⟨fun n => re_pos_of_weighted_antitone (hF n)
          (fun t ht => (hreal t ht.le).2 n) (continuous_finitePhi s hs n)
          (finitePhi_zero s hs n) (finitePhi_im_eq_zero s hs n) (hneg n) (hAnti h' n),
        re_pos_of_weighted_antitone hA (fun t ht => (hreal t ht.le).1) (continuous_phi s hs)
          (phi_zero s hs) (phi_im_eq_zero s hs) hnegLim hAntiLim⟩
  constructor
  · intro n t
    rcases le_total 0 t with ht | ht
    · exact hPos.1 n t ht
    · rw [← finitePhi_even s hs n t]
      exact hPos.1 n (-t) (neg_nonneg.mpr ht)
  · intro t
    rcases le_total 0 t with ht | ht
    · exact hPos.2 t ht
    · rw [← phi_even s hs t]
      exact hPos.2 (-t) (neg_nonneg.mpr ht)

end

end DistinguishedPainleve
