import DistinguishedPainleve.Section2
import SineBetaBKT.HalfPlaneVitali
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! The normal-family and Cauchy derivative arguments in Proposition 2.4,
equations (52)–(55) of arXiv:2009.04760v3. -/

open Filter Set
open scoped Topology

namespace DistinguishedPainleve

theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem isPreconnected_rightHalfPlane : IsPreconnected rightHalfPlane :=
  (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected

/-- Holomorphic functions on the right half-plane are determined by their values
on a positive real tail. Apply the identity theorem at the accumulation point `r + 1`. -/
theorem rightHalfPlane_eqOn_of_eq_realTail {A B : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hA : AnalyticOnNhd ℂ A rightHalfPlane) (hB : AnalyticOnNhd ℂ B rightHalfPlane)
    (hreal : ∀ t : ℝ, r < t → A (t : ℂ) = B (t : ℂ)) : EqOn A B rightHalfPlane := by
  let a := r + 1
  have hra : r < a := lt_add_of_pos_right r zero_lt_one
  have ha : (a : ℂ) ∈ rightHalfPlane := by
    simpa only [rightHalfPlane, mem_ofPred_eq, Complex.ofReal_re] using hr.trans_lt hra
  apply hA.eqOn_of_preconnected_of_frequently_eq hB isPreconnected_rightHalfPlane ha
  have hmap : Tendsto Complex.ofReal (𝓝[Ioi a] a) (𝓝[≠] (a : ℂ)) := by
    exact
      (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (s := Ioi a) (x := a) (t := ({(a : ℂ)} : Set ℂ)ᶜ) (by
          intro t ht heq
          have ht' : a < t := ht
          have heq' : Complex.ofReal t = a := Set.mem_singleton_iff.mp heq
          exact ht'.ne' (by exact_mod_cast heq')))
  have : NeBot (𝓝[Ioi a] a) := nhdsWithin_Ioi_neBot le_rfl
  have hnear : ∀ᶠ t in 𝓝[Ioi a] a, t ∈ Ioi a := self_mem_nhdsWithin
  apply hmap.frequently
  exact (hnear.mono fun t ht => hreal t (hra.trans ht)).frequently

/-- Holomorphic functions on the right half-plane are determined by their values
on the positive real axis. -/
theorem rightHalfPlane_eqOn_of_eq_positiveReal {A B : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ A rightHalfPlane) (hB : AnalyticOnNhd ℂ B rightHalfPlane)
    (hreal : ∀ t : ℝ, 0 < t → A (t : ℂ) = B (t : ℂ)) : EqOn A B rightHalfPlane :=
  rightHalfPlane_eqOn_of_eq_realTail le_rfl hA hB hreal

/-- The normal-family step of Proposition 2.4. Compact bounds yield an analytic
ultrafilter limit. Every subsequence has the same limit along its free ultrafilter,
by the positive-real-axis convergence and the identity theorem. -/
theorem rightHalfPlane_normalFamily {F : ℕ → ℂ → ℂ} {U : ℝ → ℂ}
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) rightHalfPlane)
    (hbound : ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane →
      ∃ M : ℝ, ∀ n z, z ∈ K → ‖F n z‖ ≤ M)
    (hreal : ∀ t : ℝ, 0 < t → Tendsto (fun n => F n (t : ℂ)) atTop (𝓝 (U t))) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A rightHalfPlane ∧
      (∀ t : ℝ, 0 < t → A (t : ℂ) = U t) ∧
      TendstoLocallyUniformlyOn F A atTop rightHalfPlane := by
  have hdiff (n : ℕ) : DifferentiableOn ℂ (F n) rightHalfPlane := (hF n).differentiableOn
  have hrestrict {B : ℂ → ℂ} (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
      (hBpoint : ∀ z ∈ rightHalfPlane, Tendsto (fun n => F (k n) z)
        (↑(Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ) (𝓝 (B z))) :
      ∀ t : ℝ, 0 < t → B (t : ℂ) = U t := by
    intro t ht
    have htC : (t : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using ht
    exact tendsto_nhds_unique (hBpoint (t : ℂ) htC)
      (((hreal t ht).comp hk).mono_left (Ultrafilter.of_le atTop))
  obtain ⟨A, hA, _, hApoint, _⟩ :=
    SineBetaBKT.exists_holomorphic_ultrafilter_limit isOpen_rightHalfPlane hdiff hbound
  have hArestrict := hrestrict id tendsto_id hApoint
  refine ⟨A, hA, hArestrict, ?_⟩
  apply SineBetaBKT.tendstoLocallyUniformlyOn_of_pointwise_of_local_lipschitz _
    (fun _ => SineBetaBKT.holomorphic_family_local_lipschitz isOpen_rightHalfPlane hdiff hbound)
  intro z hz
  by_contra h
  obtain ⟨V, hV, hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨k, hk, hkbad⟩ := exists_seq_forall_of_frequently hbad
  have hkbound (K : Set ℂ) (hK : IsCompact K) (hKsub : K ⊆ rightHalfPlane) :
      ∃ M : ℝ, ∀ n z, z ∈ K → ‖F (k n) z‖ ≤ M := by
    obtain ⟨M, hM⟩ := hbound K hK hKsub
    exact ⟨M, fun n w hw => hM (k n) w hw⟩
  obtain ⟨B, hB, _, hBpoint, _⟩ :=
    SineBetaBKT.exists_holomorphic_ultrafilter_limit isOpen_rightHalfPlane
      (fun n => hdiff (k n)) hkbound
  have hBA := rightHalfPlane_eqOn_of_eq_positiveReal hB hA
    (fun t ht => (hrestrict k hk hBpoint t ht).trans (hArestrict t ht).symm) hz
  rw [← hBA] at hV
  obtain ⟨n, hn⟩ := ((hBpoint z hz).eventually_mem hV).exists
  exact hkbad n hn

/-- Cauchy's integral formula propagates locally uniform convergence to every
complex derivative, as used after the normal-family argument in (55). -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv_rightHalfPlane
    {F : ℕ → ℂ → ℂ} {A : ℂ → ℂ}
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) rightHalfPlane)
    (hlim : TendstoLocallyUniformlyOn F A atTop rightHalfPlane) (p : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv p (F n))
      (iteratedDeriv p A) atTop rightHalfPlane := by
  have hAnalytic (k : ℕ) (n : ℕ) :
      AnalyticOnNhd ℂ (iteratedDeriv k (F n)) rightHalfPlane := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hF n
    | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv
  induction p with
  | zero => simpa only [iteratedDeriv_zero] using hlim
  | succ p ih =>
    simpa only [iteratedDeriv_succ, Function.comp_def] using
      ih.deriv (Eventually.of_forall fun n => (hAnalytic p n).differentiableOn)
        isOpen_rightHalfPlane

/-- Proposition 2.4 follows from the finite integral formula, analyticity of the
deformed Laguerre integrals and compact-local bounds for the normalized integrals. -/
theorem proposition2_4_of_finiteIntegralRepresentation
    (hfinite : FiniteIntegralRepresentation)
    (hF : ∀ (s : ℝ), -(1 / 2 : ℝ) < s →
      ∀ n : ℕ, AnalyticOnNhd ℂ (laguerrePhi (n + 1) s) rightHalfPlane)
    (hbound : ∀ (s : ℝ), -(1 / 2 : ℝ) < s →
      ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane →
        ∃ M : ℝ, ∀ n : ℕ, ∀ z ∈ K, ‖laguerrePhi (n + 1) s z‖ ≤ M) :
    Proposition2_4 := by
  intro s hs
  have hreal (t : ℝ) (ht : 0 < t) :
      Tendsto (fun n : ℕ => laguerrePhi (n + 1) s (t : ℂ)) atTop (𝓝 (phi s hs t)) := by
    simpa only [← hfinite _ s t (Nat.succ_pos _) hs ht.le] using tendsto_finitePhi s hs t
  obtain ⟨A, hA, hArestrict, hlim⟩ := rightHalfPlane_normalFamily (hF s hs) (hbound s hs) hreal
  let f := Function.update A 0 (phi s hs 0)
  have hAf : EqOn A f rightHalfPlane := by
    intro z hz
    have hz₀ : z ≠ 0 := by
      rintro rfl
      simp [rightHalfPlane] at hz
    simp [f, Function.update_of_ne hz₀]
  refine ⟨f, hA.congr isOpen_rightHalfPlane hAf, hF s hs, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, fun n => (hfinite (n + 1) s t (Nat.succ_pos _) hs ht).symm⟩
    rcases ht.eq_or_lt with rfl | hpos
    · simp [f]
    · have htC : (t : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using hpos
      exact (hAf htC).symm.trans (hArestrict t hpos)
  · intro z hz p
    exact (tendstoLocallyUniformlyOn_iteratedDeriv_rightHalfPlane (hF s hs)
      (hlim.congr_right fun _ hz => hAf hz) p).tendsto_at hz

end DistinguishedPainleve
