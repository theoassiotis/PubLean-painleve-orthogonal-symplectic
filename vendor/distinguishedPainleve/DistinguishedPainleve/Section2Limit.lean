import DistinguishedPainleve.Section2Positivity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The logarithmic derivatives in the proof of Theorem 1.2, between (56)
and (57), and passage from (38) to (16). -/

open Filter Set
open scoped Topology

namespace DistinguishedPainleve

noncomputable section

private theorem analyticOnNhd_iteratedDeriv_complex {A : ℂ → ℂ} {V : Set ℂ}
    (hA : AnalyticOnNhd ℂ A V) (k : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv k A) V := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hA
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv

private theorem iteratedDeriv_re_ofReal {A : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hA : AnalyticOnNhd ℂ A V) (k : ℕ) {t : ℝ} (ht : (t : ℂ) ∈ V) :
    iteratedDeriv k (fun u : ℝ => (A u).re) t = (iteratedDeriv k A (t : ℂ)).re := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hEq : iteratedDeriv k (fun u : ℝ => (A u).re) =ᶠ[𝓝 t]
        (fun u : ℝ => (iteratedDeriv k A (u : ℂ)).re) := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (hV.mem_nhds ht)] with u hu
      exact ih hu
    rw [hEq.deriv_eq]
    have hd := (analyticOnNhd_iteratedDeriv_complex hA k _ ht).differentiableAt.hasDerivAt
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd.comp_ofReal).deriv

private theorem iteratedDeriv_tendsto_of_locallyUniform {F : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hF : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (F n) V)
    (h : TendstoLocallyUniformlyOn F A atTop V) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n)) (iteratedDeriv k A) atTop V := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih =>
    have hk : ∀ᶠ n in atTop, DifferentiableOn ℂ (iteratedDeriv k (F n)) V :=
      hF.mono fun _ hn => (analyticOnNhd_iteratedDeriv_complex hn k).differentiableOn
    simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv hk hV

private def complexLogDerivative (A : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv A z / A z

private theorem analyticOnNhd_complexLogDerivative {A : ℂ → ℂ} {V : Set ℂ}
    (hA : AnalyticOnNhd ℂ A V) (hne : ∀ z ∈ V, A z ≠ 0) :
    AnalyticOnNhd ℂ (complexLogDerivative A) V := fun z hz =>
  (analyticAt_id.mul (hA.deriv z hz)).div (hA z hz) (hne z hz)

private theorem complexLogDerivative_eq_real {A : ℂ → ℂ} {U : ℝ → ℂ} {t : ℝ}
    (hA : AnalyticAt ℂ A (t : ℂ)) (hU : (fun u : ℝ => A (u : ℂ)) =ᶠ[𝓝 t] U)
    (hIm : ∀ u, (U u).im = 0) (hpos : 0 < (U t).re) :
    (complexLogDerivative A (t : ℂ)).re = t * deriv (fun u => Real.log (U u).re) t := by
  have hAt : A (t : ℂ) ∈ Complex.slitPlane := by
    rw [hU.eq_of_nhds]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hpos)
  have hLog : (fun u : ℝ => (Complex.log (A (u : ℂ))).re) =ᶠ[𝓝 t]
      (fun u => Real.log (U u).re) := by
    filter_upwards [hU] with u hu
    have hreal : U u = ((U u).re : ℂ) := Complex.ext rfl (by simpa using hIm u)
    rw [hu, Complex.log_re, hreal]
    simpa only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re] using Real.log_abs ((U u).re)
  have hd := (hA.differentiableAt.hasDerivAt.clog hAt).comp_ofReal
  have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
  change deriv (fun u : ℝ => (Complex.log (A (u : ℂ))).re) t =
    (deriv A (t : ℂ) / A (t : ℂ)).re at hre
  rw [← hLog.deriv_eq, hre]
  simp [complexLogDerivative, div_eq_mul_inv, mul_assoc]

private theorem analyticAt_realTau_of_extension {U : ℝ → ℂ} {A : ℂ → ℂ} {t : ℝ}
    (hA : AnalyticOnNhd ℂ A rightHalfPlane)
    (hU : ∀ x : ℝ, 0 < x → A (x : ℂ) = U x) (hIm : ∀ x, (U x).im = 0)
    (hpos : ∀ x, 0 < (U x).re) (ht : 0 < t) :
    AnalyticAt ℝ (fun x => x * deriv (fun u => Real.log (U u).re) x) t := by
  have htC : (t : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using ht
  have h0 : A (t : ℂ) ≠ 0 := by
    rw [hU t ht]
    exact fun h => (hpos t).ne' (by simp [h])
  have hτ : AnalyticAt ℂ (complexLogDerivative A) (t : ℂ) :=
    (analyticAt_id.mul (hA.deriv _ htC)).div (hA _ htC) h0
  have hEq : (fun x : ℝ => (complexLogDerivative A (x : ℂ)).re) =ᶠ[𝓝 t]
      (fun x => x * deriv (fun u => Real.log (U u).re) x) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have hxC : (x : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using hx
    have hnear : ∀ᶠ u : ℝ in 𝓝 x, 0 < u := Ioi_mem_nhds (show 0 < x from hx)
    exact complexLogDerivative_eq_real (hA _ hxC) (hnear.mono fun u hu => hU u hu) hIm (hpos x)
  exact hτ.re_ofReal.congr hEq

/-- Evenness of (t(log U(t))') includes the origin under the totalized
derivative convention and transports every derivative away from it. -/
theorem even_scaledLogDerivative {U : ℝ → ℂ} (hU : Function.Even U) :
    Function.Even (fun t => t * deriv (fun u => Real.log (U u).re) t) := by
  let L := fun u => Real.log (U u).re
  have hL : (fun u => L (-u)) = L := funext fun u => congrArg (fun z : ℂ => Real.log z.re) (hU u)
  intro t
  have hd := deriv_comp_neg L t
  rw [hL] at hd
  change -t * deriv L (-t) = t * deriv L t
  rw [hd]
  ring

theorem analyticAt_finiteTau_of_pos (hfinite : FiniteIntegralRepresentation)
    (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (finiteTau (n + 1) s) t := by
  have h24 := proposition2_4_of_finiteIntegral hfinite
  have hpos := (finitePhi_phi_re_pos hfinite h24 s hs).1 n
  exact analyticAt_realTau_of_extension (analyticOnNhd_laguerrePhi (Nat.succ_pos n) hs)
    (fun x hx => (hfinite (n + 1) s x (Nat.succ_pos n) hs hx.le).symm)
    (finitePhi_im_eq_zero s hs n) hpos ht

/-- For a positive real restriction, locally uniform convergence of the
holomorphic extensions gives all derivatives of the scaled logarithmic
derivative at a positive real point. A common neighborhood exists for
all sufficiently large ranks. -/
theorem tendsto_iteratedDeriv_realTau_positive
    {F : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {U : ℕ → ℝ → ℂ} {u : ℝ → ℂ}
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) rightHalfPlane)
    (hA : AnalyticOnNhd ℂ A rightHalfPlane)
    (hlim : TendstoLocallyUniformlyOn F A atTop rightHalfPlane)
    (hU : ∀ n (x : ℝ), 0 < x → F n (x : ℂ) = U n x)
    (hu : ∀ x : ℝ, 0 < x → A (x : ℂ) = u x)
    (hUIm : ∀ n x, (U n x).im = 0) (huIm : ∀ x, (u x).im = 0)
    (hUpos : ∀ n x, 0 < (U n x).re) (hupos : ∀ x, 0 < (u x).re)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => iteratedDeriv k (fun x => x * deriv (fun y => Real.log (U n y).re) x) t)
      atTop (𝓝 (iteratedDeriv k (fun x => x * deriv (fun y => Real.log (u y).re) x) t)) := by
  have htC : (t : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using ht
  have hAt : 0 < (A (t : ℂ)).re := hu t ht ▸ hupos t
  let ε := (A (t : ℂ)).re / 2
  have hε : 0 < ε := half_pos hAt
  obtain ⟨S, hS, hevent⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hlim ε hε _ htC
  rw [isOpen_rightHalfPlane.nhdsWithin_eq htC] at hS
  have hAre : ∀ᶠ z in 𝓝 (t : ℂ), ε < (A z).re :=
    (Complex.continuous_re.continuousAt.comp (hA _ htC).continuousAt).eventually
      (lt_mem_nhds (half_lt_self hAt))
  have hneighborhood : S ∩ ({z : ℂ | ε < (A z).re} ∩ rightHalfPlane) ∈ 𝓝 (t : ℂ) :=
    inter_mem hS (inter_mem hAre (isOpen_rightHalfPlane.mem_nhds htC))
  obtain ⟨V, hVsub, hVo, htV⟩ := mem_nhds_iff.mp hneighborhood
  have hVright : V ⊆ rightHalfPlane := fun _ hz => (hVsub hz).2.2
  have hAV : AnalyticOnNhd ℂ A V := hA.mono hVright
  have hFV (n : ℕ) : AnalyticOnNhd ℂ (F n) V := (hF n).mono hVright
  have hAne : ∀ z ∈ V, A z ≠ 0 := by
    intro z hz hzero
    have hp := (hVsub hz).2.1
    simp [hzero, not_lt_of_ge hε.le] at hp
  have hFne : ∀ᶠ n in atTop, ∀ z ∈ V, F n z ≠ 0 := by
    filter_upwards [hevent] with n hn z hz hz₀
    have hsmall := hn z (hVsub hz).1
    rw [hz₀, dist_zero_right] at hsmall
    exact (not_lt_of_ge ((hVsub hz).2.1.le.trans (Complex.re_le_norm _))) hsmall
  have hlimD := (tendstoLocallyUniformlyOn_iteratedDeriv_rightHalfPlane hF hlim 1).mono hVright
  have hlimD' : TendstoLocallyUniformlyOn (fun n => deriv (F n)) (deriv A) atTop V := by
    simpa only [iteratedDeriv_one] using hlimD
  have hid : TendstoLocallyUniformlyOn (fun _ : ℕ => (id : ℂ → ℂ)) id atTop V := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro δ hδ z _
    exact ⟨V, self_mem_nhdsWithin, Eventually.of_forall fun _ u _ => by simpa using hδ⟩
  have hnum := hid.mul₀ hlimD' continuous_id.continuousOn hAV.deriv.continuousOn
  have hquot : TendstoLocallyUniformlyOn (fun n => complexLogDerivative (F n))
      (complexLogDerivative A) atTop V := by
    change TendstoLocallyUniformlyOn (fun n z => z * deriv (F n) z / F n z)
      (fun z => z * deriv A z / A z) atTop V
    simpa only [Pi.mul_def, Pi.div_def, id_eq] using
      hnum.div₀ (hlim.mono hVright) (continuous_id.continuousOn.mul hAV.deriv.continuousOn)
        hAV.continuousOn hAne
  have hqA := analyticOnNhd_complexLogDerivative hAV hAne
  have hqF := hFne.mono fun n hn => analyticOnNhd_complexLogDerivative (hFV n) hn
  have hlimk := (iteratedDeriv_tendsto_of_locallyUniform hVo hqF hquot k).tendsto_at htV
  have hlimkRe := Complex.continuous_re.continuousAt.tendsto.comp hlimk
  have hReal {B : ℂ → ℂ} {W : ℝ → ℂ} (hB : AnalyticOnNhd ℂ B rightHalfPlane)
      (hBW : ∀ x : ℝ, 0 < x → B (x : ℂ) = W x)
      (hWim : ∀ x, (W x).im = 0) (hWpos : ∀ x, 0 < (W x).re) :
      iteratedDeriv k (fun x : ℝ => (complexLogDerivative B (x : ℂ)).re) t =
        iteratedDeriv k (fun x => x * deriv (fun y => Real.log (W y).re) x) t := by
    apply Filter.EventuallyEq.iteratedDeriv_eq k
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have hnear : ∀ᶠ u : ℝ in 𝓝 x, 0 < u := Ioi_mem_nhds (show 0 < x from hx)
    exact complexLogDerivative_eq_real (hB _ (by simpa [rightHalfPlane] using hx))
      (hnear.mono fun y hy => hBW y hy) hWim (hWpos x)
  rw [← hReal hA hu huIm hupos, iteratedDeriv_re_ofReal hVo hqA k htV]
  exact hlimkRe.congr' (hqF.mono fun n hn =>
    (iteratedDeriv_re_ofReal hVo hn k htV).symm.trans (hReal (hF n) (hU n) (hUIm n) (hUpos n)))

theorem tau_even (s : ℝ) (hs : -(1 / 2 : ℝ) < s) : Function.Even (tau s hs) :=
  even_scaledLogDerivative (phi_even s hs)

theorem finiteTau_even (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ) :
    Function.Even (finiteTau (n + 1) s) :=
  even_scaledLogDerivative (finitePhi_even s hs n)

private theorem iteratedDeriv_of_even {g : ℝ → ℝ} (hg : Function.Even g) (k : ℕ) (t : ℝ) :
    iteratedDeriv k g t = (-1 : ℝ) ^ k * iteratedDeriv k g (-t) := by
  simpa only [funext hg, smul_eq_mul] using iteratedDeriv_comp_neg k g t

/-- Real analyticity in the proof of Theorem 1.2, by a local complex
logarithm on the positive axis and evenness on the negative axis. -/
theorem analyticAt_tau_of_ne_zero (hfinite : FiniteIntegralRepresentation)
    (s : ℝ) (hs : -(1 / 2 : ℝ) < s) {t : ℝ} (ht : t ≠ 0) : AnalyticAt ℝ (tau s hs) t := by
  have h24 := proposition2_4_of_finiteIntegral hfinite
  have hpos := (finitePhi_phi_re_pos hfinite h24 s hs).2
  obtain ⟨A, hA, _, hr, _⟩ := h24 s hs
  have hPositive {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ (tau s hs) x :=
    analyticAt_realTau_of_extension hA (fun y hy => (hr y hy.le).1) (phi_im_eq_zero s hs) hpos hx
  rcases lt_or_gt_of_ne ht with ht | ht
  · have hneg : AnalyticAt ℝ (fun x : ℝ => -x) t := analyticAt_id.neg
    have hanal := (hPositive (neg_pos.mpr ht)).comp hneg
    change AnalyticAt ℝ (fun x => tau s hs (-x)) t at hanal
    rwa [funext (tau_even s hs)] at hanal
  · exact hPositive ht

/-- Convergence of every derivative of the finite scaled logarithmic
derivative at every nonzero real point, as used between (56) and (57). -/
theorem tendsto_iteratedDeriv_finiteTau_of_ne_zero (hfinite : FiniteIntegralRepresentation)
    (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n => iteratedDeriv k (finiteTau (n + 1) s) t) atTop
      (𝓝 (iteratedDeriv k (tau s hs) t)) := by
  let F (n : ℕ) := laguerrePhi (n + 1) s
  let U (n : ℕ) := JointMoments.normalizedTraceCharacteristic (n + 1) s
  have hF (n : ℕ) : AnalyticOnNhd ℂ (F n) rightHalfPlane :=
    analyticOnNhd_laguerrePhi (Nat.succ_pos n) hs
  have hU (n : ℕ) (x : ℝ) (hx : 0 < x) : F n (x : ℂ) = U n x :=
    (hfinite (n + 1) s x (Nat.succ_pos n) hs hx.le).symm
  have hreal (x : ℝ) (hx : 0 < x) : Tendsto (fun n => F n (x : ℂ)) atTop (𝓝 (phi s hs x)) :=
    (tendsto_finitePhi s hs x).congr (fun n => (hU n x hx).symm)
  obtain ⟨A, hA, hAr, hl⟩ := rightHalfPlane_normalFamily hF
    (laguerrePhi_compact_bound hfinite s hs) hreal
  have ⟨hUpos, hpos⟩ := finitePhi_phi_re_pos hfinite (proposition2_4_of_finiteIntegral hfinite) s hs
  have hPositive {x : ℝ} (hx : 0 < x) :
      Tendsto (fun n => iteratedDeriv k (finiteTau (n + 1) s) x) atTop
        (𝓝 (iteratedDeriv k (tau s hs) x)) :=
    tendsto_iteratedDeriv_realTau_positive hF hA hl hU hAr
      (finitePhi_im_eq_zero s hs) (phi_im_eq_zero s hs) hUpos hpos k hx
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [iteratedDeriv_of_even (tau_even s hs) k t]
    exact ((hPositive (neg_pos.mpr ht)).const_mul ((-1 : ℝ) ^ k)).congr
      (fun n => (iteratedDeriv_of_even (finiteTau_even s hs n) k t).symm)
  · exact hPositive ht

end

end DistinguishedPainleve
