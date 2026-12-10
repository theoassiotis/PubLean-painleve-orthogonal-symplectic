import BaileyKeating.CompactSpecialOrthogonal
import BaileyKeating.SymplecticMoments

/-! # Actual orthogonal Haar moments and the angular Fubini identity

The angular variable and its probability normalization are shared with
the checked symplectic construction. The outer measure is the actual
probability Haar measure on real SO(2N).
-/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Analytic
open MeasureTheory
open scoped Real ComplexConjugate

def charDetSO {N : ℕ} (g : SO N) (z : ℂ) : ℂ := (1-z • soComplexMatrix g).det

def characteristicSO {N : ℕ} (g : SO N) (θ : Angle) : ℂ := charDetSO g (conj (phase θ))

@[fun_prop] theorem continuous_charDetSO (N : ℕ) :
    Continuous (fun p : SO N × ℂ => charDetSO p.1 p.2) :=
  (continuous_const.sub (continuous_snd.smul ((continuous_soComplexMatrix N).comp continuous_fst))).matrix_det

@[fun_prop] theorem continuous_characteristicSO (N : ℕ) :
    Continuous (fun p : SO N × Angle => characteristicSO p.1 p.2) :=
  (continuous_charDetSO N).comp (continuous_fst.prodMk (continuous_phase.comp continuous_snd).star)

def angularIntegrandSO {N : ℕ} (β : ℕ) (g : SO N) (θ : Angle) : ℝ :=
  ‖characteristicSO g θ‖^(2*β)

@[fun_prop] theorem continuous_angularIntegrandSO (N β : ℕ) :
    Continuous (fun p : SO N × Angle => angularIntegrandSO β p.1 p.2) :=
  (continuous_characteristicSO N).norm.pow _

theorem angularIntegrandSO_integrable {N : ℕ} (β : ℕ) (g : SO N) :
    Integrable (angularIntegrandSO β g) angleHaar :=
  ((continuous_angularIntegrandSO N β).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def angularMomentSO {N : ℕ} (β : ℕ) (g : SO N) : ℝ :=
  ∫ θ, angularIntegrandSO β g θ ∂angleHaar

@[fun_prop] theorem continuous_angularMomentSO (N β : ℕ) : Continuous (angularMomentSO β : SO N → ℝ) := by
  have hc := continuous_parametric_integral_of_continuous (μ := angleHaar)
    (f := fun g : SO N => angularIntegrandSO β g) (continuous_angularIntegrandSO N β) isCompact_univ
  change Continuous (fun g : SO N => ∫ θ, angularIntegrandSO β g θ ∂angleHaar)
  simpa only [Measure.restrict_univ] using hc

theorem angularMomentSO_nonneg {N : ℕ} (β : ℕ) (g : SO N) : 0 ≤ angularMomentSO β g :=
  integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)

/-- The orthogonal instance of equation (2), with the original integral. -/
def momentSO (N k β : ℕ) : ℝ := ∫ g : SO N, angularMomentSO β g^k ∂soHaar N

theorem momentSO_integrable (N k β : ℕ) :
    Integrable (fun g : SO N => angularMomentSO β g^k) (soHaar N) :=
  ((continuous_angularMomentSO N β).pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem momentSO_nonneg (N k β : ℕ) : 0 ≤ momentSO N k β :=
  integral_nonneg (fun g => pow_nonneg (angularMomentSO_nonneg β g) k)

@[simp] theorem momentSO_zero_order (N β : ℕ) : momentSO N 0 β=1 := by simp [momentSO]

@[simp] theorem momentSO_zero_exponent (N k : ℕ) : momentSO N k 0=1 := by
  simp [momentSO,angularMomentSO,angularIntegrandSO]

@[simp] theorem momentSO_zero_rank (k β : ℕ) : momentSO 0 k β=1 := by
  letI : IsEmpty (SOIndex 0) := by change IsEmpty (Fin 0); infer_instance
  have hc (g : SO 0) (z : ℂ) : charDetSO g z=1 := Matrix.det_isEmpty
  simp only [momentSO,angularMomentSO,angularIntegrandSO,characteristicSO,hc,norm_one,
    one_pow,integral_const,smul_eq_mul,probReal_univ,mul_one,one_mul]

def jointIntegrandSO {N k : ℕ} (β : ℕ) (g : SO N) (θ : Fin k → Angle) : ℝ :=
  ∏ i, angularIntegrandSO (N := N) β g (θ i)

theorem continuous_jointIntegrandSO (N k β : ℕ) :
    Continuous (fun p : SO N × (Fin k → Angle) => jointIntegrandSO (N := N) β p.1 p.2) := by
  have hc (i : Fin k) : Continuous (fun p : SO N × (Fin k → Angle) => (p.1,p.2 i)) :=
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  change Continuous (fun p : SO N × (Fin k → Angle) => ∏ i : Fin k, angularIntegrandSO (N := N) β p.1 (p.2 i))
  exact continuous_finset_prod (f := fun (i : Fin k) (p : SO N × (Fin k → Angle)) =>
    angularIntegrandSO (N := N) β p.1 (p.2 i)) Finset.univ (fun i _ => by
      simpa only [Function.comp_def] using (continuous_angularIntegrandSO N β).comp (hc i))

theorem angularMomentSO_pow {N : ℕ} (k β : ℕ) (g : SO N) :
    angularMomentSO β g^k=∫ θ : Fin k → Angle, jointIntegrandSO β g θ ∂torusHaar k := by
  simpa only [angularMomentSO,jointIntegrandSO,torusHaar,Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin k) (μ := angleHaar) (angularIntegrandSO β g)).symm

theorem momentSO_fubini (N k β : ℕ) :
    momentSO N k β=∫ θ : Fin k → Angle,
      ∫ g : SO N, jointIntegrandSO β g θ ∂soHaar N ∂torusHaar k := by
  unfold momentSO
  simp_rw [angularMomentSO_pow k β]
  apply integral_integral_swap
  exact (continuous_jointIntegrandSO N k β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem characteristicSO_coe {N : ℕ} (g : SO N) (t : ℝ) :
    characteristicSO g (t : Angle)=(1-Complex.exp (-Complex.I*t) • soComplexMatrix g).det := by
  unfold characteristicSO charDetSO
  rw [phase_coe,← Complex.exp_conj]
  congr 3
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]

theorem angularMomentSO_eq_interval {N : ℕ} (β : ℕ) (g : SO N) :
    angularMomentSO β g=(2*π)⁻¹ * ∫ t in (0 : ℝ)..2*π,
      ‖(1-Complex.exp (-Complex.I*t) • soComplexMatrix g).det‖^(2*β) := by
  rw [angularMomentSO,angle_integral_eq_interval]
  simp only [angularIntegrandSO,characteristicSO_coe]

theorem momentSO_eq_interval (N k β : ℕ) :
    momentSO N k β=∫ g : SO N, ((2*π)⁻¹ * ∫ t in (0 : ℝ)..2*π,
      ‖(1-Complex.exp (-Complex.I*t) • soComplexMatrix g).det‖^(2*β))^k ∂soHaar N := by
  simp only [momentSO,angularMomentSO_eq_interval]

end BaileyKeating.Analytic
