module

public import SineBetaBKT.BrownianPrefixShift
public import SineBetaBKT.PhaseHorizonUniqueness

/-! An actual canonical finite-source phase family for every real drift
parameter, and its exact terminal Cameron–Martin covariance. This construction
does not claim a simultaneous smooth parameter version or variation moments. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift

namespace SineBetaBKT.CanonicalPhaseFamily

variable (ν : Measure ContinuousPairPath) [IsProbabilityMeasure ν]
variable (hB : IsBrownianReal continuousFirstDriver ν)
variable (hC : IsBrownianReal continuousSecondDriver ν)
variable (hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) ν)

/-- A family of actual canonical SDE solutions. All fields are supplied by the
proved Picard existence theorem in `canonicalFamily` below. -/
structure Family (a x theta : ℝ) where
  trajectory : ℝ → ℝ≥0 → ContinuousPairPath → State
  adapted : ∀ ell, StronglyAdapted continuousPathFiltration (trajectory ell)
  continuous : ∀ ell, ∀ᵐ w ∂ν, Continuous (fun t => trajectory ell t w)
  memLp : ∀ ell t, MemLp (trajectory ell t) 2 ν
  initial : ∀ ell, trajectory ell 0 =ᵐ[ν] fun _ => SineBetaPhaseFinite.initial theta
  equation : ∀ ell, ∀ᵐ w ∂ν, ∀ T i,
    trajectory ell T w i - trajectory ell 0 w i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (trajectory ell r.toNNReal w) i) =
      ∑ u, phaseIto continuousDrivers (continuousDrivers_isBrownian ν hB hC)
        continuousPathFiltration continuousDrivers_stronglyAdapted
        (continuousDrivers_increment_indep_past ν hB.toIsPreBrownianReal
          hC.toIsPreBrownianReal hBC) (trajectory ell) (adapted ell) (continuous ell) i u T w

/-- Choice of one actual adapted continuous phase solution for each real
parameter on the fixed continuous canonical path space and its fixed law. -/
def canonicalFamily (a x theta : ℝ) : Family ν hB hC hBC a x theta := by
  have hex (ell : ℝ) := exists_augmented_phase a x ell theta continuousDrivers
    (continuousDrivers_isBrownian ν hB hC) continuousPathFiltration
    continuousDrivers_stronglyAdapted
    (continuousDrivers_increment_indep_past ν hB.toIsPreBrownianReal
      hC.toIsPreBrownianReal hBC)
  choose X hXa hXc hrest using hex
  exact ⟨X, hXa, hXc, fun ell => (hrest ell).1, fun ell => (hrest ell).2.1,
    fun ell => (hrest ell).2.2.2⟩

variable {ν hB hC hBC}
variable {a x theta : ℝ} (fam : Family ν hB hC hBC a x theta)

/-- Terminal real phase at source time zero (elapsed time one). -/
def terminal (ell : ℝ) (w : ContinuousPairPath) : ℝ := fam.trajectory ell 1 w 0

lemma measurable_terminal (ell : ℝ) : Measurable (terminal fam ell) :=
  (((continuous_apply (0 : Fin 2)).comp_stronglyMeasurable
    (fam.adapted ell 1)).mono (continuousPathFiltration.le 1)).measurable

lemma memLp_terminal (ell : ℝ) : MemLp (terminal fam ell) 2 ν :=
  (fam.memLp ell 1).eval 0

/-- The chosen family obeys the actual source equation, with deterministic
clock and the exact exponential forcing on the last unit interval. -/
theorem source_equation (ell : ℝ) :
    (∀ᵐ w ∂ν, ∀ T : ℝ≥0, T ≤ 1 → fam.trajectory ell T w 1 = (T : ℝ)) ∧
    (∀ᵐ w ∂ν, ∀ T : ℝ≥0, T ≤ 1 →
      fam.trajectory ell T w 0 - theta -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          (a*x/2 * Real.exp (a*(r-1)/2) -
            a * Real.sin (fam.trajectory ell r.toNNReal w 0) +
            ell * (Real.cos (fam.trajectory ell r.toNNReal w 0) - 1))) =
        phaseIto continuousDrivers (continuousDrivers_isBrownian ν hB hC)
          continuousPathFiltration continuousDrivers_stronglyAdapted
          (continuousDrivers_increment_indep_past ν hB.toIsPreBrownianReal
            hC.toIsPreBrownianReal hBC) (fam.trajectory ell) (fam.adapted ell)
          (fam.continuous ell) 0 0 T w +
        phaseIto continuousDrivers (continuousDrivers_isBrownian ν hB hC)
          continuousPathFiltration continuousDrivers_stronglyAdapted
          (continuousDrivers_increment_indep_past ν hB.toIsPreBrownianReal
            hC.toIsPreBrownianReal hBC) (fam.trajectory ell) (fam.adapted ell)
          (fam.continuous ell) 0 1 T w) := by
  exact finite_phase_unclamp a x ell theta continuousDrivers
    (continuousDrivers_isBrownian ν hB hC) continuousPathFiltration
    continuousDrivers_stronglyAdapted
    (continuousDrivers_increment_indep_past ν hB.toIsPreBrownianReal
      hC.toIsPreBrownianReal hBC) (fam.trajectory ell) (fam.adapted ell)
    (fam.continuous ell) (fam.initial ell)
    ((fam.equation ell).mono fun _ h t _ i => h t i)

/-- Pathwise covariance for each pair of real parameters, on one event for all
elapsed times in the finite source interval. -/
theorem trajectory_covariance (ell eta : ℝ) :
    ∀ᵐ w ∂ν, ∀ t : ℝ≥0, t ≤ 1 →
      fam.trajectory ell t (continuousTau eta w) = fam.trajectory (ell + eta) t w := by
  have hs0 : ∀ᵐ w ∂ν, ∀ t : ℝ≥0, t ≤ 1 →
      continuousDrivers 0 t (continuousTau eta w) = continuousDrivers 0 t w + eta*(t : ℝ) :=
    Eventually.of_forall fun w t ht => continuousDrivers_tau eta 0 w t ht
  have hs1 : ∀ᵐ w ∂ν, ∀ t : ℝ≥0, t ≤ 1 →
      continuousDrivers 1 t (continuousTau eta w) = continuousDrivers 1 t w :=
    Eventually.of_forall fun w t _ => by
      simpa [continuousDrivers] using continuousSecondDriver_tau eta w t
  exact finite_phase_direction_shift_eq a x ell eta theta continuousDrivers
    (continuousDrivers_isBrownian ν hB hC) continuousPathFiltration
    continuousDrivers_stronglyAdapted
    (continuousDrivers_increment_indep_past ν hB.toIsPreBrownianReal
      hC.toIsPreBrownianReal hBC) (continuousTau eta)
    (quasiMeasurePreserving_continuousTau ν hB.toIsPreBrownianReal hBC eta) hs0 hs1
    (fam.trajectory ell) (fam.adapted ell) (fam.continuous ell) (fam.initial ell)
    ((fam.equation ell).mono fun _ h t _ i => h t i)
    (stronglyAdapted_comp_continuousTau _ (fam.adapted ell) eta)
    (fam.trajectory (ell + eta)) (fam.adapted (ell + eta)) (fam.continuous (ell + eta))
    (fam.initial (ell + eta)) ((fam.equation (ell + eta)).mono fun _ h t _ i => h t i)

/-- The terminal parameter shift is the actual same-space capped path shift. -/
theorem terminal_covariance (ell eta : ℝ) :
    (fun w => terminal fam ell (continuousTau eta w)) =ᵐ[ν] terminal fam (ell + eta) :=
  (trajectory_covariance fam ell eta).mono fun _ h => congrFun (h 1 le_rfl) 0

/-- The Gaussian variable in the endpoint tilt is the first driver's time-one endpoint. -/
def endpoint (w : ContinuousPairPath) : ℝ := continuousFirstDriver 1 w

omit [IsProbabilityMeasure ν] in
lemma endpoint_hasLaw (hb : IsBrownianReal continuousFirstDriver ν) :
    HasLaw endpoint (gaussianReal 0 1) ν := by
  change HasLaw (continuousFirstDriver 1) (gaussianReal 0 1) ν
  exact hb.hasLaw_eval 1

omit [IsProbabilityMeasure ν] in
/-- Exact shifted law for arbitrary measurable canonical-flow functionals. -/
theorem map_tau_eq_tilt (hb : IsBrownianReal continuousFirstDriver ν)
    (hi : IndepFun (fun w t => continuousFirstDriver t w)
      (fun w t => continuousSecondDriver t w) ν) (eta : ℝ) :
    ν.map (continuousTau eta) = ν.withDensity
      (fun w => ENNReal.ofReal (gaussianTilt eta (endpoint w))) :=
  map_continuousTau_eq_tilt ν hb.toIsPreBrownianReal hi eta

omit [IsProbabilityMeasure ν] in
/-- Cross-driver increment independence on the constructed canonical model. -/
lemma drivers_cross_increment_indep
    (hi : IndepFun (fun w t => continuousFirstDriver t w)
      (fun w t => continuousSecondDriver t w) ν)
    (i j : Fin 2) (hij : i ≠ j) (s t : ℝ≥0) (_hst : s ≤ t) :
    IndepFun (fun w => continuousDrivers i t w - continuousDrivers i s w)
      (fun w => continuousDrivers j t w - continuousDrivers j s w) ν := by
  have h := MatrixBougerol.JointBrownianFiltration.indepFun_increments hi s t
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simpa [continuousDrivers] using h
  · simpa [continuousDrivers] using h.symm
  · exact (hij rfl).elim

/-- Joint pair increments are independent of the canonical past filtration. -/
lemma drivers_joint_increment_indep
    (hb : IsPreBrownianReal continuousFirstDriver ν)
    (hc : IsPreBrownianReal continuousSecondDriver ν)
    (hi : IndepFun (fun w t => continuousFirstDriver t w)
      (fun w t => continuousSecondDriver t w) ν)
    (i j : Fin 2) (hij : i ≠ j) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun w =>
      (continuousDrivers i t w - continuousDrivers i s w,
        continuousDrivers j t w - continuousDrivers j s w)) inferInstance)
      (continuousPathFiltration s) ν := by
  have h := MatrixBougerol.JointBrownianFiltration.indepFun_increment_past hb hc hi hst
  have hF : continuousPathFiltration s =
      MeasurableSpace.comap (continuousPrefixEval s) inferInstance :=
    Filtration.natural_eq_comap continuousPairCoordinate
      (fun r => (measurable_continuousPairCoordinate r).stronglyMeasurable) s
  rw [hF]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · norm_num only [continuousDrivers, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    change IndepFun (fun w =>
      (continuousFirstDriver t w - continuousFirstDriver s w,
        continuousSecondDriver t w - continuousSecondDriver s w)) (continuousPrefixEval s) ν
    exact h
  · norm_num only [continuousDrivers, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    change IndepFun (fun w =>
      (continuousSecondDriver t w - continuousSecondDriver s w,
        continuousFirstDriver t w - continuousFirstDriver s w)) (continuousPrefixEval s) ν
    exact h.comp measurable_swap measurable_id
  · exact (hij rfl).elim

end SineBetaBKT.CanonicalPhaseFamily
