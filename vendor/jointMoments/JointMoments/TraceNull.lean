module

public import JointMoments.PaperFinite
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity

/-! Nullity of the trace-zero hyperplane and its transports in the finite
Hua–Pickrell and Cayley–Weyl formulas. Source: arXiv:2005.13961v2, §3,
Proposition 1.4 and the Cayley/Weyl transport in §2. -/

public section
noncomputable section

open MeasureTheory
open CauchyMoments
open scoped BigOperators ENNReal

namespace JointMoments

theorem measurableSet_traceSum_zero (N : ℕ) :
    MeasurableSet {x : Row N | traceSum x = 0} := by
  exact measurableSet_eq_fun (by unfold traceSum; fun_prop) measurable_const

/-- The zero set of the coordinate sum is a Lebesgue-null hyperplane. -/
theorem volume_traceSum_zero_eq_zero {N : ℕ} (hN : 0 < N) :
    (volume : Measure (Row N)) {x | traceSum x = 0} = 0 := by
  cases N with
  | zero => omega
  | succ n =>
      let e : Row (n + 1) ≃ᵐ (ℝ × Row n) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      let T : Set (ℝ × Row n) := {z | z.1 + traceSum z.2 = 0}
      let T' : Set (Row n × ℝ) := {z | z.2 + traceSum z.1 = 0}
      have htrace : Continuous (traceSum (N := n)) := by
        unfold traceSum
        fun_prop
      have hT : MeasurableSet T := by
        dsimp [T]
        exact measurableSet_eq_fun (measurable_fst.add
          (htrace.measurable.comp measurable_snd))
          measurable_const
      have hsection (y : Row n) : (volume : Measure ℝ) {t | t + traceSum y = 0} = 0 := by
        have hs : {t : ℝ | t + traceSum y = 0} = {-traceSum y} := by
          ext t
          simp [eq_neg_iff_add_eq_zero]
        rw [hs, Real.volume_singleton]
      have hT' : MeasurableSet T' := by
        dsimp [T']
        exact measurableSet_eq_fun ((measurable_snd.add
          (htrace.measurable.comp measurable_fst))) measurable_const
      have hprod' : (volume.prod volume) T' = 0 := by
        apply MeasureTheory.Measure.measure_prod_null_of_ae_null hT'
        filter_upwards [] with y
        simpa [T'] using hsection y
      have hswap := MeasureTheory.Measure.measurePreserving_swap
        (μ := (volume : Measure (Row n))) (ν := (volume : Measure ℝ))
      have hswapSet : Prod.swap ⁻¹' T = T' := by
        ext z
        rfl
      have hprod : (volume.prod volume) T = 0 := by
        calc
          (volume.prod volume) T = (volume.prod volume) (Prod.swap ⁻¹' T) :=
            (hswap.measure_preimage hT.nullMeasurableSet).symm
          _ = (volume.prod volume) T' := by rw [hswapSet]
          _ = 0 := hprod'
      have hpres0 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hpres : MeasurePreserving e volume (volume.prod volume) := by
        simpa only [e, Measure.volume_eq_prod] using hpres0
      have hpre : e ⁻¹' T = {x : Row (n + 1) | traceSum x = 0} := by
        ext x
        simp [T, e, traceSum, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv, Fin.sum_univ_succ, Fin.tail]
      rw [← hpre]
      rw [hpres.measure_preimage hT.nullMeasurableSet]
      exact hprod

/-- The ordered Hua–Pickrell law assigns no mass to trace zero, since it has
an absolutely continuous density over restricted Lebesgue measure. -/
theorem huaPickrell_measure_traceSum_zero_eq_zero (N : ℕ) (s : ℝ) (hN : 0 < N) :
    huaPickrell N s {x | traceSum x = 0} = 0 := by
  rw [huaPickrell]
  apply withDensity_absolutelyContinuous
  have hvol : (volume : Measure (Row N)) {x | traceSum x = 0} = 0 :=
    volume_traceSum_zero_eq_zero hN
  have hrestrict : ((volume : Measure (Row N)).restrict (descendingChamber N))
      {x | traceSum x = 0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_traceSum_zero N)]
    exact measure_mono_null Set.inter_subset_left hvol
  exact hrestrict

end JointMoments
end
