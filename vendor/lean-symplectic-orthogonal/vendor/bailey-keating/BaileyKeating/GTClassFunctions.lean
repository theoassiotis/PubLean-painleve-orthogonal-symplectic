import BaileyKeating.GTSpectralValues

/-!
# Continuous spectral GT class functions on the actual compact group

The choice of torus description is proved immaterial. These are actual GT
spectral functions; a general representation-trace identification is separate.
-/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix BaileyKeating.TypeC MeasureTheory
open scoped Matrix.Norms.Elementwise

local instance (N : ℕ) : NormedSpace ℂ (symmetricMatrices N) :=
  Submodule.normedSpace (symmetricMatrices N)
local instance (N : ℕ) : NormedSpace ℂ (primitiveAlternatingMatrices N) :=
  Submodule.normedSpace (primitiveAlternatingMatrices N)

def spEigenphases {N : ℕ} (g : Sp N) : Fin N → Circle :=
  Classical.choose (exists_sp_eq_conjugate_torus N g)

theorem spEigenphases_spec {N : ℕ} (g : Sp N) :
    ∃ h : Sp N, g = h * spTorus (spEigenphases g) * h⁻¹ :=
  Classical.choose_spec (exists_sp_eq_conjugate_torus N g)

/-- The literal GT value at any torus description of the actual matrix. -/
def spGTClassFunction {m N : ℕ} (lam : RectanglePartition m N) (g : Sp m) : ℂ :=
  gtSymplecticSchur lam (fun i => Circle.toUnits (spEigenphases g i))

theorem spGTClassFunction_eq_of_conjugate_torus {m N : ℕ} (lam : RectanglePartition m N)
    (g : Sp m) (z : Fin m → Circle) (h : Sp m) (hg : g = h * spTorus z * h⁻¹) :
    spGTClassFunction lam g = gtSymplecticSchur lam (fun i => Circle.toUnits (z i)) := by
  obtain ⟨k, hk⟩ := spEigenphases_spec g
  exact gt_value_eq_of_conjugate_tori lam (spEigenphases g) z k h (hk.symm.trans hg)

theorem spGTClassFunction_conjugate_torus {m N : ℕ} (lam : RectanglePartition m N)
    (h : Sp m) (z : Fin m → Circle) :
    spGTClassFunction lam (h * spTorus z * h⁻¹) =
      gtSymplecticSchur lam (fun i => Circle.toUnits (z i)) :=
  spGTClassFunction_eq_of_conjugate_torus lam _ z h rfl

@[simp] theorem spGTClassFunction_torus {m N : ℕ} (lam : RectanglePartition m N)
    (z : Fin m → Circle) :
    spGTClassFunction lam (spTorus z) = gtSymplecticSchur lam (fun i => Circle.toUnits (z i)) :=
  spGTClassFunction_eq_of_conjugate_torus lam _ z 1 (by simp)

theorem spGTClassFunction_conjugate {m N : ℕ} (lam : RectanglePartition m N)
    (a g : Sp m) : spGTClassFunction lam (a * g * a⁻¹) = spGTClassFunction lam g := by
  obtain ⟨z, h, rfl⟩ := exists_sp_eq_conjugate_torus m g
  have he : a * (h * spTorus z * h⁻¹) * a⁻¹ = (a * h) * spTorus z * (a * h)⁻¹ := by
    group
  rw [he, spGTClassFunction_conjugate_torus, spGTClassFunction_conjugate_torus]

def spTorusConjugation (N : ℕ) : Sp N × (Fin N → Circle) → Sp N :=
  fun p => p.1 * spTorus p.2 * p.1⁻¹

theorem spTorusConjugation_surjective (N : ℕ) : Function.Surjective (spTorusConjugation N) := by
  intro g
  obtain ⟨z, h, hg⟩ := exists_sp_eq_conjugate_torus N g
  exact ⟨(h, z), hg.symm⟩

theorem continuous_spTorusConjugation (N : ℕ) : Continuous (spTorusConjugation N) :=
  (continuous_fst.mul ((continuous_spTorus N).comp continuous_snd)).mul continuous_fst.inv

theorem spTorusConjugation_isQuotientMap (N : ℕ) :
    Topology.IsQuotientMap (spTorusConjugation N) :=
  Topology.IsQuotientMap.of_surjective_continuous (spTorusConjugation_surjective N)
    (continuous_spTorusConjugation N)

theorem continuous_circleToUnits : Continuous Circle.toUnits := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val
  · change Continuous (fun z : Circle => (z : ℂ)⁻¹)
    exact continuous_subtype_val.inv₀ (fun z => Circle.coe_ne_zero z)

/-- Continuity does not require a continuous choice of ordered eigenphases. -/
theorem continuous_spGTClassFunction {m N : ℕ} (lam : RectanglePartition m N) :
    Continuous (spGTClassFunction lam) := by
  apply (spTorusConjugation_isQuotientMap m).continuous_iff.mpr
  have he : spGTClassFunction lam ∘ spTorusConjugation m =
      fun p : Sp m × (Fin m → Circle) =>
        gtSymplecticSchur lam (fun i => Circle.toUnits (p.2 i)) := by
    funext p
    exact spGTClassFunction_conjugate_torus lam p.1 p.2
  rw [he]
  apply (continuous_gtSymplecticSchur lam).comp
  exact continuous_pi (fun i => continuous_circleToUnits.comp ((continuous_apply i).comp continuous_snd))

theorem spGTClassFunction_integrable {m N : ℕ} (lam : RectanglePartition m N) :
    Integrable (spGTClassFunction lam) (spHaar m) :=
  (continuous_spGTClassFunction lam).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem spGTClassFunction_zeroSignature (m N : ℕ) (g : Sp m) :
    spGTClassFunction (zeroSignature m N) g = 1 :=
  gtSymplecticSchur_zeroSignature _ _ _

theorem spGTClassFunction_firstFundamental (m : ℕ) (g : Sp (m + 1)) :
    spGTClassFunction (firstFundamentalSignature m) g =
      (standardSpRepresentation (m + 1)).character g := by
  obtain ⟨z, h, rfl⟩ := exists_sp_eq_conjugate_torus (m + 1) g
  rw [spGTClassFunction_conjugate_torus]
  exact (standardSp_character_conjugate_torus m h z).symm

theorem spGTClassFunction_rowTwo (m : ℕ) (g : Sp (m + 1)) :
    spGTClassFunction (rowTwoSignature m) g =
      (symmetricSquareRepresentation (m + 1)).character g := by
  obtain ⟨z, h, rfl⟩ := exists_sp_eq_conjugate_torus (m + 1) g
  rw [spGTClassFunction_conjugate_torus]
  exact (symmetricSquare_character_conjugate_torus m h z).symm

theorem spGTClassFunction_columnTwo (m : ℕ) (g : Sp (m + 2)) :
    spGTClassFunction (columnTwoSignature m) g =
      (primitiveExteriorSquareRepresentation (m + 2)).character g := by
  obtain ⟨z, h, rfl⟩ := exists_sp_eq_conjugate_torus (m + 2) g
  rw [spGTClassFunction_conjugate_torus]
  exact (primitiveExteriorSquare_character_conjugate_torus m h z).symm

end BaileyKeating.Analytic
