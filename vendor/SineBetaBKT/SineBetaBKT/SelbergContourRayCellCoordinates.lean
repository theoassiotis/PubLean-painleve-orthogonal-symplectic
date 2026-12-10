module
public import SineBetaBKT.SelbergContourBoundsCells
public import SineBetaBKT.SelbergContourRayScaling
/-! Canonical all-endpoint rectangle cells and their split ray coordinates. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Selberg.Contour
open Corners

def cornerIndex (m k : ℕ) (hk : k ≤ 2*m) : Fin (2*m-k) ⊕ Fin k ≃ Fin (2*m) :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hk))

def cornerLeftIndex (m k : ℕ) (hk : k ≤ 2*m) (i : Fin (2*m-k)) : Fin (2*m) :=
  cornerIndex m k hk (Sum.inl i)

def cornerRightIndex (m k : ℕ) (hk : k ≤ 2*m) (j : Fin k) : Fin (2*m) :=
  cornerIndex m k hk (Sum.inr j)

@[simp] theorem cornerLeftIndex_val (m k : ℕ) (hk : k ≤ 2*m) (i : Fin (2*m-k)) :
    (cornerLeftIndex m k hk i).val = i.val := rfl
@[simp] theorem cornerRightIndex_val (m k : ℕ) (hk : k ≤ 2*m) (j : Fin k) :
    (cornerRightIndex m k hk j).val = 2*m-k+j.val := rfl

/-- First 2m-k labels are left vertical segments; the final k are right. -/
def canonicalCornerCell (m k : ℕ) (hk : k ≤ 2*m) (j : Fin (2*m)) : Fin 3 :=
  Sum.elim (fun _ => 0) (fun _ => 2) ((cornerIndex m k hk).symm j)

@[simp] theorem canonicalCornerCell_left (m k : ℕ) (hk : k ≤ 2*m) (i : Fin (2*m-k)) :
    canonicalCornerCell m k hk (cornerLeftIndex m k hk i) = 0 := by
  simp [canonicalCornerCell,cornerLeftIndex]
@[simp] theorem canonicalCornerCell_right (m k : ℕ) (hk : k ≤ 2*m) (j : Fin k) :
    canonicalCornerCell m k hk (cornerRightIndex m k hk j) = 2 := by
  simp [canonicalCornerCell,cornerRightIndex]

theorem canonicalCornerCell_zero_iff (m k : ℕ) (hk : k ≤ 2*m) (j : Fin (2*m)) :
    canonicalCornerCell m k hk j = 0 ↔ j.val < 2*m-k := by
  obtain ⟨s,rfl⟩ := (cornerIndex m k hk).surjective j
  cases s with
  | inl i => change canonicalCornerCell m k hk (cornerLeftIndex m k hk i) = 0 ↔ (cornerLeftIndex m k hk i).val < 2*m-k; simp
  | inr j => change canonicalCornerCell m k hk (cornerRightIndex m k hk j) = 0 ↔ (cornerRightIndex m k hk j).val < 2*m-k; simp

theorem canonicalCornerCell_two_iff (m k : ℕ) (hk : k ≤ 2*m) (j : Fin (2*m)) :
    canonicalCornerCell m k hk j = 2 ↔ 2*m-k ≤ j.val := by
  obtain ⟨s,rfl⟩ := (cornerIndex m k hk).surjective j
  cases s with
  | inl i => change canonicalCornerCell m k hk (cornerLeftIndex m k hk i) = 2 ↔ 2*m-k ≤ (cornerLeftIndex m k hk i).val; simp; omega
  | inr j => change canonicalCornerCell m k hk (cornerRightIndex m k hk j) = 2 ↔ 2*m-k ≤ (cornerRightIndex m k hk j).val; simp

/-- Split the canonical left and right coordinates without a permutation
Jacobian. The right coordinate reflection is applied separately below. -/
def splitCornerCoordinates (m k : ℕ) (hk : k ≤ 2*m) :
    EvenCoordinates m ≃ᵐ RayCoordinates (2*m-k) k :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (2*m) => ℝ) (cornerIndex m k hk)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2*m-k) ⊕ Fin k => ℝ))

@[simp] theorem splitCornerCoordinates_left (m k : ℕ) (hk : k ≤ 2*m) (u : EvenCoordinates m)
    (i : Fin (2*m-k)) : (splitCornerCoordinates m k hk u).1 i = u (cornerLeftIndex m k hk i) := rfl
@[simp] theorem splitCornerCoordinates_right (m k : ℕ) (hk : k ≤ 2*m) (u : EvenCoordinates m)
    (j : Fin k) : (splitCornerCoordinates m k hk u).2 j = u (cornerRightIndex m k hk j) := rfl

theorem splitCornerCoordinates_measurePreserving (m k : ℕ) (hk : k ≤ 2*m) :
    MeasurePreserving (splitCornerCoordinates m k hk) (productVolume m) (Rays.rayVolume (2*m-k) k) := by
  have h1 := measurePreserving_piCongrLeft (α := fun _ : Fin (2*m) => ℝ)
    (fun _ => (volume : Measure ℝ)) (cornerIndex m k hk)
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin (2*m-k) ⊕ Fin k => (volume : Measure ℝ))
  exact h2.comp (MeasurePreserving.symm _ h1)

/-- Reflection of only the right affine cell coordinates into heights. -/
def reflectRight (l k : ℕ) : RayCoordinates l k ≃ᵐ RayCoordinates l k :=
  (MeasurableEquiv.refl (Fin l → ℝ)).prodCongr (MeasurableEquiv.subLeft (1 : Fin k → ℝ))

@[simp] theorem reflectRight_left (l k : ℕ) (v : RayCoordinates l k) :
    (reflectRight l k v).1 = v.1 := rfl
@[simp] theorem reflectRight_right (l k : ℕ) (v : RayCoordinates l k) :
    (reflectRight l k v).2 = 1-v.2 := rfl

theorem reflectRight_measurePreserving (l k : ℕ) :
    MeasurePreserving (reflectRight l k) (Rays.rayVolume l k) (Rays.rayVolume l k) := by
  have h1 := MeasurePreserving.id (volume : Measure (Fin l → ℝ))
  have h2 := (volume : Measure (Fin k → ℝ)).measurePreserving_sub_left (1 : Fin k → ℝ)
  have h := h1.prod h2
  change MeasurePreserving (fun v : RayCoordinates l k => (v.1,1-v.2)) (volume.prod volume) (volume.prod volume) at h
  change MeasurePreserving (fun v : RayCoordinates l k => (v.1,1-v.2)) _ _
  simpa only [Rays.rayVolume,laguerreProductVolume,← volume_pi] using h

/-- A ray pair becomes unit affine cell coordinates after reflection on the
right cluster. -/
def rayToUnit (m k : ℕ) (hk : k ≤ 2*m) : RayCoordinates (2*m-k) k ≃ᵐ EvenCoordinates m :=
  (reflectRight (2*m-k) k).trans (splitCornerCoordinates m k hk).symm

@[simp] theorem rayToUnit_left (m k : ℕ) (hk : k ≤ 2*m) (v : RayCoordinates (2*m-k) k)
    (i : Fin (2*m-k)) : rayToUnit m k hk v (cornerLeftIndex m k hk i) = v.1 i := by
  change (splitCornerCoordinates m k hk).symm (reflectRight (2*m-k) k v) (cornerLeftIndex m k hk i) = _
  have h := splitCornerCoordinates_left m k hk ((splitCornerCoordinates m k hk).symm (reflectRight (2*m-k) k v)) i
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact h.symm
@[simp] theorem rayToUnit_right (m k : ℕ) (hk : k ≤ 2*m) (v : RayCoordinates (2*m-k) k)
    (j : Fin k) : rayToUnit m k hk v (cornerRightIndex m k hk j) = 1-v.2 j := by
  change (splitCornerCoordinates m k hk).symm (reflectRight (2*m-k) k v) (cornerRightIndex m k hk j) = _
  have h := splitCornerCoordinates_right m k hk ((splitCornerCoordinates m k hk).symm (reflectRight (2*m-k) k v)) j
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact h.symm

theorem rayToUnit_measurePreserving (m k : ℕ) (hk : k ≤ 2*m) :
    MeasurePreserving (rayToUnit m k hk) (Rays.rayVolume (2*m-k) k) (productVolume m) :=
  (MeasurePreserving.symm _ (splitCornerCoordinates_measurePreserving m k hk)).comp
    (reflectRight_measurePreserving (2*m-k) k)

theorem prod_cornerIndex (m k : ℕ) (hk : k ≤ 2*m) (f : Fin (2*m) → ℂ) :
    (∏ a, f a) = (∏ i, f (cornerLeftIndex m k hk i))*(∏ j, f (cornerRightIndex m k hk j)) := by
  rw [← (cornerIndex m k hk).prod_comp f,Fintype.prod_sum_type]
  rfl

theorem sum_cornerIndex (m k : ℕ) (hk : k ≤ 2*m) (f : Fin (2*m) → ℂ) :
    (∑ a, f a) = (∑ i, f (cornerLeftIndex m k hk i))+(∑ j, f (cornerRightIndex m k hk j)) := by
  rw [← (cornerIndex m k hk).sum_comp f,Fintype.sum_sum_type]
  rfl

@[simp] theorem leftIndex_lt_left (m k : ℕ) (hk : k ≤ 2*m) (i j : Fin (2*m-k)) :
    cornerLeftIndex m k hk i < cornerLeftIndex m k hk j ↔ i < j := Iff.rfl
@[simp] theorem rightIndex_lt_right (m k : ℕ) (hk : k ≤ 2*m) (i j : Fin k) :
    cornerRightIndex m k hk i < cornerRightIndex m k hk j ↔ i < j := by
  simp only [Fin.lt_def,cornerRightIndex_val,Nat.add_lt_add_iff_left]
@[simp] theorem leftIndex_lt_right (m k : ℕ) (hk : k ≤ 2*m) (i : Fin (2*m-k)) (j : Fin k) :
    cornerLeftIndex m k hk i < cornerRightIndex m k hk j := by
  rw [Fin.lt_def,cornerLeftIndex_val,cornerRightIndex_val]
  omega
@[simp] theorem not_rightIndex_lt_left (m k : ℕ) (hk : k ≤ 2*m) (j : Fin k) (i : Fin (2*m-k)) :
    ¬cornerRightIndex m k hk j < cornerLeftIndex m k hk i := by
  rw [Fin.lt_def,cornerLeftIndex_val,cornerRightIndex_val]
  omega

end SineBetaBKT.Selberg.Contour
