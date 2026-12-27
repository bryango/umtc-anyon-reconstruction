module

public import UMTC.Intrinsic.Braid
public import UMTC.Braid.Comb
public import UMTC.Ambient.Classification
import UMTC.Intrinsic.BraidExtend
import UMTC.Intrinsic.WeightsMap

/-!
# Transport of framed braid closures to fusion coordinates

The iterated tensorator intertwines input projections and Artin generators.
Cyclicity removes the comparison at the closure, leaving the same trace.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open CategoryTheory.Functor.LaxMonoidal
open scoped Classical

namespace UMTC.PresentedCategory

variable (C : PresentedCategory) {n : ℕ}

/-- Compare the two left-associated products by the iterated tensorator. -/
def braidComparison :
    (n : ℕ) → (C.braidComb n ⟶ C.realization.F.obj (Model.comb C.system n))
  | 0 => ε C.realization.F
  | n + 1 => C.realization.extend (braidComparison n) (Model.generator C.system)

theorem braidComparison_unitary (n : ℕ) : IsUnitary (C.braidComparison n) := by
  induction n with
  | zero => exact C.realization.F.isUnitary_ε
  | succ n ih => exact C.realization.extend_unitary ih (Model.generator C.system)

theorem braidColor_map (n : ℕ) (x : Fin n → C.system.Label) :
    C.braidColor n x ≫ C.braidComparison n =
      C.braidComparison n ≫ C.realization.F.map (Model.colorMap C.system n x) := by
  induction n with
  | zero =>
    rw [braidColor, Model.colorMap, C.realization.F.map_id, CategoryTheory.Category.id_comp,
      CategoryTheory.Category.comp_id]
  | succ n ih =>
    rw [braidColor, C.braidProjection_eq]
    exact C.realization.extend_intertwine (ih (Fin.init x))
      (Model.central (Model.generator C.system) (fun b => Tensor.delta b (x (Fin.last n))))

theorem braidLast_map (n : ℕ) :
    C.braidLast (C.braidComb n) ≫ C.braidComparison (n+2) =
      C.braidComparison (n+2) ≫ C.realization.F.map (Model.lastBraid (Model.comb C.system n)) :=
  C.realization.extend_crossing (C.braidComparison n) (Model.generator C.system)

theorem braidSigned_map (n : ℕ) (neg : Bool) :
    C.braidSigned (C.braidComb n) neg ≫ C.braidComparison (n+2) =
      C.braidComparison (n+2) ≫
        C.realization.F.map (Model.signedBraid (Model.comb C.system n) neg) := by
  cases neg
  · exact C.braidLast_map n
  · exact C.realization.dagger_intertwine (C.braidComparison_unitary (n+2)) (C.braidLast_map n)

theorem braidSurrounded_map (l : ℕ) (neg : Bool) (r : ℕ) :
    C.braidSurrounded l neg r ≫ C.braidComparison (l+2+r) =
      C.braidComparison (l+2+r) ≫ C.realization.F.map (Model.surrounded C.system l neg r) := by
  induction r with
  | zero => exact C.braidSigned_map l neg
  | succ r ih =>
    have h := C.realization.extend_intertwine ih (𝟙 (Model.generator C.system))
    rw [C.realization.F.map_id] at h
    exact h

theorem braidArtin_map (g : Crossing n) :
    C.braidArtin g ≫ C.braidComparison n =
      C.braidComparison n ≫ C.realization.F.map (Model.artin C.system g) := by
  rcases g with ⟨l,r,rfl,b⟩
  exact C.braidSurrounded_map l b r

theorem braidWord_map (w : List (Crossing n)) :
    C.braidWord w ≫ C.braidComparison n =
      C.braidComparison n ≫ C.realization.F.map (Model.braidMapWord C.system w) := by
  induction w with
  | nil =>
    rw [braidWord, Model.braidMapWord, C.realization.F.map_id, CategoryTheory.Category.id_comp,
      CategoryTheory.Category.comp_id]
  | cons g w ih =>
    rw [braidWord, Model.braidMapWord, C.realization.F.map_comp, CategoryTheory.Category.assoc, ih,
      ← CategoryTheory.Category.assoc, C.braidArtin_map, CategoryTheory.Category.assoc]

/-- The two categorical evaluations agree for each coloring separately. -/
theorem closedBraid_eq (w : List (Crossing n)) (x : Fin n → C.system.Label) :
    C.closedBraid w x = Model.closedBraid C.system w x := by
  have h := C.braidComparison_unitary n
  have transport :
      (C.braidColor n x ≫ C.braidWord w) ≫ C.braidComparison n =
        C.braidComparison n ≫ C.realization.F.map
          (Model.colorMap C.system n x ≫ Model.braidMapWord C.system w) := by
    rw [C.realization.F.map_comp, CategoryTheory.Category.assoc, C.braidWord_map,
      ← CategoryTheory.Category.assoc, C.braidColor_map, CategoryTheory.Category.assoc]
  rw [closedBraid, Model.closedBraid, ← C.qtrace_map,
    ← CategoryTheory.Category.comp_id (C.braidColor n x ≫ C.braidWord w), ← h.hom_dagger_id,
    ← CategoryTheory.Category.assoc, transport, C.qtrace_cyclic,
    ← CategoryTheory.Category.assoc, h.dagger_hom_id, CategoryTheory.Category.id_comp]

/-- The intrinsic surgery sum agrees with the sum in fusion coordinates. -/
theorem surgeryBraid_eq (b : FramedBraid) :
    C.surgeryBraid b = Model.surgeryBraid C.system b := by
  simp only [surgeryBraid, Model.surgeryBraid, C.D_eq, C.d_eq, C.twist_eq, C.closedBraid_eq]

end UMTC.PresentedCategory
