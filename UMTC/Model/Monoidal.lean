module

public import UMTC.Model.Hexagon
public import UMTC.Model.Pentagon
public import UMTC.Model.Triangle
public import UMTC.Model.AssocNaturality
public import TauCeti.CategoryTheory.Dagger.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The unitary braided monoidal structure on the additive model
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped MonoidalCategory

namespace UMTC.Model

variable {C : UMTC.Category}

/-- The inverse of every structural isomorphism is its adjoint. -/
def unitaryIso {X Y : Obj C} {f : X ⟶ Y} (hf : IsUnitary f) : X ≅ Y where
  hom := f
  inv := dagger f
  hom_inv_id := ((isUnitary_iff f).mp hf).1
  inv_hom_id := ((isUnitary_iff f).mp hf).2

instance : MonoidalCategoryStruct (Obj C) where
  tensorObj := tensor
  tensorHom := tensorMap
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorUnit := unitObj C
  associator X Y Z := unitaryIso (assocMap_unitary X Y Z)
  leftUnitor X := unitaryIso (leftMap_unitary X)
  rightUnitor X := unitaryIso (rightMap_unitary X)

instance : MonoidalCategory (Obj C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorMap_id)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := tensorMap_comp)
    (associator_naturality := assocMap_naturality)
    (leftUnitor_naturality := leftMap_naturality)
    (rightUnitor_naturality := rightMap_naturality)
    (pentagon := pentagon)
    (triangle := triangle)

instance : BraidedCategory (Obj C) where
  braiding X Y := unitaryIso (braidMap_unitary X Y)
  braiding_naturality_left f Z := braidMap_naturality f (𝟙 Z)
  braiding_naturality_right X _ _ f := braidMap_naturality (𝟙 X) f
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse

theorem unitary_braiding (X Y : Obj C) : IsUnitary (β_ X Y).hom :=
  braidMap_unitary X Y

instance : DaggerMonoidalCategory (Obj C) where
  dagger_whiskerLeft X _ _ f := by
    change dagger (tensorMap (𝟙 X) f) = tensorMap (𝟙 X) (dagger f)
    rw [tensorMap_dagger, dagger_id]
  dagger_whiskerRight f Y := by
    change dagger (tensorMap f (𝟙 Y)) = tensorMap (dagger f) (𝟙 Y)
    rw [tensorMap_dagger, dagger_id]
  isUnitary_associator := assocMap_unitary
  isUnitary_leftUnitor := leftMap_unitary
  isUnitary_rightUnitor := rightMap_unitary

end UMTC.Model
