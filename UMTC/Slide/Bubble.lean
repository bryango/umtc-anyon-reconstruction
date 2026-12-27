module

public import UMTC.Slide.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The crossing on a parallel pair

Move a coupon past the self-braiding and compose it with its adjoint.
The resulting expression is linear in the composite. Inserting the
identity leaves a closed leg of the self-braiding, hence the twist.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Slide

variable {C : UMTC.Category} {V J B : Obj C}

theorem cross_natural {X Y : Obj C} (V : Obj C) (h : X ⟶ Y) :
    V ◁ V ◁ h ≫ cross V Y = cross V X ≫ V ◁ V ◁ h := by
  rw [cross, cross, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]
  simp only [CategoryTheory.Category.assoc]

/-- Create a dual pair between the external strand and the spectator. -/
def create (V J : Obj C) : V ⊗ J ⟶ V ⊗ V ⊗ dual V ⊗ J :=
  V ◁ ((λ_ J).inv ≫ cup V ▷ J ≫ (α_ V (dual V) J).hom)

/-- Close the crossed strand around an endomorphism of the rotated cable. -/
def lift (V J : Obj C) : (dual V ⊗ J ⟶ dual V ⊗ J) →ₗ[ℂ] (V ⊗ J ⟶ V ⊗ J) where
  toFun k := create V J ≫ cross V (dual V ⊗ J) ≫ V ◁ V ◁ k ≫ dagger (create V J)
  map_add' _ _ := by
    simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' _ _ := by
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

theorem bubble (h : dual V ⊗ J ⟶ B) :
    V ◁ unrotate (V := V) h ≫ cross V B ≫ V ◁ dagger (unrotate (V := V) h) =
      lift V J (h ≫ dagger h) := by
  have hu : V ◁ unrotate (V := V) h = create V J ≫ V ◁ V ◁ h := by
    simp only [create, unrotate, whiskerLeft_comp, CategoryTheory.Category.assoc]
  rw [← dagger_whiskerLeft, hu, dagger_comp, dagger_whiskerLeft, dagger_whiskerLeft,
    CategoryTheory.Category.assoc, reassoc_of% cross_natural V h]
  change _ = create V J ≫ cross V (dual V ⊗ J) ≫ V ◁ V ◁ (h ≫ dagger h) ≫ dagger (create V J)
  rw [whiskerLeft_comp, whiskerLeft_comp, CategoryTheory.Category.assoc]

theorem lift_id (V J : Obj C) :
    lift V J (𝟙 _) = twistMap V ▷ J := by
  change create V J ≫ cross V (dual V ⊗ J) ≫ V ◁ V ◁ (𝟙 _) ≫ dagger (create V J) = _
  rw [whiskerLeft_id, whiskerLeft_id, CategoryTheory.Category.id_comp, ← partialTrace_spin]
  simp only [partialTrace, insertCup, create, cross, dagger_comp, dagger_leftUnitor_inv,
    dagger_associator_hom, dagger_associator_inv, dagger_rightUnitor_inv,
    dagger_whiskerLeft, dagger_whiskerRight]
  monoidal

end UMTC.Slide
