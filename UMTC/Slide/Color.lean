module

public import UMTC.Slide.PropagateBasic

/-!
# A distinguished cable color

A morphism between two choices of the cable color acts on every occurrence
of that cable. The tensor product of these maps is natural through every
parenthesized braid, including the local meridians.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model UMTC.Circuit

namespace UMTC.Slide

variable {A : Type} {C : UMTC.Category} (S : A → Obj C)
  {B B' B'' : Obj C} {X Y : Circuit.Tree (Option A)}

/-- The distinguished name carries the cable color. All other colors are fixed. -/
def color (B : Obj C) : Option A → Obj C
  | none => B
  | some a => S a

/-- Apply the given morphism to every strand of the distinguished name. -/
def mapColor (h : B ⟶ B') :
    (X : Circuit.Tree (Option A)) → (X.obj (color S B) ⟶ X.obj (color S B'))
  | .empty => 𝟙 _
  | .leaf none => h
  | .leaf (some _) => 𝟙 _
  | .pair X Y => mapColor h X ⊗ₘ mapColor h Y

theorem mapColor_comp (h : B ⟶ B') (k : B' ⟶ B'') (X : Circuit.Tree (Option A)) :
    mapColor S (h ≫ k) X = mapColor S h X ≫ mapColor S k X := by
  induction X with
  | empty => exact (CategoryTheory.Category.id_comp (𝟙 _)).symm
  | leaf a =>
    cases a with
    | none => rfl
    | some a => exact (CategoryTheory.Category.id_comp (𝟙 _)).symm
  | pair X Y ih jh =>
    simp only [mapColor, ih, jh]
    erw [tensorHom_comp_tensorHom]

theorem mapColor_dagger (h : B ⟶ B') (X : Circuit.Tree (Option A)) :
    mapColor S (dagger h) X = dagger (mapColor S h X) := by
  induction X with
  | empty => exact (dagger_id _).symm
  | leaf a =>
    cases a with
    | none => rfl
    | some a => exact (dagger_id _).symm
  | pair X Y ih jh =>
    simp only [mapColor, ih, jh]
    erw [dagger_tensorHom]

theorem mapColor_id (B : Obj C) (X : Circuit.Tree (Option A)) :
    mapColor S (𝟙 B) X = 𝟙 _ := by
  induction X with
  | empty => rfl
  | leaf a => cases a <;> rfl
  | pair X Y ih jh =>
    simp only [mapColor, ih, jh, id_tensorHom_id]
    rfl

theorem mapColor_all (e : B ⟶ B) (X : Circuit.Tree (Option A)) :
    mapColor S e X = tensorAll (color S B) none e X := by
  induction X with
  | empty => rfl
  | leaf a =>
    cases a with
    | none => erw [tensorAll_leaf, mark_self]; rfl
    | some a => erw [tensorAll_leaf, mark_ne _ _ _ (by simp)]; rfl
  | pair X Y ih jh =>
    simp only [mapColor, ih, jh]
    rfl

theorem mapColor_eval (h : B ⟶ B') (g : Gate X Y) :
    mapColor S h X ≫ g.eval (color S B') = g.eval (color S B) ≫ mapColor S h Y := by
  induction g with
  | id => rw [Gate.eval, Gate.eval, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  | seq f g ih jh =>
    rw [Gate.eval, Gate.eval, ← CategoryTheory.Category.assoc, ih, CategoryTheory.Category.assoc, jh,
      CategoryTheory.Category.assoc]
  | par f g ih jh =>
    simp only [Gate.eval, mapColor]
    erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih, jh]
  | assoc => exact associator_naturality _ _ _
  | unassoc => exact associator_inv_naturality _ _ _
  | left X =>
    exact leftUnitor_naturality (mapColor S h X)
  | unleft X =>
    exact leftUnitor_inv_naturality (mapColor S h X)
  | right X =>
    exact rightUnitor_naturality (mapColor S h X)
  | unright X =>
    exact rightUnitor_inv_naturality (mapColor S h X)
  | over => exact BraidedCategory.braiding_naturality _ _
  | under => exact BraidedCategory.braiding_inv_naturality _ _
  | meridian => exact kirbyMap_natural _

end UMTC.Slide
