module

public import UMTC.Ambient.Frame
import UMTC.Ambient.Resolution
import UMTC.Ambient.Unitary

/-!
# The two unit diagrams of a frame

Naturality of each unitor reduces the diagram on an orthogonal sum
to the prescribed diagram on each simple summand.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Ambient.Frame

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [MonoidalCategory A] [DaggerCategory A]
  [MonoidalPreadditive A] [DaggerMonoidalCategory A] [BraidedCategory A] [BalancedCategory A]
  (R : Frame C A) (h : R.Laws)

private theorem incl_unit (C : UMTC.Category) :
    incl (unitObj C) default = 𝟙 (unitObj C) := by
  apply simple_ext
  erw [entry_incl]

include h

theorem J_left (X : Obj C) :
    R.ε ▷ R.F.obj X ≫ R.J (unitObj C) X ≫ R.F.map (λ_ X).hom =
      (λ_ (R.F.obj X)).hom := by
  rw [← cancel_epi (λ_ (R.F.obj X)).inv, Iso.inv_hom_id]
  apply R.image_ext X
  intro x
  have hs := R.source_J (unitObj C) X default x
  unfold source target at hs
  erw [incl_unit, R.F.map_id, id_tensorHom, id_tensorHom] at hs
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, Category.comp_id]
  erw [← Category.assoc (R.F.obj (unitObj C) ◁ R.F.map (incl X x)), hs,
    Category.assoc (R.μ _ _), ← R.F.map_comp, leftUnitor_naturality, R.F.map_comp,
    reassoc_of% (h.left (X.grade x)), Iso.inv_hom_id_assoc]

theorem J_right (X : Obj C) :
    R.F.obj X ◁ R.ε ≫ R.J X (unitObj C) ≫ R.F.map (ρ_ X).hom =
      (ρ_ (R.F.obj X)).hom := by
  rw [← cancel_epi (ρ_ (R.F.obj X)).inv, Iso.inv_hom_id]
  apply R.image_ext X
  intro x
  have hs := R.source_J X (unitObj C) x default
  unfold source target at hs
  erw [incl_unit, R.F.map_id, tensorHom_id, tensorHom_id] at hs
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, Category.comp_id]
  erw [← Category.assoc (R.F.map (incl X x) ▷ R.F.obj (unitObj C)), hs,
    Category.assoc (R.μ _ _), ← R.F.map_comp, rightUnitor_naturality, R.F.map_comp,
    reassoc_of% (h.right (X.grade x)), Iso.inv_hom_id_assoc]

end UMTC.Ambient.Frame
