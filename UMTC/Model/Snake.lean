module

public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The second triangle identity

The two zigzags act the same way on a coevaluation.
If the coevaluation distinguishes endomorphisms on its second leg,
the first triangle identity implies the second.
-/

public section

open CategoryTheory MonoidalCategory

namespace UMTC.Model

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X Y : C) (e : 𝟙_ C ⟶ X ⊗ Y) (d : Y ⊗ X ⟶ 𝟙_ C)

/-- Exchange two copies of the cup, then cancel a cup and cap on the first leg. -/
theorem snake_slide
    (h : e ▷ X ≫ (α_ X Y X).hom ≫ X ◁ d = (λ_ X).hom ≫ (ρ_ X).inv) :
    e ≫ X ◁ ((ρ_ Y).inv ≫ Y ◁ e ≫ (α_ Y X Y).inv ≫ d ▷ Y ≫ (λ_ Y).hom) = e := by
  calc
    _ = (ρ_ (𝟙_ C)).inv ≫ (e ▷ (𝟙_ C) ≫ (X ⊗ Y) ◁ e) ≫
        (α_ X Y (X ⊗ Y)).hom ≫ X ◁ ((α_ Y X Y).inv ≫ d ▷ Y ≫ (λ_ Y).hom) := by monoidal
    _ = (ρ_ (𝟙_ C)).inv ≫ ((𝟙_ C) ◁ e ≫ e ▷ (X ⊗ Y)) ≫
        (α_ X Y (X ⊗ Y)).hom ≫ X ◁ ((α_ Y X Y).inv ≫ d ▷ Y ≫ (λ_ Y).hom) := by
      rw [whisker_exchange e e]
    _ = e ≫ (λ_ X).inv ▷ Y ≫
        (e ▷ X ≫ (α_ X Y X).hom ≫ X ◁ d) ▷ Y ≫ (ρ_ X).hom ▷ Y := by monoidal
    _ = e := by rw [h]; monoidal

/-- A separating coevaluation turns the slide into the second triangle identity. -/
theorem second_snake
    (h : e ▷ X ≫ (α_ X Y X).hom ≫ X ◁ d = (λ_ X).hom ≫ (ρ_ X).inv)
    (inj : Function.Injective (fun f : Y ⟶ Y => e ≫ X ◁ f)) :
    Y ◁ e ≫ (α_ Y X Y).inv ≫ d ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  have he : (ρ_ Y).inv ≫ Y ◁ e ≫ (α_ Y X Y).inv ≫ d ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by
    apply inj
    simpa using snake_slide X Y e d h
  apply (cancel_epi (ρ_ Y).inv).mp
  apply (cancel_mono (λ_ Y).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id] using he

end UMTC.Model
