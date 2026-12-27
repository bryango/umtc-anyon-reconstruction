module

public import UMTC.Recouple.Middle
public import UMTC.Recouple.Maps
public import UMTC.Calculus.Trace
import UMTC.Model.Summands

/-!
# Overlaps of bent vertices

When each of two vacuum states carries one auxiliary dual pair,
first apply the corresponding cap. The remaining pairing is the ribbon trace
of the composite of the two unbent morphisms.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model

namespace UMTC.Recouple

universe u v

section

variable {M : Type u} [CategoryTheory.Category.{v} M] [MonoidalCategory M]
  {X Y E F L R : M}

theorem join_whisker {X' : M} (x : 𝟙_ M ⟶ X) (y : 𝟙_ M ⟶ Y) (f : X ⟶ X') :
    join x y ≫ f ▷ Y = join (x ≫ f) y := by
  rw [join, CategoryTheory.Category.assoc, tensorHom_comp_whiskerRight, join]

variable [BraidedCategory M] [DaggerCategory M] [DaggerMonoidalCategory M]

theorem middle_comp (x : 𝟙_ M ⟶ L) (y : 𝟙_ M ⟶ R)
    (l : L ⟶ X ⊗ E) (r : R ⟶ Y ⊗ F) (e : E ⟶ 𝟙_ M) (f : F ⟶ 𝟙_ M) (g : X ⟶ Y) :
    join x (dagger f) ≫
      (l ▷ F ≫ (α_ X E F).hom ≫ (g ⊗ₘ (β_ E F).hom) ≫
        (α_ Y F E).inv ≫ dagger r ▷ E) ≫ dagger (join y (dagger e)) =
    (x ≫ l ≫ X ◁ e ≫ (ρ_ X).hom) ≫ g ≫ dagger (y ≫ r ≫ Y ◁ f ≫ (ρ_ Y).hom) := by
  have h := middle (x ≫ l) (y ≫ r) e f g
  rw [← join_whisker, ← join_whisker, dagger_comp (join y (dagger e)),
    dagger_whiskerRight] at h
  simpa only [CategoryTheory.Category.assoc] using h

end

variable {C : UMTC.Category}

/-- Gluing together bent splittings closes their common output by the ribbon trace. -/
theorem trace_overlap {D X Y : Obj C} (v : D ⟶ X) (g : X ⟶ Y) (w : D ⟶ Y) :
    (cup D ≫ v ▷ dual D) ≫ g ▷ dual D ≫ dagger (cup D ≫ w ▷ dual D) =
      qtrace (v ≫ g ≫ dagger w) • 𝟙 (unitObj C) := by
  erw [dagger_comp, dagger_whiskerRight, CategoryTheory.Category.assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← CategoryTheory.Category.assoc v g,
    qtrace_cup]
  exact simple_scalar _

/-- The braid interpreted as a morphism on arbitrary input labels. -/
theorem gate_eval {A : Type} (S : A → Obj C) (a b c d' e e' f f' : Circuit.Tree A) :
    (gate a b c d' e e' f f').eval S =
      leftMap (a.obj S ⊗ b.obj S) (e'.obj S) (e.obj S) (c.obj S) (d'.obj S) ▷
        (f'.obj S ⊗ f.obj S) ≫
      (α_ (((a.obj S ⊗ b.obj S) ⊗ c.obj S) ⊗ d'.obj S)
        (e'.obj S ⊗ e.obj S) (f'.obj S ⊗ f.obj S)).hom ≫
      ((α_ (a.obj S) (b.obj S) (c.obj S)).hom ▷ d'.obj S ⊗ₘ
        (β_ (e'.obj S ⊗ e.obj S) (f'.obj S ⊗ f.obj S)).hom) ≫
      (α_ ((a.obj S ⊗ (b.obj S ⊗ c.obj S)) ⊗ d'.obj S)
        (f'.obj S ⊗ f.obj S) (e'.obj S ⊗ e.obj S)).inv ≫
      dagger (rightMap (b.obj S ⊗ c.obj S) (f'.obj S) (a.obj S) (f.obj S) (d'.obj S)) ▷
        (e'.obj S ⊗ e.obj S) := by
  simp only [gate, Gate.eval, Gate.eval_reverse]
  rfl

end UMTC.Recouple
