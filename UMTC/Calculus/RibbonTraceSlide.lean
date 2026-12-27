module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Identifying a closing cap from the twisted strand

Slide the cup through the crossing using naturality and the hexagon.
Rigidity then recovers the cap from the endomorphism on the remaining strand.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace UMTC.Model

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- If closing the second leg of the self-braiding gives the twist,
the closing morphism is the ribbon cap. -/
theorem ribbon_cap_of_spin (X Z : C) [ExactPairing X Z] (θ : X ⟶ X)
    (d : X ⊗ Z ⟶ 𝟙_ C)
    (h : (ρ_ X).inv ≫ X ◁ η_ X Z ≫ (α_ X X Z).inv ≫ (β_ X X).hom ▷ Z ≫
      (α_ X X Z).hom ≫ X ◁ d ≫ (ρ_ X).hom = θ) :
    d = θ ▷ Z ≫ (β_ X Z).hom ≫ ε_ X Z := by
  have slide : tensorLeftHomEquiv X X Z (𝟙_ C) ((β_ X Z).inv ≫ d) ≫ (ρ_ X).hom = θ := by
    dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
    rw [Category.assoc, Category.assoc, Category.assoc, ← rightUnitor_inv_braiding_assoc,
      ← braiding_naturality_right_assoc, braiding_tensor_right_hom_assoc]
    simpa only [Iso.inv_hom_id_assoc, whiskerLeft_comp, Category.assoc,
      whiskerLeft_hom_inv_assoc] using h
  have cap : (β_ X Z).inv ≫ d = Z ◁ θ ≫ ε_ X Z := by
    apply (tensorLeftHomEquiv X X Z (𝟙_ C)).injective
    let _ : HasLeftDual Z := { leftDual := X, exact := inferInstance }
    have he : tensorLeftHomEquiv X X Z (𝟙_ C) (Z ◁ θ ≫ ε_ X Z) = θ ≫ (ρ_ X).inv :=
      tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Y := X) (Z := Z) θ
    rw [he, ← slide, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [braiding_naturality_left_assoc, ← cap, Iso.hom_inv_id_assoc]

end UMTC.Model
