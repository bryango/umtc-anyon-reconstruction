module

public import UMTC.Wiring.Trees
public import UMTC.Slide.Move
import UMTC.Circuit.Naturality

/-!
# Cabling a braid

Replace each named strand by an ordered tensor word. A crossing of two
strands becomes a crossing of their two cables. Evaluating this braid
agrees with coloring the original strands by the tensor products.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Model UMTC.Circuit
open UMTC.Wiring (flat)

namespace UMTC.Slide

variable {A B : Type} {C : UMTC.Category} {X Y : Circuit.Tree A}
  (τ : A → Circuit.Tree B)

variable (S : B → Obj C)

/-- Evaluate the leaves of a cable before or after substitution. -/
def flatIso : (X : Circuit.Tree A) → (flat τ X).obj S ≅ X.obj (fun a => (τ a).obj S)
  | .empty => Iso.refl _
  | .leaf _ => Iso.refl _
  | .pair X Y => tensorIso (flatIso X) (flatIso Y)

theorem cable_eval (f : Gate X Y) :
    (cable τ f).eval S ≫ (flatIso τ S Y).hom =
      (flatIso τ S X).hom ≫ f.eval (fun a => (τ a).obj S) := by
  induction f with
  | id => rw [cable, Gate.eval, Gate.eval, CategoryTheory.Category.id_comp,
      CategoryTheory.Category.comp_id]
  | seq f g ih jh =>
    rw [cable, Gate.eval, Gate.eval, CategoryTheory.Category.assoc, jh,
      ← CategoryTheory.Category.assoc, ih, CategoryTheory.Category.assoc]
  | par f g ih jh =>
    erw [cable, Gate.eval, Gate.eval, flatIso, flatIso, tensorIso_hom, tensorIso_hom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih, jh]
  | assoc X Y Z => exact (associator_naturality (flatIso τ S X).hom (flatIso τ S Y).hom
      (flatIso τ S Z).hom).symm
  | unassoc X Y Z => exact (associator_inv_naturality (flatIso τ S X).hom (flatIso τ S Y).hom
      (flatIso τ S Z).hom).symm
  | left X => exact (leftUnitor_naturality (flatIso τ S X).hom).symm
  | unleft X => exact (leftUnitor_inv_naturality (flatIso τ S X).hom).symm
  | right X => exact (rightUnitor_naturality (flatIso τ S X).hom).symm
  | unright X => exact (rightUnitor_inv_naturality (flatIso τ S X).hom).symm
  | over X Y => exact (BraidedCategory.braiding_naturality (flatIso τ S X).hom
      (flatIso τ S Y).hom).symm
  | under X Y => exact (BraidedCategory.braiding_inv_naturality (flatIso τ S X).hom
      (flatIso τ S Y).hom).symm
  | meridian X => exact (kirbyMap_natural (flatIso τ S X).hom).symm

end UMTC.Slide
