module

public import UMTC.Calculus.RibbonTrace
public import UMTC.Model.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Closing a Kirby-colored strand

The auxiliary strand is the orthogonal sum of the simples.
Projecting it onto a color before closure and summing with the Kirby
weights realizes a weighted partial trace.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Clear

variable {C : UMTC.Category} {W X Y Z : Obj C}

/-- Close the rightmost strand, summing over its simple colors. -/
def close (f : X ⊗ generator C ⟶ Y ⊗ generator C) : X ⟶ Y :=
  ∑ i : C.Label, (C.d i / C.D) •
    (insertCup X (cup (generator C)) ≫
      ((X ◁ central (generator C) (fun a => Tensor.delta a i)) ≫ f) ▷ dual (generator C) ≫
      dagger (insertCup Y (cup (generator C))))

private theorem insertCup_pre {V U : Obj C} (e : 𝟙_ (Obj C) ⟶ V ⊗ U) (f : X ⟶ Y) :
    insertCup X e ≫ (f ▷ V) ▷ U = f ≫ insertCup Y e := by
  unfold insertCup
  rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
    ← associator_inv_naturality_left, ← CategoryTheory.Category.assoc (X ◁ e),
    whisker_exchange, CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc,
    ← rightUnitor_inv_naturality, CategoryTheory.Category.assoc]

private theorem insertCup_post {V U : Obj C} (e : 𝟙_ (Obj C) ⟶ V ⊗ U) (f : X ⟶ Y) :
    (f ▷ V) ▷ U ≫ dagger (insertCup Y e) = dagger (insertCup X e) ≫ f := by
  simpa only [dagger_comp, dagger_whiskerRight, dagger_dagger]
    using congrArg (fun g => dagger g) (insertCup_pre e (dagger f))

theorem close_pre (f : X ⟶ Y) (g : Y ⊗ generator C ⟶ Z ⊗ generator C) :
    close (f ▷ generator C ≫ g) = f ≫ close g := by
  simp only [close, Preadditive.comp_sum, Linear.comp_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  rw [whisker_exchange_assoc, comp_whiskerRight, CategoryTheory.Category.assoc,
    ← CategoryTheory.Category.assoc, insertCup_pre, CategoryTheory.Category.assoc]

theorem close_post (f : X ⊗ generator C ⟶ Y ⊗ generator C) (g : Y ⟶ Z) :
    close (f ≫ g ▷ generator C) = close f ≫ g := by
  simp only [close, Preadditive.sum_comp, Linear.smul_comp]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  rw [← CategoryTheory.Category.assoc (X ◁ _), comp_whiskerRight,
    CategoryTheory.Category.assoc _ (g ▷ _ ▷ _), insertCup_post]
  simp only [CategoryTheory.Category.assoc]

private theorem insertCup_left (W Y : Obj C) {V U : Obj C} (e : 𝟙_ (Obj C) ⟶ V ⊗ U) :
    insertCup (W ⊗ Y) e ≫ (α_ W Y V).hom ▷ U ≫ (α_ W (Y ⊗ V) U).hom =
      W ◁ insertCup Y e := by
  unfold insertCup
  monoidal

private theorem insertCup_left_adj (W Y : Obj C) {V U : Obj C} (e : 𝟙_ (Obj C) ⟶ V ⊗ U) :
    (α_ W (Y ⊗ V) U).inv ≫ (α_ W Y V).inv ▷ U ≫ dagger (insertCup (W ⊗ Y) e) =
      W ◁ dagger (insertCup Y e) := by
  simpa only [dagger_comp, dagger_whiskerRight, dagger_associator_hom, dagger_whiskerLeft,
    CategoryTheory.Category.assoc] using congrArg (fun g => dagger g) (insertCup_left W Y e)

private theorem close_left (X : Obj C) (g : Y ⊗ generator C ⟶ Z ⊗ generator C) :
    close ((α_ X Y (generator C)).hom ≫ X ◁ g ≫ (α_ X Z (generator C)).inv) =
      X ◁ close g := by
  simp only [close, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
  simp only [comp_whiskerRight, CategoryTheory.Category.assoc]
  rw [whisker_assoc X _ (dual (generator C))]
  simp only [CategoryTheory.Category.assoc, insertCup_left_adj]
  rw [← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc (insertCup _ _), insertCup_left]
  simp only [whiskerLeft_comp, comp_whiskerRight, CategoryTheory.Category.assoc]

theorem close_par (f : W ⟶ X) (g : Y ⊗ generator C ⟶ Z ⊗ generator C) :
    close ((α_ W Y (generator C)).hom ≫ (f ⊗ₘ g) ≫ (α_ X Z (generator C)).inv) =
      f ⊗ₘ close g := by
  rw [tensorHom_def, CategoryTheory.Category.assoc, ← associator_naturality_left_assoc,
    close_pre, close_left, tensorHom_def]

end UMTC.Clear
