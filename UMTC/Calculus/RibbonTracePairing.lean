module

public import UMTC.Calculus.PartialClosure
public import UMTC.Calculus.Trace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tensor products of dual pairs

The duality on a tensor product obtained by nesting cups and caps need not
have the same underlying object as the chosen dual. The canonical comparison
isomorphism intertwines the two coevaluations and the two evaluations.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Model

universe u v

section

variable {A : Type u} [CategoryTheory.Category.{v} A] [MonoidalCategory A]
    {X Y Z : A}

/-- Close the two left strands by a cap. -/
def removeCap (Y : A) (d : Z ⊗ X ⟶ 𝟙_ A) : Z ⊗ X ⊗ Y ⟶ Y :=
  (α_ Z X Y).inv ≫ d ▷ Y ≫ (λ_ Y).hom

abbrev pairCup (p : ExactPairing X Y) : 𝟙_ A ⟶ X ⊗ Y :=
  @ExactPairing.coevaluation' A _ _ X Y p

abbrev pairCap (p : ExactPairing X Y) : Y ⊗ X ⟶ 𝟙_ A :=
  @ExactPairing.evaluation' A _ _ X Y p

theorem comparison_cup (p : ExactPairing X Y) (q : ExactPairing X Z) :
    pairCup p ≫ X ◁ (rightDualIso p q).hom = pairCup q := by
  have h := @coevaluation_comp_rightAdjointMate A _ _ X X
    (@HasRightDual.mk A _ _ X Z q) (@HasRightDual.mk A _ _ X Y p) (𝟙 X)
  rw [id_whiskerRight, Category.comp_id] at h
  exact h

theorem comparison_cap (p : ExactPairing X Y) (q : ExactPairing X Z) :
    (rightDualIso p q).inv ▷ X ≫ pairCap p = pairCap q := by
  have h := @rightAdjointMate_comp_evaluation A _ _ X X
    (@HasRightDual.mk A _ _ X Y p) (@HasRightDual.mk A _ _ X Z q) (𝟙 X)
  rw [whiskerLeft_id, Category.id_comp] at h
  exact h

variable {W : A}

abbrev nested (p : ExactPairing X Z) (q : ExactPairing Y W) :
    ExactPairing (X ⊗ Y) (W ⊗ Z) :=
  @ExactPairing.tensor A _ _ X Y Z W p q

theorem nested_cup (p : ExactPairing X Z) (q : ExactPairing Y W) :
    pairCup (nested p q) =
      pairCup p ≫ insertCup X (pairCup q) ▷ Z ≫ (α_ (X ⊗ Y) W Z).hom := by
  let _ := p
  let _ := q
  change η_ (X ⊗ Y) (W ⊗ Z) =
    η_ X Z ≫ insertCup X (η_ Y W) ▷ Z ≫ (α_ (X ⊗ Y) W Z).hom
  rw [ExactPairing.tensor_coevaluation, insertCup]
  monoidal

theorem nested_cap (p : ExactPairing X Z) (q : ExactPairing Y W) :
    pairCap (nested p q) =
      (α_ W Z (X ⊗ Y)).hom ≫ W ◁ removeCap Y (pairCap p) ≫ pairCap q := by
  let _ := p
  let _ := q
  change ε_ (X ⊗ Y) (W ⊗ Z) =
    (α_ W Z (X ⊗ Y)).hom ≫ W ◁ removeCap Y (ε_ X Z) ≫ ε_ Y W
  rw [ExactPairing.tensor_evaluation, removeCap]
  monoidal

variable [DaggerCategory A] [DaggerMonoidalCategory A]

theorem nested_close (p : ExactPairing X Z) (q : ExactPairing Y W)
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    pairCup (nested p q) ≫ f ▷ (W ⊗ Z) ≫ dagger (pairCup (nested p q)) =
      pairCup p ≫
        (insertCup X (pairCup q) ≫ f ▷ W ≫ dagger (insertCup X (pairCup q))) ▷ Z ≫
        dagger (pairCup p) := by
  rw [nested_cup]
  simp only [dagger_comp, dagger_associator_hom, dagger_whiskerRight]
  monoidal

theorem compare_close (p : ExactPairing X Y) (q : ExactPairing X Z)
    (h : IsUnitary (rightDualIso p q).hom) (f : X ⟶ X) :
    pairCup p ≫ f ▷ Y ≫ dagger (pairCup p) =
      pairCup q ≫ f ▷ Z ≫ dagger (pairCup q) := by
  rw [← comparison_cup p q, dagger_comp, dagger_whiskerLeft, Category.assoc,
    whisker_exchange_assoc f, ← Category.assoc (X ◁ _), ← whiskerLeft_comp,
    h.hom_dagger_id, whiskerLeft_id, Category.id_comp]

end

end UMTC.Model
