module

public import UMTC.Slide.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Rotation preserves the trace pairing

Close a product on its left strand using the nested cap.
This identifies the quantum trace pairing of two splittings
with the pairing of their rotations.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Slide

section

universe u v

variable {A : Type u} [CategoryTheory.Category.{v} A] [MonoidalCategory A]
  [DaggerCategory A] [DaggerMonoidalCategory A] {X Y Z W : A}

private theorem compare_caps (p : ExactPairing X Y) (q : ExactPairing X Z)
    (h : IsUnitary (rightDualIso p q).hom) (f : X ⟶ X) :
    dagger (pairCap p) ≫ Y ◁ f ≫ pairCap p =
      dagger (pairCap q) ≫ Z ◁ f ≫ pairCap q := by
  rw [← comparison_cap p q, ← (rightDualIso p q).dagger_hom_eq_inv_of_isUnitary h,
    dagger_comp, dagger_whiskerRight, dagger_dagger, CategoryTheory.Category.assoc,
    whisker_exchange_assoc _ f, ← CategoryTheory.Category.assoc (_ ▷ X),
    ← comp_whiskerRight, h.hom_dagger_id, id_whiskerRight, CategoryTheory.Category.id_comp]

private theorem nested_caps (p : ExactPairing X Z) (q : ExactPairing Y W)
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    dagger (pairCap (nested p q)) ≫ (W ⊗ Z) ◁ f ≫ pairCap (nested p q) =
      dagger (pairCap q) ≫
        W ◁ (dagger (removeCap Y (pairCap p)) ≫ Z ◁ f ≫ removeCap Y (pairCap p)) ≫
        pairCap q := by
  rw [nested_cap]
  simp only [dagger_comp, dagger_associator_hom, dagger_whiskerLeft]
  monoidal

end

variable {C : UMTC.Category} {V J B : Obj C}

/-- Closing the first strand of a product leaves the scalar trace unchanged. -/
theorem left_trace (f : V ⊗ B ⟶ V ⊗ B) :
    qtrace (dagger (removeCap B (cap V)) ≫ dual V ◁ f ≫ removeCap B (cap V)) =
      qtrace f := by
  rw [qtrace_cap, qtrace_cap f]
  exact congrArg (fun g : unitObj C ⟶ unitObj C => entry g () ())
    ((compare_caps (dualPair (V ⊗ B)) _ (dualTensor_unitary V B) f).trans
      (nested_caps (dualPair V) (dualPair B) f)).symm

/-- Bending a leg is an isometry for the inner product defined by the quantum trace. -/
theorem rotate_trace (v w : J ⟶ V ⊗ B) :
    qtrace (dagger (rotate w) ≫ rotate v) = qtrace (v ≫ dagger w) := by
  rw [rotate, rotate, dagger_comp, dagger_whiskerLeft, CategoryTheory.Category.assoc,
    ← whiskerLeft_comp_assoc, left_trace, qtrace_cyclic]

end UMTC.Slide
