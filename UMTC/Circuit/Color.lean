module

public import UMTC.Circuit.Raw
public import UMTC.Model.Summands

/-!
# Simple inputs within a tensor word

Each port can have its own color, including different occurrences of
the same name. Their tensor of inclusions is the color projector's isometry.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical
open UMTC.Model

namespace UMTC.Circuit.Tree

variable {A : Type}

def tinted (C : UMTC.Category) : (X : Tree A) → (X.Port → C.Label) → Obj C
  | .empty, _ => 𝟙_ (Obj C)
  | .leaf _, x => simple C (x ())
  | .pair X Y, x => tinted C X (x ∘ Sum.inl) ⊗ tinted C Y (x ∘ Sum.inr)

def includeColor (C : UMTC.Category) :
    (X : Tree A) → (x : X.Port → C.Label) → (X.tinted C x ⟶ X.full C)
  | .empty, _ => 𝟙 _
  | .leaf _, x => incl (generator C) (x ())
  | .pair X Y, x => includeColor C X (x ∘ Sum.inl) ⊗ₘ includeColor C Y (x ∘ Sum.inr)

theorem includeColor_self (C : UMTC.Category) (X : Tree A) (x : X.Port → C.Label) :
    X.includeColor C x ≫ dagger (X.includeColor C x) = 𝟙 _ := by
  induction X with
  | empty => erw [includeColor, dagger_id, CategoryTheory.Category.id_comp]
  | leaf => exact incl_self _ _
  | pair X Y ih jh =>
    erw [includeColor, dagger_tensorHom, tensorHom_comp_tensorHom, ih, jh, id_tensorHom_id]
    rfl

theorem incl_color (C : UMTC.Category) (a : C.Label) :
    dagger (incl (generator C) a) ≫ incl (generator C) a =
      central (generator C) (fun b => Tensor.delta b a) := by
  apply hom_ext
  intro x y
  simp only [entry_comp, Fintype.sum_unique, entry_dagger, entry_incl, entry_central,
    apply_ite star, star_zero, star_one, Tensor.delta]
  by_cases h : x = y
  · subst y
    by_cases he : a = x <;> simp [he, eq_comm]
  · by_cases he : a = x
    · subst a
      simp [h]
    · simp [h, he]

theorem includeColor_dagger (C : UMTC.Category) (X : Tree A) (x : X.Port → C.Label) :
    dagger (X.includeColor C x) ≫ X.includeColor C x = X.color C x := by
  induction X with
  | empty =>
    erw [includeColor, dagger_id, CategoryTheory.Category.id_comp, color]
    rfl
  | leaf => exact incl_color _ _
  | pair X Y ih jh =>
    erw [includeColor, color, dagger_tensorHom, tensorHom_comp_tensorHom, ih, jh]

end UMTC.Circuit.Tree
