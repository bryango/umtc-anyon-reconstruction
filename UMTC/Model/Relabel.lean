module

public import UMTC.Model.Basic
public import TauCeti.CategoryTheory.Dagger.Functor
public import Mathlib.CategoryTheory.Equivalence

/-!
# Relabeling a finite orthogonal sum

A relabeling sends every copy of a simple object to the corresponding copy
of its image. In particular, it preserves the scalar entries of morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace UMTC.Model

variable {C B : UMTC.Category} (E : C.Equivalence B) {X Y : Obj C}

/-- The canonical functor for a bijection of the simple labels. -/
def regrade (e : C.Label ≃ B.Label) : Obj C ⥤ Obj B where
  obj X := ⟨X.ι, X.finite, e ∘ X.grade⟩
  map f := ⟨f.val, fun x y h => f.property x y (fun p => h (congrArg e p))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The underlying linear dagger functor on finite sums of simples. -/
def relabel : Obj C ⥤ Obj B := regrade E.label

@[simp] theorem entry_relabel (f : X ⟶ Y) (x : X.ι) (y : Y.ι) :
    entry ((relabel E).map f) x y = entry f x y := rfl

@[simp] theorem grade_relabel (X : Obj C) (x : X.ι) :
    ((relabel E).obj X).grade x = E.label (X.grade x) := rfl

@[simp] theorem relabel_simple (a : C.Label) :
    (relabel E).obj (simple C a) = simple B (E.label a) := rfl

instance : (relabel E).Additive where
  map_add := rfl

instance : (relabel E).Linear ℂ where
  map_smul _ _ := rfl

instance : (relabel E).PreservesDagger where
  map_dagger _ := rfl

/-- Relabeling is surjective even on the chosen presentations of the sums. -/
theorem relabel_surjective : Function.Surjective (relabel E).obj := by
  rintro ⟨ι, finite, grade⟩
  refine ⟨⟨ι, finite, E.label.symm ∘ grade⟩, ?_⟩
  change Obj.mk ι finite (E.label ∘ E.label.symm ∘ grade) = _
  rw [← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]

instance : (relabel E).IsEquivalence where
  faithful := by
    constructor
    intro X Y f g h
    apply hom_ext
    intro x y
    rw [← entry_relabel E, ← entry_relabel E g, h]
  full := by
    constructor
    intro X Y f
    exact ⟨⟨f.val, fun x y h => f.property x y (fun e => h (E.label.injective e))⟩, rfl⟩
  essSurj := (relabel E).essSurj_of_surj (relabel_surjective E)

end UMTC.Model
