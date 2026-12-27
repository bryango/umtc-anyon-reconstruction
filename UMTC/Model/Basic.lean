module

public import UMTC.Presentation.Equivalence
public import TauCeti.CategoryTheory.Dagger.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The additive model of a finite unitary category

An object is a finite orthogonal sum of simple objects.
A morphism is a matrix with entries only between copies of the same simple.
Rows name source summands, so the first arrow is the left factor of a product.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical Matrix

namespace UMTC.Model

structure Obj (C : UMTC.Category) where
  ι : Type
  finite : Fintype ι
  grade : ι → C.Label

attribute [instance] Obj.finite

variable {C : UMTC.Category} {X Y Z : Obj C}

def simple (C : UMTC.Category) (a : C.Label) : Obj C :=
  ⟨Unit, inferInstance, fun _ => a⟩

/-- One copy of each simple object. -/
abbrev generator (C : UMTC.Category) : Obj C where
  ι := C.Label
  finite := inferInstance
  grade := id

def homSpace (X Y : Obj C) : Submodule ℂ (Matrix X.ι Y.ι ℂ) where
  carrier := { f | ∀ x y, X.grade x ≠ Y.grade y → f x y = 0 }
  zero_mem' := fun _ _ _ => rfl
  add_mem' {f g} hf hg x y h := by rw [Matrix.add_apply, hf x y h, hg x y h, zero_add]
  smul_mem' a f hf x y h := by rw [Matrix.smul_apply, hf x y h, smul_zero]

instance : CategoryTheory.Category (Obj C) where
  Hom X Y := ↥(homSpace X Y)
  id X := ⟨1, fun x y h => by
    rw [Matrix.one_apply, ite_eq_right (fun e => h (congrArg X.grade e))]⟩
  comp {X Y Z} f g := ⟨f.val * g.val, fun x z h => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases he : X.grade x = Y.grade y
    · rw [g.property y z (he ▸ h), mul_zero]
    · rw [f.property x y he, zero_mul]⟩
  id_comp f := Subtype.ext (Matrix.one_mul f.val)
  comp_id f := Subtype.ext (Matrix.mul_one f.val)
  assoc f g h := Subtype.ext (Matrix.mul_assoc f.val g.val h.val)

def entry (f : X ⟶ Y) (x : X.ι) (y : Y.ι) : ℂ := f.val x y

def mkHom (f : X.ι → Y.ι → ℂ)
    (h : ∀ x y, f x y ≠ 0 → X.grade x = Y.grade y) : X ⟶ Y :=
  ⟨Matrix.of f, fun x y hxy => by_contra fun hx => hxy (h x y hx)⟩

@[simp] theorem entry_mkHom (f : X.ι → Y.ι → ℂ) (h) (x : X.ι) (y : Y.ι) :
    entry (mkHom (X := X) (Y := Y) f h) x y = f x y := rfl

theorem support {f : X ⟶ Y} {x : X.ι} {y : Y.ι} (h : entry f x y ≠ 0) :
    X.grade x = Y.grade y := by_contra fun e => h (f.property x y e)

theorem entry_eq_zero (f : X ⟶ Y) {x : X.ι} {y : Y.ι} (h : X.grade x ≠ Y.grade y) :
    entry f x y = 0 := f.property x y h

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ x y, entry f x y = entry g x y) : f = g :=
  Subtype.ext (Matrix.ext h)

@[simp] theorem entry_id (X : Obj C) (x y : X.ι) :
    entry (𝟙 X) x y = if x = y then 1 else 0 := Matrix.one_apply

theorem entry_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.ι) (z : Z.ι) :
    entry (f ≫ g) x z = ∑ y : Y.ι, entry f x y * entry g y z :=
  Matrix.mul_apply

instance : Preadditive (Obj C) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(homSpace X Y))
  add_comp _ _ _ f g h := Subtype.ext (Matrix.add_mul f.val g.val h.val)
  comp_add _ _ _ f g h := Subtype.ext (Matrix.mul_add f.val g.val h.val)

instance : Linear ℂ (Obj C) where
  homModule X Y := inferInstanceAs (Module ℂ ↥(homSpace X Y))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.smul_mul r f.val g.val)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.mul_smul f.val r g.val)

@[simp] theorem entry_zero (x : X.ι) (y : Y.ι) : entry (0 : X ⟶ Y) x y = 0 := rfl

@[simp] theorem entry_add (f g : X ⟶ Y) (x : X.ι) (y : Y.ι) :
    entry (f + g) x y = entry f x y + entry g x y := rfl

@[simp] theorem entry_smul (r : ℂ) (f : X ⟶ Y) (x : X.ι) (y : Y.ι) :
    entry (r • f) x y = r * entry f x y := rfl

instance : DaggerCategory (Obj C) where
  dagger f := ⟨f.valᴴ, fun x y h => by
    rw [Matrix.conjTranspose_apply, f.property y x (Ne.symm h), star_zero]⟩
  dagger_id _ := Subtype.ext Matrix.conjTranspose_one
  dagger_comp f g := Subtype.ext (Matrix.conjTranspose_mul f.val g.val)
  dagger_dagger f := Subtype.ext (Matrix.conjTranspose_conjTranspose f.val)

@[simp] theorem entry_dagger (f : X ⟶ Y) (y : Y.ι) (x : X.ι) :
    entry (dagger f) y x = star (entry f x y) := rfl

instance : DaggerPreadditive (Obj C) where
  dagger_add f g := Subtype.ext (Matrix.conjTranspose_add f.val g.val)

instance : DaggerLinear ℂ (Obj C) where
  dagger_smul r f := Subtype.ext (Matrix.conjTranspose_smul r f.val)

end UMTC.Model
