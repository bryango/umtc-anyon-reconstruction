module

public import UMTC.Model.Ribbon
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Local operators in the ribbon calculus

All vector spaces below are morphism spaces in the additive category.
The splitting labeled by an index in a different channel is the zero arrow.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category}

/-- Quantum trace in the basis of simple summands. -/
def qtrace {X : Obj C} (f : X ⟶ X) : ℂ :=
  ∑ x, C.d (X.grade x) * entry f x x

/-- A scalar operator on each isotypic summand. -/
def central (X : Obj C) (f : C.Label → ℂ) : X ⟶ X :=
  mkHom (fun x y => if x = y then f (X.grade x) else 0)
    (fun _ _ h => by split at h; · exact congrArg X.grade (by assumption)
                     · contradiction)

@[simp] theorem entry_central (X : Obj C) (f : C.Label → ℂ) (x y : X.ι) :
    entry (central X f) x y = if x = y then f (X.grade x) else 0 := rfl

def vacuum (X : Obj C) : X ⟶ X :=
  central X (fun a => if a = C.unit then 1 else 0)

/-- The simple meridian acts on each charge by its Hopf eigenvalue. -/
def encircle (X : Obj C) (s : C.Label) : X ⟶ X := central X (C.loop s)

/-- Normalized Kirby meridian around a cable. -/
def kirbyMap (X : Obj C) : X ⟶ X := ∑ s, (C.d s / C.D) • encircle X s

/-- Operator obtained by inserting a pair of adjoint coupons. -/
def rankOne {X : Obj C} (w : unitObj C ⟶ X) : X ⟶ X := dagger w ≫ w

abbrev two (C : UMTC.Category) (a b : C.Label) :=
  tensor (simple C a) (dual (simple C b))

abbrev three (C : UMTC.Category) (a b c : C.Label) :=
  tensor (tensor (simple C a) (simple C b)) (dual (simple C c))

def splitMap (C : UMTC.Category) (a b c : C.Label) (i : C.Index) :
    simple C c ⟶ tensor (simple C a) (simple C b) :=
  mkHom (fun _ (p : Pair (simple C a) (simple C b)) =>
    if p.i = i ∧ (C.channel i).2.2 = c then 1 else 0)
    (fun _ p h => by
      split at h
      · rename_i he
        rw [Pair.grade, he.1, he.2]; rfl
      · contradiction)

@[simp] theorem entry_splitMap (C : UMTC.Category) (a b c : C.Label) (i : C.Index)
    (u : (simple C c).ι) (p : Pair (simple C a) (simple C b)) :
    entry (splitMap C a b c i) u p =
      if p.i = i ∧ (C.channel i).2.2 = c then 1 else 0 := rfl

/-- Bend the output of a splitting using the standard cup. -/
def bent (C : UMTC.Category) (a b c : C.Label) (i : C.Index) :
    unitObj C ⟶ three C a b c :=
  cup (simple C c) ≫ tensorMap (splitMap C a b c i) (𝟙 (dual (simple C c)))

def leftSplit (C : UMTC.Category) (a b c d e : C.Label) (i j : C.Index) :
    simple C d ⟶ tensor (tensor (simple C a) (simple C b)) (simple C c) :=
  splitMap C e c d j ≫ tensorMap (splitMap C a b e i) (𝟙 (simple C c))

def rightSplit (C : UMTC.Category) (a b c d f : C.Label) (i j : C.Index) :
    simple C d ⟶ tensor (simple C a) (tensor (simple C b) (simple C c)) :=
  splitMap C a f d j ≫ tensorMap (𝟙 (simple C a)) (splitMap C b c f i)

/-- Matrix entries represented by closed, unnormalized trivalent ribbon graphs. -/
def graphValue (C : UMTC.Category) :
    (t : Block C.Label) → Tensor C.Index t.arity t.arity
  | .metric a b c, i, j =>
    qtrace (splitMap C a b c (i (0 : Fin 1)) ≫ dagger (splitMap C a b c (j (0 : Fin 1))))
  | .braid a b c, i, j =>
    qtrace (splitMap C a b c (i (0 : Fin 1)) ≫ braidMap (simple C a) (simple C b) ≫
      dagger (splitMap C b a c (j (0 : Fin 1))))
  | .assoc a b c d e f, i, j =>
    qtrace (leftSplit C a b c d e (i (0 : Fin 2)) (i (1 : Fin 2)) ≫
      assocMap (simple C a) (simple C b) (simple C c) ≫
      dagger (rightSplit C a b c d f (j (0 : Fin 2)) (j (1 : Fin 2))))

/-- The entries of a finite sum of morphisms, evaluated in the chosen bases. -/
theorem entry_sum {X Y : Obj C} {I : Type} (s : Finset I)
    (f : I → (X ⟶ Y)) (x : X.ι) (y : Y.ι) :
    entry (∑ i ∈ s, f i) x y = ∑ i ∈ s, entry (f i) x y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, entry_add, ih]

theorem qtrace_simple {a : C.Label} (f : simple C a ⟶ simple C a) :
    qtrace f = C.d a * entry f () () := by
  change (∑ x : Unit, C.d a * entry f x x) = _
  rw [Fintype.sum_unique]

theorem kirbyMap_eq (X : Obj C) : kirbyMap X = C.D • vacuum X := by
  apply hom_ext
  intro x y
  rw [kirbyMap, entry_sum, entry_smul, vacuum, entry_central]
  simp only [encircle, entry_smul, entry_central]
  by_cases he : x = y
  · simp only [he, ite_true]
    rw [← Data.kirby, C.kirby_eq C.coherent.modular]
    split <;> simp
  · simp [he]

end UMTC.Model
