module

public import UMTC.Model.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Orthogonal simple summands

The coordinate inclusions are mutually orthogonal isometries.
Their range projections resolve the identity of every object,
and compression to any pair of summands recovers a single matrix entry.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {X Y : Obj C}

instance simple_unique (C : UMTC.Category) (a : C.Label) : Unique (simple C a).ι :=
  inferInstanceAs (Unique Unit)

theorem entry_univ_sum {I : Type} [Fintype I] (f : I → (X ⟶ Y)) (x : X.ι) (y : Y.ι) :
    entry (∑ i, f i) x y = ∑ i, entry (f i) x y :=
  map_sum (AddMonoidHom.mk' (fun g : X ⟶ Y => entry g x y) (fun _ _ => rfl)) f _

/-- Inclusion of one summand in the orthogonal sum. -/
def incl (X : Obj C) (x : X.ι) : simple C (X.grade x) ⟶ X :=
  mkHom (fun _ y => if x = y then 1 else 0) (fun _ y h => by
    split at h
    · exact congrArg X.grade (by assumption)
    · contradiction)

theorem entry_incl (x y : X.ι) (u : (simple C (X.grade x)).ι) :
    entry (incl X x) u y = if x = y then 1 else 0 := rfl

theorem resolution (X : Obj C) :
    ∑ x, dagger (incl X x) ≫ incl X x = 𝟙 X := by
  apply hom_ext
  intro x y
  simp only [entry_univ_sum, entry_comp, entry_dagger, entry_incl, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, entry_id]
  simp

theorem simple_scalar {a : C.Label} (f : simple C a ⟶ simple C a) :
    f = entry f default default • 𝟙 (simple C a) := by
  apply hom_ext
  intro i j
  rw [Unique.eq_default i, Unique.eq_default j, entry_smul, entry_id, ite_eq_left rfl, mul_one]

theorem simple_ext {a b : C.Label} {f g : simple C a ⟶ simple C b}
    (h : entry f default default = entry g default default) : f = g := by
  apply hom_ext
  intro i j
  rw [Unique.eq_default i, Unique.eq_default j, h]

theorem simple_zero {a b : C.Label} (h : a ≠ b) (f : simple C a ⟶ simple C b) :
    f = 0 :=
  hom_ext fun i j => entry_eq_zero f (x := i) (y := j) h

theorem incl_self (X : Obj C) (x : X.ι) :
    incl X x ≫ dagger (incl X x) = 𝟙 (simple C (X.grade x)) := by
  apply simple_ext
  simp [entry_comp, entry_incl]

theorem incl_orthogonal {x y : X.ι} (h : x ≠ y) :
    incl X x ≫ dagger (incl X y) = 0 := by
  apply simple_ext
  simp [entry_comp, entry_incl, h]

theorem extract_entry (f : X ⟶ Y) (x : X.ι) (y : Y.ι) :
    entry (incl X x ≫ f ≫ dagger (incl Y y)) default default = entry f x y := by
  simp [entry_comp, entry_incl, ite_mul, mul_ite]

end UMTC.Model
