module

public import UMTC.Model.Associator
import UMTC.Model.Tree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Naturality of the associator

The three morphisms operate on the external summands.
The associator operates on the two intermediate fusion indices.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {X Y Z X' Y' Z' : Obj C}

theorem assocMap_naturality (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorMap (tensorMap f g) h ≫ assocMap X' Y' Z' =
      assocMap X Y Z ≫ tensorMap f (tensorMap g h) := by
  apply hom_ext
  intro p q
  rw [entry_comp, entry_comp]
  let L := fun x y z i j =>
    (if p.i = j then (if p.x.i = i then entry f p.x.x x * entry g p.x.y y else 0) *
      entry h p.y z else 0) *
    (if x = q.x ∧ y = q.y.x ∧ z = q.y.y then C.f i j q.y.i q.i else 0)
  let R := fun x y z i j =>
    (if p.x.x = x ∧ p.x.y = y ∧ p.y = z then C.f p.x.i p.i i j else 0) *
    (if j = q.i then entry f x q.x *
      (if i = q.y.i then entry g y q.y.x * entry h z q.y.y else 0) else 0)
  change (∑ u : Pair (tensor X' Y') Z', L u.x.x u.x.y u.y u.x.i u.i) =
    ∑ v : Pair X (tensor Y Z), R v.x v.y.x v.y.y v.y.i v.i
  rw [left_sum L, right_sum R]
  · simp only [L, R, ite_and, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.ite_sum_zero]
    ac_rfl
  · intro x y z i j hu
    have he := left_ne_zero_of_mul hu
    split at he
    · rename_i hxyz
      obtain ⟨rfl, rfl, rfl⟩ := hxyz
      obtain ⟨ha, hb, hc, _, hf, _⟩ := f_labels (C := C) he
      exact ⟨hb.symm.trans p.x.right, hc.symm.trans p.right, ha.symm.trans p.x.left, hf⟩
    · contradiction
  · intro x y z i j hu
    have he := right_ne_zero_of_mul hu
    split at he
    · rename_i hxyz
      obtain ⟨rfl, rfl, rfl⟩ := hxyz
      obtain ⟨ha, hb, hc, hd, _⟩ := f_labels (C := C) he
      exact ⟨ha.trans q.left, hb.trans q.y.left, hd, hc.trans q.y.right⟩
    · contradiction

end UMTC.Model
