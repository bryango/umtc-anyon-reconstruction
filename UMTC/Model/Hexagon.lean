module

public import UMTC.Model.Braid
public import UMTC.Model.AssocUnitary
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The two hexagons on the additive model

The first hexagon moves one strand past a pair of strands.
Both paths have the same permutation of the external summands,
so a matrix element reduces to the hexagon on the three simple labels.
Applying this argument to the opposite braiding gives the second hexagon.
-/

public section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {X Y Z : Obj C}

section Crossing

variable (r : C.Index → C.Index → ℂ)
    (b : ∀ X Y : Obj C, tensor X Y ⟶ tensor Y X)
    (hb : ∀ {X Y : Obj C} (p : Pair X Y) (q : Pair Y X),
      entry (b X Y) p q = if p.x = q.y ∧ p.y = q.x then r p.i q.i else 0)
    (hr : ∀ {i j}, r i j ≠ 0 → (C.channel i).1 = (C.channel j).2.1 ∧
      (C.channel i).2.1 = (C.channel j).1 ∧ (C.channel i).2.2 = (C.channel j).2.2)

include hb hr in
private theorem cross_assoc (p : Pair X (tensor Y Z)) (q : Pair Y (tensor Z X)) :
    entry (b X (tensor Y Z) ≫ assocMap Y Z X) p q =
    if p.x = q.y.y ∧ p.y.x = q.x ∧ p.y.y = q.y.x
    then ∑ u, r p.i u * C.f p.y.i u q.y.i q.i
    else 0 := by
  rw [entry_comp]
  let k := fun (w : Pair Y Z) (x : X.ι) u =>
    (if p.x = x ∧ p.y = w then r p.i u else 0) *
    (if w.x = q.x ∧ w.y = q.y.x ∧ x = q.y.y then C.f w.i u q.y.i q.i else 0)
  simp only [hb, entry_assocMap]
  change (∑ v : Pair (tensor Y Z) X, k v.x v.y v.i) = _
  rw [pair_sum (X := tensor Y Z) (Y := X) k]
  · rw [Finset.sum_eq_single p.y]
    · rw [Finset.sum_eq_single p.x]
      · simp only [k, and_self, ite_true, mul_ite, mul_zero, ← Finset.ite_sum_zero]
        simp only [and_comm, and_left_comm]
      · intro x _ hx
        simp [k, Ne.symm hx]
      · simp
    · intro w _ hw
      simp [k, Ne.symm hw]
    · simp
  · intro w x i hi
    have h := left_ne_zero_of_mul hi
    split at h
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨ha, hb, _⟩ := hr h
      exact ⟨hb.symm.trans p.right, ha.symm.trans p.left⟩
    · contradiction

include hb in
private theorem assoc_cross (p : Pair (tensor Y X) Z) (q : Pair Y (tensor Z X)) :
    entry (assocMap Y X Z ≫ tensorMap (𝟙 Y) (b X Z)) p q =
    if p.x.y = q.y.y ∧ p.x.x = q.x ∧ p.y = q.y.x
    then ∑ w, C.f p.x.i p.i w q.i * r w q.y.i
    else 0 := by
  rw [entry_comp]
  simp only [entry_tensorMap, entry_id, hb]
  rw [assocMap_row_sum p (fun y x z w j =>
    if j = q.i then (if y = q.x then (1 : ℂ) else 0) *
        (if x = q.y.y ∧ z = q.y.x then r w q.y.i else 0)
    else 0)]
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq', ite_mul, one_mul, zero_mul,
    ← Finset.ite_sum_zero]
  split_ifs <;> grind

include hb hr in
private theorem left_crossing_sum (p : Pair (tensor X Y) Z)
    (g : Y.ι → X.ι → Z.ι → C.Index → C.Index → ℂ) :
    (∑ a : Pair (tensor Y X) Z,
      entry (tensorMap (b X Y) (𝟙 Z)) p a * g a.x.x a.x.y a.y a.x.i a.i) =
    ∑ v, r p.x.i v * g p.x.y p.x.x p.y v p.i := by
  let k := fun y x z i j =>
    (if p.i = j then (if p.x.x = x ∧ p.x.y = y then r p.x.i i else 0) *
      (if p.y = z then (1 : ℂ) else 0) else 0) * g y x z i j
  simp only [entry_tensorMap, hb, entry_id]
  change (∑ a : Pair (tensor Y X) Z, k a.x.x a.x.y a.y a.x.i a.i) = _
  rw [left_sum k]
  · rw [Finset.sum_eq_single p.x.y]
    · rw [Finset.sum_eq_single p.x.x]
      · rw [Finset.sum_eq_single p.y]
        · simp [k, ite_mul]
        · intro z _ hz
          simp [k, Ne.symm hz]
        · simp
      · intro x _ hx
        simp [k, Ne.symm hx]
      · simp
    · intro y _ hy
      simp [k, Ne.symm hy]
    · simp
  · intro y x z i j hij
    have h := left_ne_zero_of_mul hij
    split at h
    · rename_i he
      subst j
      have h1 := left_ne_zero_of_mul h
      have h2 := right_ne_zero_of_mul h
      split at h1
      · rename_i hxy
        obtain ⟨rfl, rfl⟩ := hxy
        split at h2
        · rename_i hz
          subst z
          obtain ⟨ha, hb, hc⟩ := hr h1
          exact ⟨hb.symm.trans p.x.right, ha.symm.trans p.x.left, p.left.trans hc, p.right⟩
        · contradiction
      · contradiction
    · contradiction

include hb hr in
private theorem hexagon_of_entries (hh : C.Hexagon r) (X Y Z : Obj C) :
    assocMap X Y Z ≫ b X (tensor Y Z) ≫ assocMap Y Z X =
    tensorMap (b X Y) (𝟙 Z) ≫ assocMap Y X Z ≫ tensorMap (𝟙 Y) (b X Z) := by
  apply hom_ext
  intro p q
  rw [entry_comp, entry_comp]
  simp only [cross_assoc r b hb hr, assoc_cross r b hb]
  rw [assocMap_row_sum p (fun x y z i j =>
        if x = q.y.y ∧ y = q.x ∧ z = q.y.x then ∑ u, r j u * C.f i u q.y.i q.i else 0),
    left_crossing_sum r b hb hr p (fun y x z v j =>
        if x = q.y.y ∧ y = q.x ∧ z = q.y.x then ∑ w, C.f v j w q.i * r w q.y.i else 0)]
  simp only [mul_ite, mul_zero, ← Finset.ite_sum_zero, Finset.mul_sum, ← mul_assoc,
    hh p.x.i p.i q.y.i q.i]

end Crossing

theorem hexagon_forward (X Y Z : Obj C) :
    assocMap X Y Z ≫ braidMap X (tensor Y Z) ≫ assocMap Y Z X =
    tensorMap (braidMap X Y) (𝟙 Z) ≫ assocMap Y X Z ≫ tensorMap (𝟙 Y) (braidMap X Z) := by
  apply hexagon_of_entries C.r braidMap entry_braidMap _ C.coherent.hexagon
  intro i j h
  obtain ⟨a, b, c, hi, hj⟩ := C.r_support h
  simp [hi, hj]

theorem hexagon_reverse (X Y Z : Obj C) :
    dagger (assocMap X Y Z) ≫ braidMap (tensor X Y) Z ≫ dagger (assocMap Z X Y) =
    tensorMap (𝟙 X) (braidMap Y Z) ≫ dagger (assocMap X Z Y) ≫
      tensorMap (braidMap X Z) (𝟙 Y) := by
  let r := fun i j => star (C.r j i)
  let b := fun X Y : Obj C => dagger (braidMap Y X)
  have hb {X Y : Obj C} (p : Pair X Y) (q : Pair Y X) :
      entry (b X Y) p q = if p.x = q.y ∧ p.y = q.x then r p.i q.i else 0 := by
    simp only [b, r, entry_dagger, entry_braidMap, apply_ite star, star_zero,
      and_comm, eq_comm]
  have hr {i j} (h : r i j ≠ 0) : (C.channel i).1 = (C.channel j).2.1 ∧
      (C.channel i).2.1 = (C.channel j).1 ∧ (C.channel i).2.2 = (C.channel j).2.2 := by
    obtain ⟨a, b, c, hj, hi⟩ := C.r_support (show C.r j i ≠ 0 from by simpa [r] using h)
    simp [hi, hj]
  have h := congrArg dagger (hexagon_of_entries r b hb hr C.coherent.hexagon_inv Z X Y)
  simpa only [b, dagger_comp, tensorMap_dagger, dagger_id, dagger_dagger,
    CategoryTheory.Category.assoc] using h

end UMTC.Model
