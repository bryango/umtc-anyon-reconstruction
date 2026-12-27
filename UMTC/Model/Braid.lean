module

public import UMTC.Model.Tensor
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The braiding on orthogonal sums

The braiding interchanges the two external summands.
Within each pair of summands its entries are the corresponding R-matrix.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC

/-- A nonzero braiding entry interchanges its inputs and preserves its output. -/
theorem Data.r_support (C : Data) {i j : C.Index} (h : C.r i j ≠ 0) :
    ∃ a b c : C.Label, C.channel i = (a, b, c) ∧ C.channel j = (b, a, c) := by
  have eval (s : (Fin 3 → C.Label) → (Fin 1 → C.Index) → (Fin 1 → C.Index) → ℂ) :
      (∑ x, s x) ![i] ![j] = ∑ x, s x ![i] ![j] := by
    simp only [Finset.sum_apply]
  have hs : C.r i j = ∑ x : Fin 3 → C.Label,
      C.tensors id (.braid (x 0) (x 1) (x 2)) ![i] ![j] :=
    eval (fun x => C.tensors id (.braid (x 0) (x 1) (x 2)))
  rw [hs] at h
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  unfold Data.tensors at hx
  split at hx
  · rename_i hc
    exact ⟨x 0, x 1, x 2, hc.1 (0 : Fin 1), hc.2 (0 : Fin 1)⟩
  · exact (hx rfl).elim

namespace Model

variable {C : UMTC.Category} {X Y X' Y' : Obj C}

def braidMap (X Y : Obj C) : tensor X Y ⟶ tensor Y X :=
  mkHom (fun (p : Pair X Y) (q : Pair Y X) =>
    if p.x = q.y ∧ p.y = q.x then C.r p.i q.i else 0)
    (fun p q h => by
      split at h
      · obtain ⟨a, b, c, hp, hq⟩ := C.r_support h
        rw [Pair.grade, Pair.grade, hp, hq]
      · contradiction)

@[simp] theorem entry_braidMap (p : Pair X Y) (q : Pair Y X) :
    entry (braidMap X Y) p q =
      if p.x = q.y ∧ p.y = q.x then C.r p.i q.i else 0 := rfl

/-- Only the splitting index is summed at the outgoing end of a crossing. -/
theorem braidMap_sum_left (p : Pair X Y) (f : Y.ι → X.ι → C.Index → ℂ) :
    (∑ q : Pair Y X, entry (braidMap X Y) p q * f q.x q.y q.i) =
      ∑ i, C.r p.i i * f p.y p.x i := by
  let k := fun x y i => (if p.x = y ∧ p.y = x then C.r p.i i else 0) * f x y i
  change (∑ q : Pair Y X, k q.x q.y q.i) = _
  rw [pair_sum k]
  · simp only [k, ite_mul, zero_mul, ite_and, ← Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    simp
  · intro x y i hi
    have h := left_ne_zero_of_mul hi
    change (if p.x = y ∧ p.y = x then C.r p.i i else 0) ≠ 0 at h
    split at h
    · rename_i hxy
      obtain ⟨a, b, c, hp, hi⟩ := C.r_support h
      rw [← hxy.1, ← hxy.2, ← p.left, ← p.right, hp, hi]
      exact ⟨rfl, rfl⟩
    · contradiction

/-- Only the splitting index is summed at the incoming end of a crossing. -/
theorem braidMap_sum_right (q : Pair Y X) (f : X.ι → Y.ι → C.Index → ℂ) :
    (∑ p : Pair X Y, f p.x p.y p.i * entry (braidMap X Y) p q) =
      ∑ i, f q.y q.x i * C.r i q.i := by
  let k := fun x y i => f x y i * (if x = q.y ∧ y = q.x then C.r i q.i else 0)
  change (∑ p : Pair X Y, k p.x p.y p.i) = _
  rw [pair_sum k]
  · simp only [k, mul_ite, mul_zero, ite_and, ← Finset.ite_sum_zero]
    simp
  · intro x y i hi
    have h := right_ne_zero_of_mul hi
    change (if x = q.y ∧ y = q.x then C.r i q.i else 0) ≠ 0 at h
    split at h
    · rename_i hxy
      obtain ⟨a, b, c, hi, hq⟩ := C.r_support h
      rw [hxy.1, hxy.2, ← q.left, ← q.right, hq, hi]
      exact ⟨rfl, rfl⟩
    · contradiction

theorem braidMap_unitary (X Y : Obj C) : TauCeti.IsUnitary (braidMap X Y) := by
  rw [isUnitary_iff]
  constructor
  · apply hom_ext
    intro p q
    rw [entry_comp, entry_id]
    erw [braidMap_sum_left p (fun x y i => star (if q.x = y ∧ q.y = x then C.r q.i i else 0))]
    simp only [apply_ite star, star_zero, mul_ite, mul_zero, ← Finset.ite_sum_zero,
      C.coherent.moves.braid.1, Tensor.delta]
    by_cases h : p = q
    · subst q; simp
    rw [ite_eq_right h]
    split_ifs <;> try rfl
    rename_i he hi
    exact (h (Pair.ext he.1.symm he.2.symm hi)).elim
  · apply hom_ext
    intro p q
    rw [entry_comp, entry_id]
    erw [braidMap_sum_right q (fun x y i => star (if x = p.y ∧ y = p.x then C.r i p.i else 0))]
    simp only [apply_ite star, star_zero, ite_mul, zero_mul, ← Finset.ite_sum_zero,
      mul_comm (star _) _, C.coherent.moves.braid.2, Tensor.delta]
    by_cases h : p = q
    · subst q; simp
    rw [ite_eq_right h]
    split_ifs <;> try rfl
    rename_i he hi
    exact (h (Pair.ext he.2.symm he.1.symm hi.symm)).elim

theorem braidMap_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap f g ≫ braidMap X' Y' = braidMap X Y ≫ tensorMap g f := by
  apply hom_ext
  intro p q
  rw [entry_comp, entry_comp]
  simp only [entry_tensorMap]
  rw [braidMap_sum_right q (fun x y i => if p.i = i then entry f p.x x * entry g p.y y else 0),
    braidMap_sum_left p (fun x y i => if i = q.i then entry g x q.x * entry f y q.y else 0)]
  simp [mul_ite, mul_comm]

end Model

end UMTC
