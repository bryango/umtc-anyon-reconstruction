module

public import UMTC.Model.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tensoring finite orthogonal sums

A summand of a tensor product consists of a choice of summand in each
factor and one splitting index with those two inputs.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category}

/-- A summand of the tensor product, with its fusion vertex. -/
@[ext] structure Pair (X Y : Obj C) where
  x : X.ι
  y : Y.ι
  i : C.Index
  left : (C.channel i).1 = X.grade x
  right : (C.channel i).2.1 = Y.grade y

variable {X Y X' Y' X'' Y'' : Obj C}

def Pair.coords (p : Pair X Y) : X.ι × Y.ι × C.Index := (p.x, p.y, p.i)

theorem Pair.coords_injective : Function.Injective (Pair.coords (X := X) (Y := Y)) := by
  rintro p q h
  simp only [coords, Prod.mk.injEq] at h
  exact Pair.ext h.1 h.2.1 h.2.2

instance (X Y : Obj C) : Fintype (Pair X Y) :=
  Fintype.ofInjective Pair.coords Pair.coords_injective

abbrev tensor (X Y : Obj C) : Obj C where
  ι := Pair X Y
  finite := inferInstance
  grade p := (C.channel p.i).2.2

abbrev unitObj (C : UMTC.Category) : Obj C := simple C C.unit

theorem Pair.grade (p : Pair X Y) : (tensor X Y).grade p = (C.channel p.i).2.2 := rfl

/-- Replace the sum over valid splittings with an unrestricted sum of entries
that vanish off the indicated channels. -/
theorem pair_sum (g : X.ι → Y.ι → C.Index → ℂ)
    (h : ∀ x y i, g x y i ≠ 0 →
      (C.channel i).1 = X.grade x ∧ (C.channel i).2.1 = Y.grade y) :
    (∑ p : Pair X Y, g p.x p.y p.i) = ∑ x, ∑ y, ∑ i, g x y i := by
  simp_rw [← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective (Pair.coords (X := X) (Y := Y)) Pair.coords_injective
    (fun p => g p.x p.y p.i) (fun q => g q.1 q.2.1 q.2.2) ?_ (fun _ => rfl)
  rintro ⟨x, y, i⟩ hout
  by_contra he
  exact hout ⟨⟨x, y, i, (h x y i he).1, (h x y i he).2⟩, rfl⟩

/-- Tensor products act on the multiplicity spaces of the factors
and leave the splitting index unchanged. -/
def tensorMap (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' :=
  mkHom (fun (p : Pair X Y) (q : Pair X' Y') =>
    if p.i = q.i then entry f p.x q.x * entry g p.y q.y else 0)
    (fun p q h => by
      split at h
      · rename_i he
        exact congrArg (fun i => (C.channel i).2.2) he
      · exact (h rfl).elim)

@[simp] theorem entry_tensorMap (f : X ⟶ X') (g : Y ⟶ Y')
    (p : Pair X Y) (q : Pair X' Y') :
    entry (tensorMap f g) p q =
      if p.i = q.i then entry f p.x q.x * entry g p.y q.y else 0 := rfl

theorem tensorMap_id (X Y : Obj C) : tensorMap (𝟙 X) (𝟙 Y) = 𝟙 (tensor X Y) := by
  apply hom_ext
  intro p q
  rw [entry_tensorMap, entry_id, entry_id, entry_id]
  by_cases h : p = q
  · subst q; simp
  · rw [ite_eq_right h]
    split_ifs <;> simp
    exact h (Pair.ext (by assumption) (by assumption) (by assumption))

theorem tensorMap_comp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    tensorMap f g ≫ tensorMap f' g' = tensorMap (f ≫ f') (g ≫ g') := by
  apply hom_ext
  intro p q
  rw [entry_comp, entry_tensorMap, entry_comp, entry_comp]
  let k := fun x y i =>
    (if p.i = i then entry f p.x x * entry g p.y y else 0) *
    (if i = q.i then entry f' x q.x * entry g' y q.y else 0)
  change (∑ u : Pair X' Y', k u.x u.y u.i) = _
  rw [pair_sum k]
  · simp only [k, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mul_ite, mul_zero, ← Finset.ite_sum_zero, Finset.sum_mul_sum]
    split
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
    · rfl
  · intro x y i hi
    have h := left_ne_zero_of_mul hi
    change (if p.i = i then _ else _) ≠ (0 : ℂ) at h
    split at h
    · rename_i he
      subst i
      exact ⟨p.left.trans (support (left_ne_zero_of_mul h)),
        p.right.trans (support (right_ne_zero_of_mul h))⟩
    · contradiction

theorem tensorMap_dagger (f : X ⟶ X') (g : Y ⟶ Y') :
    dagger (tensorMap f g) = tensorMap (dagger f) (dagger g) := by
  apply hom_ext
  intro p q
  simp only [entry_dagger, entry_tensorMap, apply_ite star, star_zero, star_mul',
    eq_comm]

end UMTC.Model
