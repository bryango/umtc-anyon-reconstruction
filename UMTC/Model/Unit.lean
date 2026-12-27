module

public import UMTC.Model.Tensor
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The unit constraints

For each simple label there is a unique splitting with that label and the unit
as inputs. Forgetting the splitting and the unit summand is a bijection.
The resulting permutation matrices are the two unitors.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {X Y : Obj C}

instance unitSubsingleton (C : UMTC.Category) : Subsingleton (unitObj C).ι :=
  inferInstanceAs (Subsingleton Unit)

private theorem unique_vertex {a b c : C.Label} {i j : C.Index}
    (hi : (C.channel i).1 = a) (hi' : (C.channel i).2.1 = b)
    (hj : C.channel j = (a, b, c))
    (hm : ∀ d, C.mult (a, b, d) = if c = d then 1 else 0) : i = j := by
  have hp : 0 < C.mult (a, b, (C.channel i).2.2) :=
    Fintype.card_pos_iff.mpr ⟨i, Prod.ext hi (Prod.ext hi' rfl)⟩
  rw [hm] at hp
  split at hp
  · rename_i h
    have hs : Subsingleton {k : C.Index // C.channel k = (a, b, c)} :=
      Fintype.card_le_one_iff_subsingleton.mp (by
        change C.mult (a, b, c) ≤ 1
        rw [hm, ite_eq_left rfl])
    exact congrArg Subtype.val
      (hs.elim ⟨i, Prod.ext hi (Prod.ext hi' h.symm)⟩ ⟨j, hj⟩)
  · exact (lt_irrefl _ hp).elim

theorem Pair.i_left (p : Pair (unitObj C) X) : p.i = C.duality.left (X.grade p.y) :=
  unique_vertex p.left p.right (C.coherent.left _) (C.coherent.modular.left_unit _)

theorem Pair.i_right (p : Pair X (unitObj C)) : p.i = C.duality.right (X.grade p.x) :=
  unique_vertex p.left p.right (C.coherent.right _) (C.coherent.right_unit _)

def leftEquiv (X : Obj C) : Pair (unitObj C) X ≃ X.ι where
  toFun p := p.y
  invFun x := ⟨(), x, C.duality.left (X.grade x), by rw [C.coherent.left]; rfl,
    by rw [C.coherent.left]⟩
  left_inv p := Pair.ext (Subsingleton.elim _ _) rfl p.i_left.symm
  right_inv _ := rfl

def rightEquiv (X : Obj C) : Pair X (unitObj C) ≃ X.ι where
  toFun p := p.x
  invFun x := ⟨x, (), C.duality.right (X.grade x), by rw [C.coherent.right],
    by rw [C.coherent.right]; rfl⟩
  left_inv p := Pair.ext rfl (Subsingleton.elim _ _) p.i_right.symm
  right_inv _ := rfl

def permMap (e : X.ι ≃ Y.ι) (h : ∀ i, X.grade i = Y.grade (e i)) : X ⟶ Y :=
  mkHom (fun i j => if e i = j then 1 else 0) (by
    intro i j he
    split at he
    · subst j; exact h i
    · contradiction)

theorem permMap_unitary (e : X.ι ≃ Y.ι) (h : ∀ i, X.grade i = Y.grade (e i)) :
    IsUnitary (permMap (X := X) (Y := Y) e h) := by
  rw [isUnitary_iff]
  constructor
  · apply hom_ext
    intro i j
    simp [entry_comp, permMap, apply_ite star]
  · apply hom_ext
    intro i j
    rw [entry_comp, ← e.symm.sum_comp]
    simp [permMap, apply_ite star]
    simp only [eq_comm]

def leftMap (X : Obj C) : tensor (unitObj C) X ⟶ X :=
  permMap (leftEquiv X) (fun p => by rw [Pair.grade, p.i_left, C.coherent.left]; rfl)

def rightMap (X : Obj C) : tensor X (unitObj C) ⟶ X :=
  permMap (rightEquiv X) (fun p => by rw [Pair.grade, p.i_right, C.coherent.right]; rfl)

@[simp] theorem entry_leftMap (X : Obj C) (p : Pair (unitObj C) X) (x : X.ι) :
    entry (leftMap X) p x = if p.y = x then 1 else 0 := rfl

@[simp] theorem entry_rightMap (X : Obj C) (p : Pair X (unitObj C)) (x : X.ι) :
    entry (rightMap X) p x = if p.x = x then 1 else 0 := rfl

theorem leftMap_unitary (X : Obj C) : IsUnitary (leftMap X) := permMap_unitary _ _
theorem rightMap_unitary (X : Obj C) : IsUnitary (rightMap X) := permMap_unitary _ _

@[simp] theorem entry_unit_id (C : UMTC.Category) (x y : (unitObj C).ι) :
    entry (𝟙 (unitObj C)) x y = 1 := by rw [entry_id, ite_eq_left (Subsingleton.elim _ _)]

theorem leftMap_naturality (f : X ⟶ Y) :
    tensorMap (𝟙 (unitObj C)) f ≫ leftMap Y = leftMap X ≫ f := by
  apply hom_ext
  intro p y
  rw [entry_comp, ← (leftEquiv Y).symm.sum_comp, entry_comp]
  simp [leftEquiv, Subsingleton.elim p.x (), mul_ite, ite_mul, p.i_left]
  by_cases h : entry f p.y y = 0
  · simp [h]
  · simp [support h, entry_unit_id C () ()]

theorem rightMap_naturality (f : X ⟶ Y) :
    tensorMap f (𝟙 (unitObj C)) ≫ rightMap Y = rightMap X ≫ f := by
  apply hom_ext
  intro p y
  rw [entry_comp, ← (rightEquiv Y).symm.sum_comp, entry_comp]
  simp [rightEquiv, Subsingleton.elim p.y (), mul_ite, ite_mul, p.i_right]
  by_cases h : entry f p.x y = 0
  · simp [h]
  · simp [support h, entry_unit_id C () ()]

end UMTC.Model
