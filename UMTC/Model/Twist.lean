module

public import UMTC.Model.Monoidal
public import UMTC.Model.Relabel
public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The balanced structure on finite orthogonal sums

Each simple summand acquires its own twist phase.
The double braiding acts within each pair of summands, where balancing
reduces to the fusion-space equation for that pair of labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical MonoidalCategory

namespace UMTC.Model

variable {C B : UMTC.Category} {X Y : Obj C}

/-- A positive framing twist on every summand. -/
def twistMap (X : Obj C) : X ⟶ X :=
  mkHom (fun x y => if x = y then C.twist (X.grade x) else 0)
    (fun x y h => by
      split at h
      · exact congrArg X.grade (by assumption)
      · contradiction)

@[simp] theorem entry_twistMap (X : Obj C) (x y : X.ι) :
    entry (twistMap X) x y = if x = y then C.twist (X.grade x) else 0 := rfl

theorem twistMap_unitary (X : Obj C) : IsUnitary (twistMap X) := by
  rw [isUnitary_iff]
  constructor
  · apply hom_ext
    intro x y
    simp only [entry_comp, entry_dagger, entry_twistMap, entry_id, ite_mul, zero_mul,
      Fintype.sum_ite_eq]
    by_cases h : x = y
    · subst y; simp only [ite_true, C.coherent.ribbon.twist_unitary]
    · simp [h, Ne.symm h]
  · apply hom_ext
    intro x y
    simp only [entry_comp, entry_dagger, entry_twistMap, entry_id, mul_ite, mul_zero,
      Fintype.sum_ite_eq']
    by_cases h : x = y
    · subst y; simp only [ite_true, mul_comm (star _) _, C.coherent.ribbon.twist_unitary]
    · simp [h, Ne.symm h]

theorem twistMap_naturality (f : X ⟶ Y) : f ≫ twistMap Y = twistMap X ≫ f := by
  apply hom_ext
  intro x y
  simp only [entry_comp, entry_twistMap, ite_mul, zero_mul, mul_ite, mul_zero,
    Fintype.sum_ite_eq, Fintype.sum_ite_eq']
  by_cases h : entry f x y = 0
  · simp [h]
  rw [support h, mul_comm]

theorem twistMap_unit (C : UMTC.Category) : twistMap (unitObj C) = 𝟙 (unitObj C) := by
  apply hom_ext
  intro x y
  rw [entry_twistMap, entry_id]
  change (if x = y then C.twist C.unit else 0) = _
  rw [C.coherent.ribbon.twist_unit]

private theorem twistMap_tensor_entry (p q : Pair X Y) :
    entry (tensorMap (twistMap X) (twistMap Y)) p q =
    if p = q then C.twist (C.channel p.i).1 * C.twist (C.channel p.i).2.1 else 0 := by
  rw [entry_tensorMap, entry_twistMap, entry_twistMap, p.left, p.right]
  by_cases h : p = q
  · subst q; simp
  rw [ite_eq_right h]
  split_ifs <;> simp
  exact (h (Pair.ext (by assumption) (by assumption) (by assumption))).elim

theorem twistMap_tensor (X Y : Obj C) :
    twistMap (tensor X Y) =
    tensorMap (twistMap X) (twistMap Y) ≫ braidMap X Y ≫ braidMap Y X := by
  apply hom_ext
  intro p q
  rw [entry_twistMap, entry_comp]
  simp only [twistMap_tensor_entry, ite_mul, zero_mul, Fintype.sum_ite_eq]
  rw [entry_comp]
  erw [braidMap_sum_left p (fun y x i => if y = q.y ∧ x = q.x then C.r i q.i else 0)]
  simp only [mul_ite, mul_zero, ← Finset.ite_sum_zero]
  split
  · rename_i h
    subst q
    simp only [and_self, ite_true]
    rw [mul_comm, C.coherent.ribbon.balance]
    simp [Tensor.delta]
  · rename_i h
    split
    · rename_i he
      have hi : p.i ≠ q.i := fun e => h (Pair.ext he.2 he.1 e)
      rw [mul_comm, C.coherent.ribbon.balance]
      simp [Tensor.delta, hi]
    · simp

instance : BalancedCategory (Obj C) where
  twist := NatIso.ofComponents (fun X => unitaryIso (twistMap_unitary X))
    (fun f => twistMap_naturality f)
  twist_tensor := twistMap_tensor

theorem unitary_twist (X : Obj C) :
    IsUnitary (BalancedCategory.twist.hom.app X) := twistMap_unitary X

theorem relabel_twistMap (E : C.Equivalence B) (X : Obj C) :
    (relabel E).map (twistMap X) = twistMap ((relabel E).obj X) := by
  apply hom_ext
  intro x y
  change entry (twistMap X) x y = _
  erw [entry_twistMap, entry_twistMap, E.twist]
  rfl

theorem relabel_twist (E : C.Equivalence B) (X : Obj C) :
    (relabel E).map (BalancedCategory.twist.hom.app X) =
    BalancedCategory.twist.hom.app ((relabel E).obj X) :=
  relabel_twistMap E X

end UMTC.Model
