module

public import UMTC.Calculus.Definitions

/-!
# Elementary closed ribbon diagrams

The quantum trace of a vacuum projection counts copies of the tensor unit.
Rigidity turns this count on a cable ending in the dual of a simple object
into the multiplicity of that simple object on the remaining strands.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category}

theorem qtrace_vacuum (X : Obj C) :
    qtrace (vacuum X) = ∑ x, Tensor.delta (X.grade x) C.unit := by
  unfold qtrace
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : X.grade x = C.unit <;>
    simp [vacuum, Tensor.delta, h, C.coherent.modular.unit_dim]

/-- Count the copies of a simple object in a tensor product by its two inputs. -/
theorem multiplicity_tensor (X Y : Obj C) (c : C.Label) :
    (∑ p : Pair X Y, Tensor.delta (C.channel p.i).2.2 c) =
      ∑ x, ∑ y, (C.mult (X.grade x, Y.grade y, c) : ℂ) := by
  let f := fun (x : X.ι) (y : Y.ι) (i : C.Index) =>
    Tensor.delta (C.channel i) (X.grade x, Y.grade y, c)
  have hs (x : X.ι) (y : Y.ι) (i : C.Index) (h : f x y i ≠ 0) :
      (C.channel i).1 = X.grade x ∧ (C.channel i).2.1 = Y.grade y := by
    have he : C.channel i = (X.grade x, Y.grade y, c) :=
      by_contra fun hn => h (ite_eq_right hn)
    rw [he]
    exact ⟨rfl, rfl⟩
  trans ∑ p : Pair X Y, f p.x p.y p.i
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp [f, Tensor.delta, Prod.ext_iff, p.left, p.right]
  · rw [pair_sum f hs]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [f, Tensor.delta, Data.mult, Fintype.card_subtype]
    erw [Finset.sum_boole]
    congr!

theorem qtrace_vacuum_dual_simple (X : Obj C) (a : C.Label) :
    qtrace (vacuum (tensor X (dual (simple C a)))) =
      ∑ x, Tensor.delta (X.grade x) a := by
  rw [qtrace_vacuum]
  change (∑ p : Pair X (dual (simple C a)), Tensor.delta (C.channel p.i).2.2 C.unit) = _
  rw [multiplicity_tensor]
  change (∑ x, ∑ _ : Unit, (C.mult (X.grade x, C.duality.dual a, C.unit) : ℂ)) = _
  have inj : Function.Injective C.duality.dual :=
    Function.LeftInverse.injective C.coherent.ribbon.dual_dual
  simp [C.coherent.rigid, inj.eq_iff, Tensor.delta, eq_comm]

variable (C : UMTC.Category) (a b c : C.Label)

theorem qtrace_vacuum_one :
    qtrace (vacuum (simple C a)) = Tensor.delta C.unit a := by
  rw [qtrace_vacuum]
  change (∑ _ : Unit, Tensor.delta a C.unit) = _
  simp [Tensor.delta, eq_comm]

theorem qtrace_vacuum_two :
    qtrace (vacuum (two C a b)) = Tensor.delta a b := by
  rw [two, qtrace_vacuum_dual_simple]
  change (∑ _ : Unit, Tensor.delta a b) = _
  rw [Fintype.sum_unique]

theorem qtrace_vacuum_three :
    qtrace (vacuum (three C a b c)) = (C.mult (a, b, c) : ℂ) := by
  rw [three, qtrace_vacuum_dual_simple]
  change (∑ p : Pair (simple C a) (simple C b), Tensor.delta (C.channel p.i).2.2 c) = _
  rw [multiplicity_tensor]
  change (∑ _ : Unit, ∑ _ : Unit, (C.mult (a, b, c) : ℂ)) = _
  rw [Fintype.sum_unique, Fintype.sum_unique]

theorem qtrace_twist :
    qtrace (twistMap (simple C a)) = C.d a * C.twist a := by
  erw [qtrace_simple, entry_twistMap, ite_eq_left rfl]
  rfl

theorem qtrace_id_simple :
    qtrace (𝟙 (simple C a)) = C.d a := by
  erw [qtrace_simple, entry_id, ite_eq_left rfl, mul_one]

end UMTC.Model
