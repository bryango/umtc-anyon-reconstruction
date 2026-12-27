module

public import UMTC.Calculus.Cable
import UMTC.Calculus.Elementary
import UMTC.Calculus.Graphs
import UMTC.Surgery.Cut
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Evaluating the separated pieces

The trace of every elementary graph contributes its output dimension.
Adjoints give conjugate entries with the same real dimension.
Summing the basis at both ends of each tube then gives the network evaluation.
-/

public section

open scoped Classical

namespace UMTC

variable {A : Type} (C : UMTC.Category) (ρ : A → C.Label)

namespace Model

theorem graphAt_eq (t : Block A) (i j : Fin t.arity → C.Index) :
    graphAt C ρ t i j = C.d (ρ t.output) * C.tensors ρ t i j := by
  cases t <;> simp only [graphAt] <;> erw [graphValue_eq] <;>
    simp only [Block.output, Data.tensors, Block.positive, Block.negative,
      Data.raw, apply_ite (Channel.map _)] <;> rfl

theorem graphAt_double_eq (t : Block.Signed A)
    (i : Fin ((Block.sig A).signed.pos t) → C.Index)
    (j : Fin ((Block.sig A).signed.neg t) → C.Index) :
    (Block.sig A).double (graphAt C ρ) t i j =
      C.d (ρ t.1.output) * (Block.sig A).double (C.tensors ρ) t i j := by
  rcases t with ⟨t, _ | _⟩
  · exact graphAt_eq C ρ t i j
  · change star (graphAt C ρ t j i) = C.d (ρ t.output) * star (C.tensors ρ t j i)
    erw [graphAt_eq, star_mul']
    simp [Data.d, Complex.star_def]

end Model

namespace Piece

open Model

/-- Separating every connecting tube and summing the local splittings
recovers the evaluation of the colored piece. -/
theorem expand (p : Piece A) :
    (∏ i : p.Port, (p.cable i).factor C ρ) *
      (∑ v : p.Choices C, p.separated C ρ (fun k => (p.cable k).decorate C ρ (v k))) =
      p.value C.toData ρ := by
  cases p with
  | vacuum a =>
    change (∏ _ : Unit, C.D) * (∑ _ : Unit → Unit, qtrace (Model.vacuum (simple C (ρ a)))) = _
    rw [Fintype.prod_unique, Fintype.sum_unique, qtrace_vacuum_one,
      vacuum_value _ _ C.coherent.modular]
    simp [Tensor.delta, mul_ite]
  | cylinder a b =>
    change (∏ _ : Unit, C.D) * (∑ _ : Unit → Unit, qtrace (Model.vacuum (two C (ρ a) (ρ b)))) = _
    rw [Fintype.prod_unique, Fintype.sum_unique, qtrace_vacuum_two,
      cylinder_value _ _ C.coherent.modular]
    simp [Tensor.delta, mul_ite]
  | pants a b c =>
    change (∏ _ : Unit, C.D) *
      (∑ _ : Unit → Unit, qtrace (Model.vacuum (three C (ρ a) (ρ b) (ρ c)))) = _
    rw [Fintype.prod_unique, Fintype.sum_unique, qtrace_vacuum_three,
      pants_value _ _ C.coherent.modular]
  | twist a =>
    let : IsEmpty (twist a).Port := inferInstanceAs (IsEmpty Empty)
    rw [Fintype.prod_empty, one_mul, Fintype.sum_unique, separated, qtrace_twist, value]
  | network N =>
    rw [value, Network.close, Finset.mul_sum]
    let e : (network N).Choices C ≃ (Wiring.Out N.word → C.Index) := Equiv.refl _
    refine Fintype.sum_equiv e _ _ fun v => ?_
    rw [mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun k _ => ?_)
    exact graphAt_double_eq C ρ (N.word k) _ _

end Piece

end UMTC
