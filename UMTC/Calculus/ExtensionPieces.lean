module

public import UMTC.Calculus.ExtensionLocal
import UMTC.Calculus.Pieces
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Coefficients after separation

A trace cable is already closed by its linear functional.
For a network the coefficient is the product of the closed graph values.
Any invalid choice of splitting forces one of these values to vanish.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace UMTC

variable {A : Type} (C : UMTC.Category) (ρ : A → C.Label)

namespace Model

/-- A nonzero graph evaluation fixes all incoming channels. -/
theorem graphAt_source (t : Block.Signed A)
    (i : Fin ((Block.sig A).signed.pos t) → C.Index)
    (j : Fin ((Block.sig A).signed.neg t) → C.Index)
    (h : (Block.sig A).double (graphAt C ρ) t i j ≠ 0)
    (k : Fin ((Block.sig A).signed.pos t)) :
    C.channel (i k) = Channel.map ρ (Block.source t k) := by
  rw [graphAt_double_eq] at h
  have hn := right_ne_zero_of_mul h
  rcases t with ⟨t, _ | _⟩
  · change C.tensors ρ t i j ≠ 0 at hn
    unfold Data.tensors at hn
    split at hn
    · rename_i he
      exact he.1 k
    · contradiction
  · change star (C.tensors ρ t j i) ≠ 0 at hn
    have hk := star_ne_zero.mp hn
    unfold Data.tensors at hk
    split at hk
    · rename_i he
      exact he.2 k
    · contradiction

end Model

namespace Piece

open Model

/-- Contributions of closed diagrams away from the local traces. -/
def coefficient : (p : Piece A) → p.Choices C → ℂ
  | .vacuum _, _ | .cylinder .., _ | .pants .., _ => 1
  | .twist a, _ => qtrace (twistMap (simple C (ρ a)))
  | .network N, v => (network N).separated C ρ (fun i => v i)

theorem coefficient_separate (p : Piece A) (u : p.Decorations C ρ) :
    (∏ k : p.Port, (p.cable k).functional C ρ ((p.cable k).index C ρ (u k))
      ((p.cable k).insert C ρ (u k))) *
      p.coefficient C ρ (fun k => (p.cable k).index C ρ (u k)) = p.separated C ρ u := by
  cases p with
  | vacuum a =>
    change (∏ k : Unit, qtrace (X := simple C (ρ a)) (u k)) * 1 = _
    rw [Fintype.prod_unique, mul_one]; rfl
  | cylinder a b =>
    change (∏ k : Unit, qtrace (X := two C (ρ a) (ρ b)) (u k)) * 1 = _
    rw [Fintype.prod_unique, mul_one]; rfl
  | pants a b c =>
    change (∏ k : Unit, qtrace (X := three C (ρ a) (ρ b) (ρ c)) (u k)) * 1 = _
    rw [Fintype.prod_unique, mul_one]; rfl
  | twist a =>
    let : IsEmpty (twist a).Port := inferInstanceAs (IsEmpty Empty)
    rw [Fintype.prod_empty, one_mul]
    rfl
  | network N =>
    change _ * (network N).separated C ρ u = _
    by_cases h : (network N).separated C ρ u = 0
    · rw [h, mul_zero]
    refine (congrArg (· * (network N).separated C ρ u) (Finset.prod_eq_one ?_)).trans (one_mul _)
    intro k _
    rw [separated] at h
    have hk := Finset.prod_ne_zero_iff.mp h k.1 (Finset.mem_univ _)
    have he : C.channel (u k) = Channel.map ρ (Wiring.src N.word k) :=
      graphAt_source C ρ (N.word k.1) (fun i => u ⟨k.1, i⟩)
        (fun j => u (N.pair.symm ⟨k.1, j⟩)) hk k.2
    exact (Cable.functional_tube C ρ (Wiring.src N.word k) (u k) (u k)).trans (by
      rw [ite_eq_left he]; exact ite_eq_left rfl)

end Piece

end UMTC
