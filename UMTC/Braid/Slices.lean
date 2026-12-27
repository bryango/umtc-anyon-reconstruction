module

public import UMTC.Braid.Comb
import UMTC.Tensor.Unitary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Evaluating a crossing in a left comb

A crossing with no spectator on the right acts on the last two vertices.
Each further spectator tensors that operator with the identity.
-/

public section

open scoped Classical

namespace UMTC

namespace Data

variable (C : Data)

theorem crossing_last (l : ℕ) (neg : Bool) :
    C.crossingOp (n := l+2) ⟨l,0,rfl,neg⟩ =
      Kernel.prod (Kernel.ident C.Index l)
        (if neg then Tensor.adj C.adjacentOp else C.adjacentOp) := by
  funext i j
  have h : ∀ a b : Fin 0 → C.Index, Kernel.ident C.Index 0 a b = 1 :=
    fun a b => ite_eq_left (Subsingleton.elim a b)
  simp only [crossingOp, Kernel.slots, finCongr_refl, Equiv.coe_refl, Function.comp_id,
    Kernel.prod, h, mul_one]
  rfl

private theorem delta_succ {I : Type} {n : ℕ} (i j : Fin (n+1) → I) :
    Tensor.delta i j =
    Tensor.delta (Fin.init i) (Fin.init j) * Tensor.delta (i (Fin.last n)) (j (Fin.last n)) := by
  rw [← Tensor.prod_delta, Fin.prod_univ_castSucc, ← Tensor.prod_delta (Fin.init i)]
  rfl

theorem crossing_succ (l r : ℕ) (neg : Bool) (i j : Fin (l+2+(r+1)) → C.Index) :
    C.crossingOp ⟨l,r+1,rfl,neg⟩ i j =
    C.crossingOp ⟨l,r,rfl,neg⟩ (Fin.init i) (Fin.init j) *
      Tensor.delta (i (Fin.last (l+2+r))) (j (Fin.last (l+2+r))) := by
  simp only [crossingOp, Kernel.slots, finCongr_refl, Equiv.coe_refl, Function.comp_id,
    Kernel.prod, Kernel.ident]
  rw [delta_succ (i ∘ Fin.natAdd (l+2)) (j ∘ Fin.natAdd (l+2)), ← mul_assoc]
  rfl

end Data

namespace Model

variable {C : UMTC.Category} {n : ℕ}

theorem spine_last (p : Pair (tensor (comb C n) (generator C)) (generator C)) :
    spine C (n+2) p = Fin.append (spine C n p.x.x) ![p.x.i,p.i] := by
  change Fin.snoc (α := fun _ : Fin (n+2) => C.Index)
      (Fin.snoc (α := fun _ : Fin (n+1) => C.Index) (spine C n p.x.x) p.x.i) p.i = _
  funext k
  refine Fin.addCases (m := n) (n := 2) (fun i => ?_) (fun j => ?_) k
  · rw [Fin.append_left]
    change Fin.snoc (α := fun _ : Fin (n+2) => C.Index)
      (Fin.snoc (α := fun _ : Fin (n+1) => C.Index) (spine C n p.x.x) p.x.i) p.i i.castSucc.castSucc = _
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.append_right]
    fin_cases j
    · change Fin.snoc (α := fun _ : Fin (n+2) => C.Index)
          (Fin.snoc (α := fun _ : Fin (n+1) => C.Index) (spine C n p.x.x) p.x.i) p.i (Fin.last n).castSucc = p.x.i
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    · change Fin.snoc (α := fun _ : Fin (n+2) => C.Index)
          (Fin.snoc (α := fun _ : Fin (n+1) => C.Index) (spine C n p.x.x) p.x.i) p.i (Fin.last (n+1)) = p.i
      rw [Fin.snoc_last]

private theorem left_restrict {I : Type} {a b : ℕ} (i : Fin a → I) (j : Fin b → I) :
    Fin.append i j ∘ Fin.castAdd b = i := by
  funext k
  exact Fin.append_left i j k

private theorem right_restrict {I : Type} {a b : ℕ} (i : Fin a → I) (j : Fin b → I) :
    Fin.append i j ∘ Fin.natAdd a = j := by
  funext k
  exact Fin.append_right i j k

theorem sum_last (i : Fin n → C.Index) (j : Fin 2 → C.Index)
    (K : Kernel C.Index 2) (f : (Fin (n+2) → C.Index) → ℂ) :
    (∑ t, Kernel.prod (Kernel.ident C.Index n) K (Fin.append i j) t * f t) =
    ∑ u, K j u * f (Fin.append i u) := by
  rw [← (Fin.appendEquiv n 2).sum_comp, Fintype.sum_prod_type]
  change (∑ a, ∑ b, Kernel.prod _ K (Fin.append i j) (Fin.append a b) * f (Fin.append a b)) = _
  simp only [Kernel.prod, Kernel.ident, left_restrict, right_restrict, Tensor.delta, ite_mul,
    zero_mul, one_mul, ← Finset.ite_sum_zero, Fintype.sum_ite_eq]

end Model

end UMTC
