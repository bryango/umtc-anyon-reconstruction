module

public import UMTC.Presentation.Category
public import UMTC.Presentation.Projections
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Restriction of a fusion operator to one channel

Each compatible pair of fusion paths determines all the labels of its graph.
Thus just one term in the full fusion operator contributes on a prescribed block.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC

variable (C : Data) {A : Type}

/-- The operator before restricting its row and column indices to a block. -/
def Data.whole (C : Data) {A : Type} (t : Block A) : Tensor C.Index t.arity t.arity :=
  match t with
  | .metric .. => Kernel.ident C.Index 1
  | .braid .. => C.braidOp
  | .assoc .. => C.assocOp

namespace Data

private theorem braidOp_restrict (a b c : C.Label) (i j : Fin 1 → C.Index)
    (hi : C.channel (i 0) = (a, b, c)) (hj : C.channel (j 0) = (b, a, c)) :
    C.R a b c i j = C.braidOp i j := by
  have eval (s : (Fin 3 → C.Label) → Kernel C.Index 1) :
      (∑ x, s x) i j = ∑ x, s x i j := by simp only [Finset.sum_apply]
  have hs : C.braidOp i j = ∑ x : Fin 3 → C.Label,
      C.tensors id (.braid (x 0) (x 1) (x 2)) i j :=
    eval (fun x => C.tensors id (.braid (x 0) (x 1) (x 2)))
  rw [hs, Fintype.sum_eq_single ![a,b,c]]
  · symm
    unfold tensors
    rw [ite_eq_left]
    · rfl
    · constructor
      · intro k; fin_cases k; exact hi
      · intro k; fin_cases k; exact hj
  · intro x hx
    unfold tensors
    split
    · rename_i hs
      have he : (a, b, c) = (x 0, x 1, x 2) := hi.symm.trans (hs.1 (0 : Fin 1))
      simp only [Prod.mk.injEq] at he
      exfalso
      apply hx
      funext k
      fin_cases k
      · exact he.1.symm
      · exact he.2.1.symm
      · exact he.2.2.symm
    · rfl

private theorem assocOp_restrict (a b c d e f : C.Label) (i j : Fin 2 → C.Index)
    (hi : C.channel (i 0) = (a, b, e)) (hi' : C.channel (i 1) = (e, c, d))
    (hj : C.channel (j 0) = (b, c, f)) (hj' : C.channel (j 1) = (a, f, d)) :
    C.F a b c d e f i j = C.assocOp i j := by
  have eval (s : (Fin 6 → C.Label) → Kernel C.Index 2) :
      (∑ x, s x) i j = ∑ x, s x i j := by simp only [Finset.sum_apply]
  have hs : C.assocOp i j = ∑ x : Fin 6 → C.Label,
      C.tensors id (.assoc (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) i j :=
    eval (fun x => C.tensors id (.assoc (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))
  rw [hs, Fintype.sum_eq_single ![a,b,c,d,e,f]]
  · symm
    unfold tensors
    rw [ite_eq_left]
    · rfl
    · constructor
      · intro k
        fin_cases k
        · exact hi
        · exact hi'
      · intro k
        fin_cases k
        · exact hj
        · exact hj'
  · intro x hx
    unfold tensors
    split
    · rename_i hs
      have h0 : (a, b, e) = (x 0, x 1, x 4) := hi.symm.trans (hs.1 (0 : Fin 2))
      have h1 : (e, c, d) = (x 4, x 2, x 3) := hi'.symm.trans (hs.1 (1 : Fin 2))
      have h2 : (b, c, f) = (x 1, x 2, x 5) := hj.symm.trans (hs.2 (0 : Fin 2))
      simp only [Prod.mk.injEq] at h0 h1 h2
      exfalso
      apply hx
      funext k
      fin_cases k
      · exact h0.1.symm
      · exact h0.2.1.symm
      · exact h1.2.1.symm
      · exact h1.2.2.symm
      · exact h0.2.2.symm
      · exact h2.2.2.symm
    · rfl

/-- Restricting the full operator to the specified fusion channels gives
the elementary tensor, with zero entries on all other channels. -/
theorem tensors_whole (ρ : A → C.Label) (t : Block A) (i j : Fin t.arity → C.Index) :
    C.tensors ρ t i j = if (∀ k, C.channel (i k) = Channel.map ρ (t.positive k)) ∧
      (∀ k, C.channel (j k) = Channel.map ρ (t.negative k))
    then C.whole t i j else 0 := by
  unfold tensors
  split
  · rename_i hs
    erw [ite_eq_left hs]
    cases t with
    | metric a b c =>
      change C.projection (ρ a, ρ b, ρ c) i j = Tensor.delta i j
      have hi : C.channel (i (0 : Fin 1)) = (ρ a, ρ b, ρ c) := hs.1 (0 : Fin 1)
      unfold projection
      erw [ite_eq_left hi]
      have he : i (0 : Fin 1) = j (0 : Fin 1) ↔ i = j :=
        ⟨fun h => funext fun k => by fin_cases k; exact h, fun h => congrFun h _⟩
      unfold Tensor.delta
      split_ifs <;> first | rfl | grind
    | braid a b c =>
      exact C.braidOp_restrict (ρ a) (ρ b) (ρ c) i j (hs.1 (0 : Fin 1)) (hs.2 (0 : Fin 1))
    | assoc a b c d e f =>
      exact C.assocOp_restrict (ρ a) (ρ b) (ρ c) (ρ d) (ρ e) (ρ f) i j
        (hs.1 (0 : Fin 2)) (hs.1 (1 : Fin 2)) (hs.2 (0 : Fin 2)) (hs.2 (1 : Fin 2))
  · rename_i hs
    erw [ite_eq_right hs]

end Data

end UMTC
