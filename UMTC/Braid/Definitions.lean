module

public import UMTC.Braid.Kernel
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Kirby evaluation of a closed framed braid

The left comb starts with the tensor unit.
This puts a fusion vertex at every strand, even the first one.
Thus the same two-vertex recoupling formula works for every Artin generator.
The channel projectors select the external colors and the intermediate
simple objects from the ambient space of all fusion paths.

Each cycle of the braid permutation is a link component.
The framing records additional twists relative to the braid diagram.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

/-- A crossing on adjacent strands, with `left` and `right` spectator strands. -/
structure Crossing (n : ℕ) where
  left : ℕ
  right : ℕ
  width : left + 2 + right = n
  inverse : Bool

namespace Crossing

variable {n : ℕ}

def swap (g : Crossing n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨g.left, by have := g.width; omega⟩ ⟨g.left + 1, by have := g.width; omega⟩

/-- The generators act in list order. -/
def permutation : List (Crossing n) → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | g :: w => g.swap.trans (permutation w)

def Cycle (w : List (Crossing n)) :=
  Quotient (Equiv.Perm.SameCycle.setoid (permutation w))

instance (w : List (Crossing n)) : Fintype (Cycle w) := by
  unfold Cycle
  exact Fintype.ofFinite _

def cycle (w : List (Crossing n)) (i : Fin n) : Cycle w :=
  Quotient.mk _ i

end Crossing

/-- A surgery link represented by a framed braid closure. -/
structure FramedBraid where
  strands : ℕ
  word : List (Crossing strands)
  framing : Crossing.Cycle word → ℤ

def FramedBraid.empty : FramedBraid := ⟨0, [], fun _ => 0⟩

def FramedBraid.unknot (p : ℕ) : FramedBraid := ⟨1, [], fun _ => p⟩

namespace Data

variable (C : Data) {n : ℕ}

/-- The direct sum over all intermediate channels is implicit
in the padded fusion tensors. -/
def assocOp : Kernel C.Index 2 :=
  ∑ x : Fin 6 → C.Label, (C.tensors id (.assoc (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    Kernel C.Index 2)

def braidOp : Kernel C.Index 1 :=
  ∑ x : Fin 3 → C.Label, (C.tensors id (.braid (x 0) (x 1) (x 2)) : Kernel C.Index 1)

/-- Reassociate, braid the inner pair, and return to the left comb. -/
def adjacentOp : Kernel C.Index 2 :=
  Kernel.comp (Kernel.comp C.assocOp (Kernel.prod C.braidOp (Kernel.ident C.Index 1)))
    (Tensor.adj C.assocOp)

def crossingOp (g : Crossing n) : Kernel C.Index n :=
  let x := if g.inverse then Tensor.adj C.adjacentOp else C.adjacentOp
  Kernel.slots (finCongr g.width)
    (Kernel.prod (Kernel.prod (Kernel.ident C.Index g.left) x) (Kernel.ident C.Index g.right))

def wordOp : List (Crossing n) → Kernel C.Index n
  | [] => Kernel.ident C.Index n
  | g :: w => Kernel.comp (C.crossingOp g) (wordOp w)

/-- Product of the projections onto the successive fusion channels. -/
def path (x s : Fin n → C.Label) : Kernel C.Index n :=
  fun i j => ∏ k : Fin n,
    let prev := if h : k.val = 0 then C.unit else s ⟨k.val - 1, by omega⟩
    C.tensors id (.metric prev (x k) (s k)) (fun _ => i k) (fun _ => j k)

/-- The categorical trace weights a simple summand by its quantum dimension. -/
def traceWeight (s : Fin n → C.Label) : ℂ :=
  if h : 0 < n then C.d (s ⟨n - 1, by omega⟩) else 1

def braidTrace (w : List (Crossing n)) (x : Fin n → C.Label) : ℂ :=
  ∑ s : Fin n → C.Label, C.traceWeight s * Kernel.tr (Kernel.comp (C.path x s) (C.wordOp w))

/-- Surgery evaluation before multiplication by the signature correction. -/
def braidSum (b : FramedBraid) : ℂ :=
  (C.D ^ (Fintype.card (Crossing.Cycle b.word) + 1))⁻¹ *
    ∑ x : Crossing.Cycle b.word → C.Label,
      (∏ k, C.d (x k) * C.twist (x k) ^ b.framing k) *
        C.braidTrace b.word (x ∘ Crossing.cycle b.word)

end Data

end UMTC
