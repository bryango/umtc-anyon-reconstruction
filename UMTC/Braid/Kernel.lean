module

public import UMTC.Presentation.Data
public import Mathlib.Data.Fin.Basic

/-!
# Operators on fusion paths

A path in a left-associated fusion tree has a basis index at each vertex.
We use the direct sum of all channels at every vertex.
The rows index the source and the columns index the target.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

abbrev Kernel (I : Type) (n : ℕ) := Tensor I n n

namespace Kernel

variable {I : Type} {m n : ℕ} {C B : Data}

def comp [Fintype I] (x y : Kernel I n) : Kernel I n :=
  fun i j => ∑ k, x i k * y k j

def tr [Fintype I] (x : Kernel I n) : ℂ :=
  ∑ k, x k k

def ident (I : Type) (n : ℕ) : Kernel I n :=
  fun i j => Tensor.delta i j

def prod (x : Kernel I m) (y : Kernel I n) : Kernel I (m + n) :=
  fun i j => x (i ∘ Fin.castAdd n) (j ∘ Fin.castAdd n) *
    y (i ∘ Fin.natAdd m) (j ∘ Fin.natAdd m)

def slots (e : Fin m ≃ Fin n) (x : Kernel I m) : Kernel I n :=
  fun i j => x (i ∘ e) (j ∘ e)

/-- Simultaneous change of orthonormal bases at every fusion vertex. -/
def Matches (E : RibbonEquiv C B) (x : Kernel C.Index n) (y : Kernel B.Index n) : Prop :=
  Tensor.move E.U x = fun i j => y (E.basis ∘ i) (E.basis ∘ j)

end Kernel

end UMTC
