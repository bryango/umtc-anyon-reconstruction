module

public import UMTC.Tensor.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# Fusion bases and elementary ribbon graphs

Use the disjoint union of the chosen bases of all spaces
`V(a,b;c) = Hom(c, a ⊗ b)` as the index set.
The channel of a basis element records its three incident simple objects.
All tensors are extended by zero off their prescribed channels.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

abbrev Channel (A : Type) := A × A × A

def Channel.map {A B : Type} (ρ : A → B) (t : Channel A) : Channel B :=
  (ρ t.1, ρ t.2.1, ρ t.2.2)

/-- A splitting followed by its adjoint, a crossing, or a change of fusion tree. -/
inductive Block (A : Type) where
  | metric (a b c : A)
  | braid (a b c : A)
  | assoc (a b c d e f : A)

namespace Block

variable {A B : Type}

def map (ρ : A → B) : Block A → Block B
  | .metric a b c => .metric (ρ a) (ρ b) (ρ c)
  | .braid a b c => .braid (ρ a) (ρ b) (ρ c)
  | .assoc a b c d e f => .assoc (ρ a) (ρ b) (ρ c) (ρ d) (ρ e) (ρ f)

def arity : Block A → ℕ
  | .metric .. | .braid .. => 1
  | .assoc .. => 2

def output : Block A → A
  | .metric _ _ c | .braid _ _ c => c
  | .assoc _ _ _ d _ _ => d

def positive : (t : Block A) → Fin t.arity → Channel A
  | .metric a b c, _ | .braid a b c, _ => (a, b, c)
  | .assoc a b c d e _, i => if i.val = 0 then (a, b, e) else (e, c, d)

def negative : (t : Block A) → Fin t.arity → Channel A
  | .metric a b c, _ => (a, b, c)
  | .braid a b c, _ => (b, a, c)
  | .assoc a b c d _ f, i => if i.val = 0 then (b, c, f) else (a, f, d)

def sig (A : Type) : Signature (Block A) := ⟨arity, arity⟩

end Block

/-- Coordinates used by the ribbon calculus.
Coherence identities are separate from these coordinates. -/
structure Data where
  Label : Type
  Index : Type
  labels : Fintype Label
  indices : Fintype Index
  nonempty : Nonempty Index
  unit : Label
  channel : Index → Channel Label
  dim : Label → ℝ
  dim_pos : ∀ i, 0 < dim i
  total : ℝ
  total_pos : 0 < total
  total_sq : ∑ i, dim i ^ 2 = total ^ 2
  twist : Label → ℂ
  R : Label → Label → Label → Tensor Index 1 1
  F : Label → Label → Label → Label → Label → Label → Tensor Index 2 2

attribute [instance] Data.labels Data.indices Data.nonempty

namespace Data

variable (C : Data) {A : Type}

def D : ℂ := C.total

def d (i : C.Label) : ℂ := C.dim i

def anomaly : ℂ := (∑ i, C.d i ^ 2 * C.twist i) / C.D

def mult (t : Channel C.Label) : ℕ :=
  Fintype.card {i : C.Index // C.channel i = t}

/-- Orthogonal projection onto a fusion space. -/
def projection (t : Channel C.Label) : Tensor C.Index 1 1 :=
  fun i j => if C.channel (i 0) = t then Tensor.delta (i 0) (j 0) else 0

def raw (ρ : A → C.Label) : (Block.sig A).Family C.Index
  | .metric a b c => C.projection (ρ a, ρ b, ρ c)
  | .braid a b c => C.R (ρ a) (ρ b) (ρ c)
  | .assoc a b c d e f => C.F (ρ a) (ρ b) (ρ c) (ρ d) (ρ e) (ρ f)

def tensors (ρ : A → C.Label) : (Block.sig A).Family C.Index :=
  fun t i j =>
    if (∀ k, C.channel (i k) = Channel.map ρ (t.positive k)) ∧
       (∀ k, C.channel (j k) = Channel.map ρ (t.negative k))
    then C.raw ρ t i j
    else 0

end Data

/-- A unitary change of fusion bases over a relabeling of simple objects.
The common matrix acts on the direct sum of all fusion spaces.
The channel condition makes it a direct sum of unitary tensorators. -/
structure RibbonEquiv (C B : Data) where
  label : C.Label ≃ B.Label
  unit : label C.unit = B.unit
  dim : ∀ a, C.dim a = B.dim (label a)
  twist : ∀ a, C.twist a = B.twist (label a)
  basis : C.Index ≃ B.Index
  U : C.Index → C.Index → ℂ
  unitary : Tensor.IsUnitary U
  respects : ∀ i j, U i j ≠ 0 → B.channel (basis i) = Channel.map label (C.channel j)
  intertwines : ∀ t : Block C.Label, Tensor.move U (C.tensors id t) =
    fun i j => B.tensors label t (basis ∘ i) (basis ∘ j)

end UMTC
