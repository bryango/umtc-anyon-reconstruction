module

public import UMTC.Surgery.Network
public import UMTC.Surgery.Meridian

/-!
# Cut surgery diagrams

A mark names a component that will be joined by bands to a common base circle.
Every band and every tube joining vertices has a zero-framed Kirby meridian.
A mark is a formal variable, independent of any choice of category.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

namespace Network

variable {A : Type} (N : Network A) (C : Data) (ρ : A → C.Label)

/-- On a closed elementary graph, taking the trace of the output identity
introduces the quantum dimension of the output. -/
def graph (v : Wiring.Out N.word → C.Index) (k : Fin N.size) : ℂ :=
  C.d (ρ (N.word k).1.output) *
    (Block.sig A).double (C.tensors ρ) (N.word k)
      (fun i => v ⟨k, i⟩) (fun j => v (N.pair.symm ⟨k, j⟩))

/-- Each tube identifies the two trivalent spaces in dual orthonormal bases.
The meridian projects the three parallel ribbons onto the vacuum. -/
def close : ℂ :=
  ∑ v : Wiring.Out N.word → C.Index,
    (∏ k, N.graph C ρ v k) *
      ∏ p : Wiring.Out N.word, C.tube (ρ (Wiring.src N.word p).2.2)

end Network

/-- Marked oriented link pieces, including auxiliary surgery meridians. -/
inductive Piece (A : Type) where
  | vacuum (a : A)
  | cylinder (a b : A)
  | pants (a b c : A)
  | twist (a : A)
  | network (N : Network A)

namespace Piece

variable {A : Type}

/-- The marked circles in a piece, before joining them to base circles. -/
def marks : Piece A → List A
  | .vacuum a | .twist a => [a]
  | .cylinder a b => [a, b]
  | .pants a b c => [a, b, c]
  | .network N => (Finset.univ : Finset N.Component).toList.map N.componentColor

variable (C : Data) (ρ : A → C.Label)

/-- Ribbon evaluation with the marked components still colored.
The strand dual to the last label is moved across the Hom sign by rigidity. -/
def value : Piece A → ℂ
  | .vacuum a => C.encircled (fun x => if x = ρ a then 1 else 0)
  | .cylinder a b => C.encircled (fun x => C.mult (x, ρ b, ρ a))
  | .pants a b c => C.encircled
      (fun x => ∑ y, C.mult (ρ a, ρ b, y) * C.mult (x, ρ c, y))
  | .twist a => C.d (ρ a) * C.twist (ρ a)
  | .network N => N.close C ρ

/-- A band neck is a tube with two strands of opposite orientation. -/
def bands (marks : List A) : ℂ :=
  (marks.map (fun a => C.tube (ρ a))).prod

def observe (p : Piece A) : ℂ := p.value C ρ * bands C ρ p.marks

end Piece

/-- An ordinary surgery link specified by a collection of disjoint pieces,
one zero-framed base unknot for each variable, and one band per marked circle.
Distinct bands can be routed in the three-dimensional complement. -/
structure BandLink where
  Var : Type
  finite : Fintype Var
  pieces : List (Piece Var)

attribute [instance] BandLink.finite

namespace Data

variable (C : Data)

/-- Kirby evaluation with the signature factor left out.
One dimension at each base circle is its Kirby weight.
The other is the trace of the circle after all the bands are cut. -/
def bandSum (L : BandLink) : ℂ :=
  C.D⁻¹ * ∑ ρ : L.Var → C.Label,
    (∏ a, (C.d (ρ a) / C.D) * C.d (ρ a)) *
      ((L.pieces.map (Piece.value C ρ)).prod * Piece.bands C ρ (L.pieces.flatMap Piece.marks))

end Data

end UMTC
