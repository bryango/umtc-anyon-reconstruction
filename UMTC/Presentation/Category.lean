module

public import UMTC.Braid.Definitions
public import UMTC.Surgery.Meridian
public import Mathlib.Data.Fin.VecNotation

/-!
# Unitary modular tensor categories in fusion bases

An object is a finite direct sum of the simple labels.
A basis vector of channel `(a,b,c)` is an isometry from `c` to `a ⊗ b`.
We index changes of fusion tree by their source and then their target.
Using the whole disjoint union of the bases lets the pentagon and hexagon
sum over intermediate simple objects and multiplicity indices in one operation.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

namespace Data

variable (C : Data)

def f (i j k l : C.Index) : ℂ := C.assocOp ![i, j] ![k, l]

def r (i j : C.Index) : ℂ := C.braidOp ![i] ![j]

def leftTree (i j : C.Index) : Prop :=
  (C.channel i).2.2 = (C.channel j).1

def rightTree (i j : C.Index) : Prop :=
  (C.channel i).2.2 = (C.channel j).2.1

/-- Coordinates of the unit constraints and of the vacuum in a dual pair. -/
structure Duality where
  dual : C.Label → C.Label
  left : C.Label → C.Index
  right : C.Label → C.Index
  cup : C.Label → C.Index

/-- Both routes from `(((a b) c) d)` to `(a (b (c d)))`. -/
def Pentagon : Prop :=
  ∀ i j k r s t : C.Index,
    (∑ u, C.f j k r u * C.f i u s t) =
      ∑ p, ∑ q, ∑ v, C.f i j p q * C.f q k v t * C.f p v r s

/-- Moving the first strand through the last two in a three-strand tree. -/
def Hexagon (braid : C.Index → C.Index → ℂ) : Prop :=
  ∀ i j r s : C.Index,
    (∑ p, ∑ q, ∑ u, C.f i j p q * braid q u * C.f p u r s) =
      ∑ v, ∑ w, braid i v * C.f v j w s * braid w r

/-- Unitarity on the composable fusion paths, with all other matrix entries zero. -/
structure UnitaryMoves : Prop where
  braid : Tensor.IsUnitary C.r
  assoc_rows : ∀ i j k l, (∑ p, ∑ q, C.f i j p q * star (C.f k l p q)) =
    if C.leftTree i j then Tensor.delta i k * Tensor.delta j l else 0
  assoc_cols : ∀ i j k l, (∑ p, ∑ q, C.f p q i j * star (C.f p q k l)) =
    if C.rightTree i j then Tensor.delta i k * Tensor.delta j l else 0

/-- The twist and the positive spherical dimensions in a unitary ribbon basis. -/
structure RibbonLaws (u : C.Duality) : Prop where
  dual_dual : ∀ a, u.dual (u.dual a) = a
  dual_dim : ∀ a, C.d (u.dual a) = C.d a
  tensor_dim : ∀ a b, ∑ c, (C.mult (a, b, c) : ℂ) * C.d c = C.d a * C.d b
  twist_unit : C.twist C.unit = 1
  twist_dual : ∀ a, C.twist (u.dual a) = C.twist a
  twist_unitary : ∀ a, C.twist a * star (C.twist a) = 1
  balance : ∀ i j, (∑ k, C.r i k * C.r k j) *
      (C.twist (C.channel i).1 * C.twist (C.channel i).2.1) =
    Tensor.delta i j * C.twist (C.channel i).2.2
  spin : ∀ a, (∑ i, if (C.channel i).1 = a ∧ (C.channel i).2.1 = a
    then C.r i i * C.d (C.channel i).2.2 else 0) = C.twist a * C.d a

/-- Coherence in the skeletal, orthonormal convention.
Unit constraints are chosen as the bases of their one-dimensional channels.
The vacuum entry of the associator has modulus the inverse quantum dimension. -/
structure Coherence (u : C.Duality) : Prop where
  modular : C.Modular
  moves : C.UnitaryMoves
  ribbon : C.RibbonLaws u
  right_unit : ∀ a b, C.mult (a, C.unit, b) = if a = b then 1 else 0
  rigid : ∀ a b, C.mult (a, b, C.unit) = if b = u.dual a then 1 else 0
  left : ∀ a, C.channel (u.left a) = (C.unit, a, a)
  right : ∀ a, C.channel (u.right a) = (a, C.unit, a)
  cup : ∀ a, C.channel (u.cup a) = (a, u.dual a, C.unit)
  triangle : ∀ a b i j, (C.channel i).1 = a → (C.channel i).2.1 = b →
    C.f (u.right a) i (u.left b) j = Tensor.delta i j
  snake : ∀ a,
    let z := C.f (u.cup a) (u.left a) (u.cup (u.dual a)) (u.right a)
    z * star z * C.d a ^ 2 = 1
  pentagon : C.Pentagon
  hexagon : C.Hexagon C.r
  hexagon_inv : C.Hexagon (fun i j => star (C.r j i))

end Data

/-- A finite unitary modular system, including choices of fusion bases. -/
structure Category extends Data where
  duality : toData.Duality
  coherent : toData.Coherence duality

end UMTC
