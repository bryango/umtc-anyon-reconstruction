module

public import UMTC.Circuit.Raw
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Reading the leaves of a tensor word from left to right

Starting with an initial comb of width n, append the leaves one by one.
The resulting index equivalence and the canonical reassociation isomorphism
are defined by the same recursion.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace UMTC.Circuit.Tree

variable {A : Type}

/-- The width after appending all the leaves of a tensor word. -/
def width : Tree A → ℕ → ℕ
  | .empty, n => n
  | .leaf _, n => n + 1
  | .pair X Y, n => Y.width (X.width n)

/-- Position of a leaf, taking the initial n strands into account. -/
def flat : (X : Tree A) → (n : ℕ) → (Fin n ⊕ X.Port) ≃ Fin (X.width n)
  | .empty, _ => Equiv.sumEmpty _ Empty
  | .leaf _, _ => (Equiv.optionEquivSumPUnit _).symm.trans finSuccEquivLast.symm
  | .pair X Y, n => ((Equiv.sumAssoc _ _ _).symm.trans
      (Equiv.sumCongr (X.flat n) (Equiv.refl _))).trans (Y.flat (X.width n))

/-- The left comb is canonically isomorphic to the original parenthesization. -/
def attach (C : UMTC.Category) : (X : Tree A) → (n : ℕ) →
    Model.comb C (X.width n) ≅ Model.comb C n ⊗ X.full C
  | .empty, n => (ρ_ (Model.comb C n)).symm
  | .leaf _, _ => Iso.refl _
  | .pair X Y, n => Y.attach C (X.width n) ≪≫
      whiskerRightIso (X.attach C n) (Y.full C) ≪≫
      α_ (Model.comb C n) (X.full C) (Y.full C)

/-- Leaf enumeration without a prefix. -/
def order (X : Tree A) : X.Port ≃ Fin (X.width 0) :=
  (Equiv.emptySum (Fin 0) _).symm.trans (X.flat 0)

/-- Comparison with the comb starting at the tensor unit. -/
def collapse (C : UMTC.Category) (X : Tree A) : Model.comb C (X.width 0) ≅ X.full C :=
  X.attach C 0 ≪≫ λ_ (X.full C)

variable (X Y : Tree A) (n : ℕ) (C : UMTC.Category)

@[simp] theorem flat_empty (i : Fin n) :
    (empty : Tree A).flat n (.inl i) = i := rfl

@[simp] theorem flat_leaf_inl (a : A) (i : Fin n) :
    (leaf a).flat n (.inl i) = i.castSucc := finSuccEquivLast_symm_some i

@[simp] theorem flat_leaf_inr (a : A) (p : (leaf a).Port) :
    (leaf a).flat n (.inr p) = Fin.last n := finSuccEquivLast_symm_none

@[simp] theorem flat_pair_inl (i : Fin n) :
    (pair X Y).flat n (.inl i) = Y.flat (X.width n) (.inl (X.flat n (.inl i))) := rfl

@[simp] theorem flat_pair_left (p : X.Port) :
    (pair X Y).flat n (.inr (.inl p)) =
      Y.flat (X.width n) (.inl (X.flat n (.inr p))) := rfl

@[simp] theorem flat_pair_right (p : Y.Port) :
    (pair X Y).flat n (.inr (.inr p)) = Y.flat (X.width n) (.inr p) := rfl

@[simp] theorem attach_empty :
    ((empty : Tree A).attach C n).hom = (ρ_ (Model.comb C n)).inv := rfl

@[simp] theorem attach_leaf (a : A) :
    ((leaf a).attach C n).hom = 𝟙 (Model.comb C (n+1)) := rfl

@[simp] theorem attach_pair :
    ((pair X Y).attach C n).hom =
      (Y.attach C (X.width n)).hom ≫ (X.attach C n).hom ▷ Y.full C ≫
      (α_ (Model.comb C n) (X.full C) (Y.full C)).hom := rfl

end UMTC.Circuit.Tree
