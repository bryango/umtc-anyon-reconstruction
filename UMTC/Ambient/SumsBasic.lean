module

public import UMTC.Model.Summands
public import TauCeti.CategoryTheory.Dagger.Functor
public import Mathlib.CategoryTheory.Equivalence

/-!
# Orthogonal sums of simple objects

Choose simple representatives with scalar endomorphisms,
a realization of each finite orthogonal sum and the inclusions of its summands.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC.Ambient

universe u v

/-- A finite family of pairwise inequivalent simples and their orthogonal sums. -/
structure Sums (C : UMTC.Category) (A : Type u)
    [CategoryTheory.Category.{v} A] [Preadditive A] [Linear ℂ A] [DaggerCategory A] where
  S : C.Label → A
  schur : ∀ a (f : S a ⟶ S a), ∃! z : ℂ, f = z • 𝟙 (S a)
  disjoint : ∀ {a b}, a ≠ b → ∀ f : S a ⟶ S b, f = 0
  T : Obj C → A
  incl : ∀ X : Obj C, ∀ x, S (X.grade x) ⟶ T X
  isometry : ∀ X x, incl X x ≫ dagger (incl X x) = 𝟙 _
  orthogonal : ∀ {X} {x y : X.ι}, x ≠ y → incl X x ≫ dagger (incl X y) = 0
  resolution : ∀ X, ∑ x, dagger (incl X x) ≫ incl X x = 𝟙 _
  onto : ∀ Y, ∃ X, ∃ i : T X ≅ Y, IsUnitary i.hom

namespace Sums

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [DaggerCategory A] (R : Sums C A)
  {X Y : Obj C}

/-- A matrix entry between the indicated simple summands. -/
def scalar (a b : C.Label) (z : ℂ) : R.S a ⟶ R.S b :=
  if h : a = b then z • eqToHom (congrArg R.S h) else 0

/-- The arrow obtained by summing a matrix of scalar entries. -/
def map (f : X ⟶ Y) : R.T X ⟶ R.T Y :=
  ∑ x, ∑ y, dagger (R.incl X x) ≫ R.scalar (X.grade x) (Y.grade y) (entry f x y) ≫ R.incl Y y

end Sums

end UMTC.Ambient
