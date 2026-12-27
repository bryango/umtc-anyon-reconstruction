module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.SMatrix
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import TauCeti.CategoryTheory.Semisimple.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Positivity of the ribbon dimensions

Use the pivotal structure of the given balanced category to evaluate
the dimension of each simple isomorphism class.
-/

@[expose] public section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Foundation.Library

attribute [local instance] pivotalOfBalanced

universe u v

variable (C : Type u) [CategoryTheory.Category.{v} C] [Abelian C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [Simple (𝟙_ C)]

/-- Positivity for the spherical structure induced by the given ribbon twist. -/
def PositiveDimensions : Prop :=
  ∀ a : SimpleClasses C, ∃ d : ℝ, 0 < d ∧ simpleDim ℂ C a = (d : ℂ)

end UMTC.Foundation.Library
