module

public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.SMatrix
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Normalization from the simple isomorphism classes

Take the positive root of the global dimension.
The diagonal entries of the library T-matrix are inverse twists,
so their reciprocals enter the positive Gauss sum.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Library

attribute [local instance] pivotalOfBalanced

universe u v

variable (C : Type u) [CategoryTheory.Category.{v} C] [Abelian C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [Simple (𝟙_ C)] [Fintype (SimpleClasses C)]

/-- The total dimension for the positive ribbon structure. -/
def totalDimension : ℂ := Real.sqrt (∑ a, (simpleDim ℂ C a).re ^ 2)

/-- The normalized positive Gauss sum in terms of the library modular data. -/
def anomaly : ℂ :=
  (∑ a, simpleDim ℂ C a ^ 2 * (tMatrix ℂ C a a)⁻¹) / totalDimension C

end UMTC.Foundation.Library
