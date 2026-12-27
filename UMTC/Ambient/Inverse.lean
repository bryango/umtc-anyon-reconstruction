module

public import UMTC.Ambient.Equivalence
import UMTC.Ambient.InverseCounit
import UMTC.Ambient.InverseUnitary
import UMTC.Ambient.InverseBraid
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# A unitary ribbon quasi-inverse

Choose a unitary identification of each target object with an image.
The resulting counit is unitary, so the monoidal structure transported
to the inverse has unitary constraints and preserves both braiding and twist.
-/

public section

open CategoryTheory TauCeti

namespace UMTC.Ambient.RibbonEquivalence

universe u₁ v₁ u₂ v₂

variable {A : Type u₁} {B : Type u₂}
    [CategoryTheory.Category.{v₁} A] [CategoryTheory.Category.{v₂} B]
    [Preadditive A] [Preadditive B] [Linear ℂ A] [Linear ℂ B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    [DaggerCategory A] [DaggerCategory B] [DaggerMonoidalCategory A] [DaggerMonoidalCategory B]
    [BalancedCategory A] [BalancedCategory B]

/-- A unitary ribbon equivalence which is essentially surjective by unitary
isomorphisms has a unitary ribbon inverse. -/
theorem reverse (E : RibbonEquivalence A B)
    (h : ∀ Y, ∃ X, ∃ i : E.F.obj X ≅ Y, IsUnitary i.hom) :
    Nonempty (RibbonEquivalence B A) := by
  choose X i hi using h
  let e := chosenEquivalence E.F X i
  have hu : ∀ Y, IsUnitary (e.counit.app Y) := hi
  let _ : e.functor.Additive := E.additive
  let _ : e.functor.Linear ℂ := E.linear
  let _ : e.functor.PreservesDagger := E.preservesDagger
  let _ : e.functor.Braided := E.braided
  let _ : e.functor.IsUnitaryMonoidal := E.unitary
  let _ := e.inverseMonoidal
  let _ : e.IsMonoidal := inferInstance
  let _ : e.inverse.PreservesDagger := inverse_preservesDagger e hu
  let _ : e.inverse.IsUnitaryMonoidal := inverse_unitary e hu
  let _ : e.inverse.Braided := { braided := inverse_braid e }
  exact ⟨{ F := e.inverse, twist := inverse_twist e E.twist }⟩

end UMTC.Ambient.RibbonEquivalence
