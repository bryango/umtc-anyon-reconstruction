module

public import UMTC.Ambient.SumsFunctor
import UMTC.Ambient.SumsScalar

/-!
# Equivalence from orthogonal simple summands

Schur's lemma assigns a unique supported scalar to each matrix coefficient.
The inclusions separate arrows, so these scalars give full faithfulness.
-/

public section

noncomputable section

open CategoryTheory TauCeti
open UMTC.Model

namespace UMTC.Ambient.Sums

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [DaggerCategory A] (R : Sums C A)
  {X Y : Obj C}

private theorem supported_scalar (a b : C.Label) (f : R.S a ⟶ R.S b) :
    ∃! z : ℂ, R.scalar a b z = f ∧ (z ≠ 0 → a = b) := by
  by_cases h : a = b
  · subst b
    simpa only [R.scalar_self, implies_true, and_true, eq_comm, eq_self] using R.schur a f
  · refine ⟨0, ⟨(R.scalar_zero a b).trans (R.disjoint h f).symm, fun hz => (hz rfl).elim⟩, ?_⟩
    exact fun z hz => by_contra fun hn => h (hz.2 hn)

theorem map_bijective : Function.Bijective (R.map (X := X) (Y := Y)) := by
  constructor
  · intro f g h
    apply hom_ext
    intro x y
    apply (R.supported_scalar _ _ (R.incl X x ≫ R.map g ≫ dagger (R.incl Y y))).unique
    · exact ⟨by rw [← R.extract, h], support⟩
    · exact ⟨(R.extract g x y).symm, support⟩
  · intro f
    choose z hz using fun x y =>
      (R.supported_scalar _ _ (R.incl X x ≫ f ≫ dagger (R.incl Y y))).exists
    refine ⟨mkHom z (fun x y => (hz x y).2), R.ext ?_⟩
    intro x y
    rw [R.extract, entry_mkHom]
    exact (hz x y).1

instance : R.functor.IsEquivalence where
  faithful := ⟨fun {_ _} => R.map_bijective.1⟩
  full := ⟨fun {_ _} => R.map_bijective.2⟩
  essSurj := by
    constructor
    intro Y
    obtain ⟨X, i, _⟩ := R.onto Y
    exact ⟨X, ⟨i⟩⟩

end UMTC.Ambient.Sums
