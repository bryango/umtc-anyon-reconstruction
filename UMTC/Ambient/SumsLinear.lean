module

public import UMTC.Ambient.SumsFunctor
import UMTC.Ambient.SumsScalar
import Mathlib.Algebra.Module.BigOperators

/-!
# The linear dagger functor of orthogonal sums

Each scalar coefficient acts linearly, and the dagger interchanges
the matrix indices while conjugating the coefficients.
-/

public section

noncomputable section

open CategoryTheory TauCeti
open UMTC.Model

namespace UMTC.Ambient.Sums

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [DaggerCategory A] (R : Sums C A)

instance : R.functor.Additive where
  map_add {X Y f g} := by
    change R.map (f + g) = R.map f + R.map g
    simp only [map, entry_add, scalar_add, Preadditive.add_comp, Preadditive.comp_add,
      Finset.sum_add_distrib]

instance : R.functor.Linear ℂ where
  map_smul f r := by
    change R.map (r • f) = r • R.map f
    simp only [map, entry_smul, scalar_smul, Linear.smul_comp, Linear.comp_smul,
      Finset.smul_sum]

instance [DaggerPreadditive A] [DaggerLinear ℂ A] : R.functor.PreservesDagger where
  map_dagger f := by
    change R.map (dagger f) = dagger (R.map f)
    simp only [map, entry_dagger, scalar_star, dagger_sum, dagger_comp,
      dagger_dagger, CategoryTheory.Category.assoc]
    exact Finset.sum_comm

end UMTC.Ambient.Sums
