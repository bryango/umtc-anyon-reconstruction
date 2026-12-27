module

public import UMTC.Ambient.SumsEntries
public import UMTC.Ambient.SumsScalar

/-!
# The realization functor

Composition in orthogonal sums is matrix multiplication.
Resolve the intermediate identity and compress to any two external summands.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC.Ambient.Sums

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [DaggerCategory A] (R : Sums C A)
  {X Y Z : Obj C}

theorem map_id (X : Obj C) : R.map (𝟙 X) = 𝟙 (R.T X) := by
  apply R.ext
  intro x y
  rw [R.extract, entry_id, CategoryTheory.Category.id_comp]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl, R.scalar_self, one_smul, R.isometry]
  · rw [ite_eq_right h, R.scalar_zero, R.orthogonal h]

theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : R.map (f ≫ g) = R.map f ≫ R.map g := by
  apply R.ext
  intro x z
  rw [R.extract, entry_comp, R.scalar_sum]
  calc
    _ = ∑ y, (R.incl X x ≫ R.map f ≫ dagger (R.incl Y y)) ≫
        (R.incl Y y ≫ R.map g ≫ dagger (R.incl Z z)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [R.extract, R.extract]
      exact R.scalar_mul _ _ _ _ _ (support (f := f) (x := x) (y := y))
        (support (f := g) (x := y) (y := z))
    _ = R.incl X x ≫ R.map f ≫ (∑ y, dagger (R.incl Y y) ≫ R.incl Y y) ≫
        R.map g ≫ dagger (R.incl Z z) := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, CategoryTheory.Category.assoc]
    _ = _ := by rw [R.resolution]; simp only [CategoryTheory.Category.assoc,
        CategoryTheory.Category.id_comp]

/-- Realize each finite matrix by its entries on the chosen simple summands. -/
def functor : Obj C ⥤ A where
  obj := R.T
  map := R.map
  map_id := R.map_id
  map_comp := R.map_comp

end UMTC.Ambient.Sums
