module

public import UMTC.Ambient.SumsEquivalence
public import UMTC.Ambient.SumsLinear
public import UMTC.Ambient.SumsModel

/-!
# Additive realization of the fusion model

The orthogonal sum coordinates give a fully faithful complex-linear
dagger functor with a unitary representative for every object.
The canonical coordinates of the model recover its identity functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open UMTC.Model

namespace UMTC.Ambient.Sums

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [DaggerCategory A] (R : Sums C A)

theorem model_functor (C : UMTC.Category) : (model C).functor = 𝟭 (Obj C) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  change (model C).map f = 𝟙 X ≫ f ≫ 𝟙 Y
  rw [model_map, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]

/-- Orthogonal sums give the expected image of a coordinate inclusion. -/
theorem map_incl (X : Obj C) (x : X.ι) :
    (R.simpleIso (X.grade x)).hom ≫ R.functor.map (Model.incl X x) = R.incl X x := by
  let W := simple C (X.grade x)
  have hb (y : X.ι) :
      R.incl W default ≫ R.map (Model.incl X x) ≫ dagger (R.incl X y) =
      R.incl X x ≫ dagger (R.incl X y) := by
    erw [R.extract, entry_incl]
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl, R.isometry]
      exact (R.scalar_self (X.grade x) 1).trans (one_smul _ _)
    · rw [ite_eq_right h, R.orthogonal h, R.scalar_zero]
      rfl
  change R.incl W default ≫ R.map (Model.incl X x) = R.incl X x
  rw [← CategoryTheory.Category.comp_id (R.incl W default ≫ R.map (Model.incl X x)),
    ← CategoryTheory.Category.comp_id (R.incl X x), ← R.resolution X]
  simp only [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc (R.incl X x)]
  exact congrArg (· ≫ R.incl X y) ((CategoryTheory.Category.assoc _ _ _).trans (hb y))

end UMTC.Ambient.Sums
