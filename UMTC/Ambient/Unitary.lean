module

public import UMTC.Ambient.Resolution

/-!
# Unitary extension of the tensorator

Each pair of simple summands picks out one block of the comparison map.
The two orthogonal resolutions of the identity reduce its unitarity
to the unitarity of the chosen maps on pairs of simples.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Ambient.Frame

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [MonoidalCategory A] [DaggerCategory A]
  (R : Frame C A)

/-- The projection to a target pair retains exactly its fusion block. -/
@[reassoc] theorem J_dagger_target (X Y : Obj C) (x : X.ι) (y : Y.ι) :
    R.J X Y ≫ dagger (R.target X Y x y) =
      dagger (R.source X Y x y) ≫ R.μ (X.grade x) (Y.grade y) := by
  simp only [J, Preadditive.sum_comp, Category.assoc]
  rw [Fintype.sum_eq_single x]
  · rw [Fintype.sum_eq_single y]
    · erw [R.target_self, Category.comp_id]
    · intro y' hy
      erw [R.target_orthogonal (Or.inr hy), comp_zero, comp_zero]
  · intro x' hx
    exact Finset.sum_eq_zero fun y' _ => by
      erw [R.target_orthogonal (Or.inl hx), comp_zero, comp_zero]

@[reassoc] theorem target_dagger_J (X Y : Obj C) (x : X.ι) (y : Y.ι) :
    R.target X Y x y ≫ dagger (R.J X Y) =
      dagger (R.μ (X.grade x) (Y.grade y)) ≫ R.source X Y x y := by
  simpa only [dagger_comp, dagger_dagger] using
    congrArg dagger (R.J_dagger_target X Y x y)

variable [MonoidalPreadditive A] [DaggerMonoidalCategory A]

/-- On a pair of summands the tensorator is the prescribed fusion basis. -/
@[reassoc] theorem source_J (X Y : Obj C) (x : X.ι) (y : Y.ι) :
    R.source X Y x y ≫ R.J X Y =
      R.μ (X.grade x) (Y.grade y) ≫ R.target X Y x y := by
  simp only [J, Preadditive.comp_sum]
  rw [Fintype.sum_eq_single x]
  · rw [Fintype.sum_eq_single y]
    · rw [← Category.assoc, R.source_self, Category.id_comp]
    · intro y' hy
      rw [← Category.assoc, R.source_orthogonal (Or.inr (Ne.symm hy)), zero_comp]
  · intro x' hx
    exact Finset.sum_eq_zero fun y' _ => by
      rw [← Category.assoc, R.source_orthogonal (Or.inl (Ne.symm hx)), zero_comp]

theorem J_unitary (X Y : Obj C) : IsUnitary (R.J X Y) := by
  rw [isUnitary_iff]
  constructor
  · apply R.source_ext X Y
    intro x y
    rw [R.source_J_assoc, R.target_dagger_J, (R.μ_unitary _ _).hom_dagger_id_assoc,
      Category.comp_id]
  · apply R.target_ext X Y
    intro x y
    erw [R.target_dagger_J_assoc, R.source_J, (R.μ_unitary _ _).dagger_hom_id_assoc,
      Category.comp_id]

end UMTC.Ambient.Frame
