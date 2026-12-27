module

public import UMTC.Ambient.SumsBasic

/-!
# Compression to the simple summands

The inclusion matrices resolve the identity on both sides of a morphism.
Thus its matrix entries determine the morphism even when one sum is empty.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC.Ambient.Sums

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [DaggerCategory A] (R : Sums C A)
  {X Y : Obj C}

theorem ext {f g : R.T X ⟶ R.T Y}
    (h : ∀ x y, R.incl X x ≫ f ≫ dagger (R.incl Y y) =
      R.incl X x ≫ g ≫ dagger (R.incl Y y)) : f = g := by
  have hrow (x : X.ι) : R.incl X x ≫ f = R.incl X x ≫ g := by
    rw [← CategoryTheory.Category.comp_id (R.incl X x ≫ f),
      ← CategoryTheory.Category.comp_id (R.incl X x ≫ g), ← R.resolution Y]
    simp only [Preadditive.comp_sum, ← CategoryTheory.Category.assoc]
    exact Finset.sum_congr rfl fun y _ =>
      congrArg (· ≫ R.incl Y y) (by simpa only [CategoryTheory.Category.assoc] using h x y)
  rw [← CategoryTheory.Category.id_comp f, ← CategoryTheory.Category.id_comp g, ← R.resolution X]
  simp only [Preadditive.sum_comp, CategoryTheory.Category.assoc, hrow]

theorem extract (f : X ⟶ Y) (x : X.ι) (y : Y.ι) :
    R.incl X x ≫ R.map f ≫ dagger (R.incl Y y) =
      R.scalar (X.grade x) (Y.grade y) (entry f x y) := by
  unfold map
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp only [CategoryTheory.Category.assoc, R.isometry, CategoryTheory.Category.comp_id]
      rw [← CategoryTheory.Category.assoc, R.isometry, CategoryTheory.Category.id_comp]
    · intro v _ hv
      simp only [CategoryTheory.Category.assoc, R.orthogonal hv, comp_zero]
    · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    simp only [← CategoryTheory.Category.assoc, R.orthogonal (Ne.symm hu), zero_comp]
  · simp

/-- The chosen simple representative identifies unitarily with its singleton sum. -/
theorem simple_unitary (a : C.Label) : IsUnitary (R.incl (simple C a) default) := by
  rw [isUnitary_iff]
  refine ⟨R.isometry _ _, ?_⟩
  simpa only [Fintype.sum_unique] using R.resolution (simple C a)

def simpleIso (a : C.Label) : R.S a ≅ R.T (simple C a) where
  hom := R.incl (simple C a) default
  inv := dagger (R.incl (simple C a) default)
  hom_inv_id := R.isometry _ _
  inv_hom_id := ((isUnitary_iff _).mp (R.simple_unitary a)).2

end UMTC.Ambient.Sums
