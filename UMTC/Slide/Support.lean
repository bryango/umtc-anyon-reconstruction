module

public import UMTC.Slide.Split

/-!
# Testing morphisms against simple summands

Each splitting is a partial isometry, including when its formal index lies
outside the chosen channel. The projections to the simple summands detect
equality, and the ribbon trace recovers scalars on each simple object.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC.Slide

theorem split_partial (C : UMTC.Category) (a i j : C.Label) (k : C.Index) :
    let v := splitMap C a i j k
    v ≫ dagger v ≫ v = v := by
  dsimp only
  rw [← CategoryTheory.Category.assoc]
  apply hom_ext
  intro x p
  change Pair (simple C a) (simple C i) at p
  rw [entry_comp, Fintype.sum_unique, entry_comp, entry_splitMap, entry_splitMap]
  split
  · rename_i h
    rw [Fintype.sum_eq_single p]
    · simp [h]
    · intro q hq
      have hqk : q.i ≠ k := fun he =>
        hq (Pair.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) (he.trans h.1.symm))
      simp [hqk]
  · rw [mul_zero]

variable {C : UMTC.Category}

theorem simple_test {X : Obj C} {f g : X ⟶ X}
    (h : ∀ (i : C.Label) (u : X ⟶ simple C i), f ≫ u = g ≫ u) : f = g := by
  rw [← CategoryTheory.Category.comp_id f, ← CategoryTheory.Category.comp_id g,
    ← Model.resolution X]
  simp only [Preadditive.comp_sum, ← CategoryTheory.Category.assoc, h]

theorem qtrace_as_scalar {i : C.Label} (f : simple C i ⟶ simple C i) :
    C.d i • f = qtrace f • 𝟙 (simple C i) := by
  rw [qtrace_simple, mul_smul]
  exact congrArg (C.d i • ·) (simple_scalar f)

end UMTC.Slide
