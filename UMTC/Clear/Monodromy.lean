module

public import UMTC.Clear.Closure
public import UMTC.Model.Summands

/-!
# A meridian from a double braiding

A projection on the auxiliary strand selects one simple summand.
Cyclicity of the trace and naturality of the double braiding remove
the two inclusion maps. The sum over these colors is the Kirby meridian.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC.Clear

variable {C : UMTC.Category}

/-- Projecting the traced strand onto a retract gives the monodromy on that retract. -/
theorem partialTrace_retract (X : Obj C) {S G : Obj C}
    (ι : S ⟶ G) (π : G ⟶ S) (h : ι ≫ π = 𝟙 S) :
    partialTrace X G (X ◁ (π ≫ ι) ≫ (β_ X G).hom ≫ (β_ G X).hom) =
      partialTrace X S ((β_ X S).hom ≫ (β_ S X).hom) := by
  apply qtrace_ext
  intro f
  rw [← qtrace_partialTrace_comp, ← qtrace_partialTrace_comp, whiskerLeft_comp,
    CategoryTheory.Category.assoc, ← whisker_exchange_assoc,
    qtrace_cyclic (X ◁ π)]
  simp only [CategoryTheory.Category.assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc X ι,
    BraidedCategory.braiding_naturality_left_assoc ι X, ← whiskerLeft_comp, h, whiskerLeft_id,
    CategoryTheory.Category.comp_id]

theorem generator_projection (s : C.Label) :
    central (generator C) (fun a => Tensor.delta a s) =
      dagger (incl (generator C) s) ≫ incl (generator C) s := by
  apply hom_ext
  intro x y
  rw [entry_comp, Fintype.sum_unique, entry_dagger, entry_incl, entry_incl,
    entry_central]
  change (if x = y then Tensor.delta x s else 0) = _
  by_cases h : s = x
  · subst s
    simp [Tensor.delta]
  · simp [Tensor.delta, h, Ne.symm h]

/-- The Kirby meridian is an ordinary double braiding on a new, closed strand. -/
theorem close_double (X : Obj C) :
    close ((β_ X (generator C)).hom ≫ (β_ (generator C) X).hom) = kirbyMap X := by
  unfold close kirbyMap
  refine Finset.sum_congr rfl fun s _ => congrArg ((C.d s / C.D) • ·) ?_
  rw [generator_projection, encircle_eq_partialTrace]
  exact partialTrace_retract X _ _ (incl_self (generator C) s)

end UMTC.Clear
