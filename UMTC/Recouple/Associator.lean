module

public import UMTC.Recouple.Overlap
public import UMTC.Recouple.Left
public import UMTC.Recouple.Right

/-!
# The associator as the vacuum matrix element of a braid

The two auxiliary pairs account for the internal edges of the fusion trees.
Exposing them at opposite ends and closing gives the trace of the
associator between the corresponding left and right splittings.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model

namespace UMTC.Recouple

variable (C : UMTC.Category)

theorem overlap (a b c d e f : C.Label) (i j k l : C.Index) :
    join (join (bent C a b e i) (bent C e c d j)) (dagger (cap (simple C f))) ≫
      (gate (.leaf a) (.leaf b) (.leaf c) (.leaf (C.duality.dual d)) (.leaf e)
        (.leaf (C.duality.dual e)) (.leaf f) (.leaf (C.duality.dual f))).eval (simple C) ≫
      dagger (join (join (bent C b c f k) (bent C a f d l)) (dagger (cap (simple C e)))) =
      graphValue C (.assoc a b c d e f) ![i,j] ![k,l] • 𝟙 (unitObj C) := by
  erw [gate_eval, middle_comp]
  erw [left_close (splitMap C a b e i) (bent C e c d j),
    right_close (splitMap C b c f k) (bent C a f d l)]
  have h := trace_overlap (leftSplit C a b c d e i j)
      (α_ (simple C a) (simple C b) (simple C c)).hom
      (rightSplit C a b c d f k l)
  unfold leftSplit rightSplit at h
  rw [comp_whiskerRight, comp_whiskerRight, ← CategoryTheory.Category.assoc (cup _),
    ← CategoryTheory.Category.assoc (cup _) ((splitMap C a f d l) ▷ _)] at h
  exact h

end UMTC.Recouple
