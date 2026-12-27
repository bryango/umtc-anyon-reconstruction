module

public import UMTC.Recouple.Associator

/-!
# The metric and braiding graphs

Two bent vertices joined directly give the trace pairing.
Exchanging their first two strands instead inserts one braiding.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model

namespace UMTC.Recouple

variable (C : UMTC.Category)

theorem metric_overlap (a b c : C.Label) (i j : C.Index) :
    bent C a b c i ≫ dagger (bent C a b c j) =
      graphValue C (.metric a b c) ![i] ![j] • 𝟙 (unitObj C) := by
  have h := trace_overlap (splitMap C a b c i) (𝟙 _) (splitMap C a b c j)
  rw [id_whiskerRight, CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp] at h
  exact h

theorem braid_overlap (a b c : C.Label) (i j : C.Index) :
    bent C a b c i ≫ (β_ (simple C a) (simple C b)).hom ▷ dual (simple C c) ≫
      dagger (bent C b a c j) =
      graphValue C (.braid a b c) ![i] ![j] • 𝟙 (unitObj C) :=
  trace_overlap (splitMap C a b c i) (β_ (simple C a) (simple C b)).hom (splitMap C b a c j)

/-- Reflection of an elementary graph gives the conjugate matrix entry. -/
theorem reverse_overlap {A : Type} (S : A → Obj C) {X Y : Circuit.Tree A}
    (g : Gate X Y) (x : 𝟙_ (Obj C) ⟶ X.obj S) (y : 𝟙_ (Obj C) ⟶ Y.obj S) {z : ℂ}
    (h : x ≫ g.eval S ≫ dagger y = z • 𝟙 (𝟙_ (Obj C))) :
    y ≫ g.reverse.eval S ≫ dagger x = star z • 𝟙 (𝟙_ (Obj C)) := by
  simpa only [dagger_comp, dagger_dagger, dagger_smul, dagger_id, Gate.eval_reverse,
    CategoryTheory.Category.assoc] using congrArg dagger h

end UMTC.Recouple
