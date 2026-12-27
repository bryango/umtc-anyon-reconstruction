module

public import UMTC.Recouple.Gate

/-!
# The morphisms exposing the internal edges

Writing the three subdiagrams as morphisms permits the snake identity
to be used before specializing the external strands to simple labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Recouple

variable {C : UMTC.Category}

def pullMap (H E' E K : Obj C) : (H ⊗ E') ⊗ (E ⊗ K) ⟶ (H ⊗ K) ⊗ (E' ⊗ E) :=
  (α_ H E' (E ⊗ K)).hom ≫ H ◁ (α_ E' E K).inv ≫
    H ◁ (β_ (E' ⊗ E) K).hom ≫ (α_ H K (E' ⊗ E)).inv

def leftMap (H E' E B D' : Obj C) :
    (H ⊗ E') ⊗ ((E ⊗ B) ⊗ D') ⟶ ((H ⊗ B) ⊗ D') ⊗ (E' ⊗ E) :=
  (H ⊗ E') ◁ (α_ E B D').hom ≫
    pullMap H E' E (B ⊗ D') ≫ (α_ H B D').inv ▷ (E' ⊗ E)

def rightMap (H F' A F D' : Obj C) :
    (H ⊗ F') ⊗ ((A ⊗ F) ⊗ D') ⟶ ((A ⊗ H) ⊗ D') ⊗ (F' ⊗ F) :=
  (H ⊗ F') ◁ (α_ A F D').hom ≫
    (α_ (H ⊗ F') A (F ⊗ D')).inv ≫
    (β_ (H ⊗ F') A).hom ▷ (F ⊗ D') ≫
    (α_ A (H ⊗ F') (F ⊗ D')).hom ≫
    A ◁ pullMap H F' F D' ≫
    (α_ A (H ⊗ D') (F' ⊗ F)).inv ≫
    (α_ A H D').inv ▷ (F' ⊗ F)

end UMTC.Recouple
