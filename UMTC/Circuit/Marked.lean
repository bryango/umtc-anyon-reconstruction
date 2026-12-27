module

public import UMTC.Circuit.Raw

/-!
# Marked braid closures

A marked component carries the chosen simple color.
Unmarked components carry the normalized Kirby color.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace UMTC

variable {A : Type}

namespace Circuit

def markWeight (C : UMTC.Category) (ρ : A → C.Label) : Option A → C.Label → ℂ
  | none, i => C.d i / C.D
  | some a, i => if i = ρ a then 1 else 0

def Gate.marked {X : Tree A} (g : Gate X X) (C : UMTC.Category)
    (mark : g.Cycle → Option A) (ρ : A → C.Label) : ℂ :=
  ∑ x : g.Cycle → C.Label, (∏ k, markWeight C ρ (mark k) (x k)) *
    Model.qtrace (X.color C (x ∘ g.cycle) ≫ g.eval (fun _ => Model.generator C))

end Circuit

def FramedBraid.marked (b : FramedBraid) (C : UMTC.Category)
    (m : Crossing.Cycle b.word → Option A) (ρ : A → C.Label) : ℂ :=
  ∑ x : Crossing.Cycle b.word → C.Label,
    (∏ k, Circuit.markWeight C ρ (m k) (x k) * C.twist (x k) ^ b.framing k) *
      Model.closedBraid C b.word (x ∘ Crossing.cycle b.word)

end UMTC
