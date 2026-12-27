module

public import UMTC.Foundation.Standard
public import UMTC.Braid.Definitions

/-!
# Framed braid closures in a given ribbon category

Take the orthogonal sum of the simples as generator.
Input projectors fix the colors, constant on each cycle of the braid.
A positive crossing reassociates, braids two adjacent strands and reassociates back.
A negative crossing is the adjoint.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.UnitaryModularCategory

variable (C : UnitaryModularCategory) {n : ℕ}

/-- One copy of each simple representative. -/
def braidGenerator : C.Carrier := C.A.T C.Label id

/-- Projection onto the summand of color a. -/
def braidProjection (a : C.Label) : C.braidGenerator ⟶ C.braidGenerator :=
  dagger (C.sums.incl id a) ≫ C.sums.incl id a

/-- Left-associated product of the generating object with the unit at its root. -/
def braidComb : ℕ → C.Carrier
  | 0 => 𝟙_ C.Carrier
  | n + 1 => braidComb n ⊗ C.braidGenerator

/-- Orthogonal projection onto the specified strand colors. -/
def braidColor : (n : ℕ) → (Fin n → C.Label) → (C.braidComb n ⟶ C.braidComb n)
  | 0, _ => 𝟙 _
  | n + 1, x => braidColor n (Fin.init x) ⊗ₘ C.braidProjection (x (Fin.last n))

def braidLast (X : C.Carrier) :
    (X ⊗ C.braidGenerator) ⊗ C.braidGenerator ⟶ (X ⊗ C.braidGenerator) ⊗ C.braidGenerator :=
  (α_ X _ _).hom ≫ X ◁ (β_ C.braidGenerator C.braidGenerator).hom ≫ (α_ X _ _).inv

def braidSigned (X : C.Carrier) (neg : Bool) :
    (X ⊗ C.braidGenerator) ⊗ C.braidGenerator ⟶ (X ⊗ C.braidGenerator) ⊗ C.braidGenerator :=
  if neg then TauCeti.dagger (C.braidLast X) else C.braidLast X

def braidSurrounded (l : ℕ) (neg : Bool) :
    (r : ℕ) → (C.braidComb (l+2+r) ⟶ C.braidComb (l+2+r))
  | 0 => C.braidSigned (C.braidComb l) neg
  | r + 1 => braidSurrounded l neg r ⊗ₘ 𝟙 C.braidGenerator

def braidArtin (g : Crossing n) : C.braidComb n ⟶ C.braidComb n := by
  rcases g with ⟨l,r,rfl,b⟩
  exact C.braidSurrounded l b r

def braidWord : List (Crossing n) → (C.braidComb n ⟶ C.braidComb n)
  | [] => 𝟙 _
  | g :: w => C.braidArtin g ≫ braidWord w

/-- Close the colored braid with the canonical ribbon trace. -/
def closedBraid (w : List (Crossing n)) (x : Fin n → C.Label) : ℂ :=
  C.qtrace (C.braidColor n x ≫ C.braidWord w)

/-- Kirby sum over components with their additional framing twists. -/
def surgeryBraid (b : FramedBraid) : ℂ :=
  (C.D ^ (Fintype.card (Crossing.Cycle b.word) + 1))⁻¹ *
    ∑ x : Crossing.Cycle b.word → C.Label,
      (∏ k, C.d (x k) * C.twist (x k) ^ b.framing k) *
        C.closedBraid b.word (x ∘ Crossing.cycle b.word)

end UMTC.UnitaryModularCategory
