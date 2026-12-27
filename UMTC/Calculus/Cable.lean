module

public import UMTC.Calculus.Definitions
public import UMTC.Surgery.Diagrams

/-!
# Local pieces of a colored exterior

Cut a small ball out of the interior of each meridian.
Each exposed cable accepts an endomorphism of the corresponding tensor word.
Inserting separated cups or bent vertices in every connecting cable
leaves a disjoint union of closed ribbon graphs.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC

/-- The two types of connecting tubes and the three elementary trace cables. -/
inductive Cable (A : Type)
  | band (a : A)
  | tube (t : Channel A)
  | one (a : A)
  | pair (a b : A)
  | triple (a b c : A)

namespace Cable

open Model

variable {A : Type} (C : UMTC.Category) (ρ : A → C.Label)

/-- Tensor word inside the meridian, read from bottom to top. -/
def obj : Cable A → Obj C
  | .band a => two C (ρ a) (ρ a)
  | .tube (a,b,c) => three C (ρ a) (ρ b) (ρ c)
  | .one a => simple C (ρ a)
  | .pair a b => two C (ρ a) (ρ b)
  | .triple a b c => three C (ρ a) (ρ b) (ρ c)

abbrev Op (k : Cable A) := (k.obj C ρ ⟶ k.obj C ρ)

/-- Local decorations after separating the ends of the connecting tubes.
The ordinary trace cables can be decorated by an arbitrary endomorphism. -/
def Decoration : Cable A → Type
  | .band _ => Unit
  | .tube _ => C.Index
  | .one a => simple C (ρ a) ⟶ simple C (ρ a)
  | .pair a b => two C (ρ a) (ρ b) ⟶ two C (ρ a) (ρ b)
  | .triple a b c => three C (ρ a) (ρ b) (ρ c) ⟶ three C (ρ a) (ρ b) (ρ c)

def insert : (k : Cable A) → k.Decoration C ρ → k.Op C ρ
  | .band a, _ => rankOne (cup (simple C (ρ a)))
  | .tube (a,b,c), i => rankOne (bent C (ρ a) (ρ b) (ρ c) i)
  | .one _, f | .pair .., f | .triple .., f => f

/-- Only a three-strand tube requires a sum over splittings. -/
def Choice : Cable A → Type
  | .tube _ => C.Index
  | _ => Unit

instance choiceFintype (k : Cable A) : Fintype (k.Choice C) := by
  cases k <;> simp only [Choice] <;> infer_instance

def decorate : (k : Cable A) → k.Choice C → k.Decoration C ρ
  | .tube _, i => i
  | .band _, _ => ()
  | .one a, _ => vacuum (simple C (ρ a))
  | .pair a b, _ => vacuum (two C (ρ a) (ρ b))
  | .triple a b c, _ => vacuum (three C (ρ a) (ρ b) (ρ c))

def factor : Cable A → ℂ
  | .band a => C.tube (ρ a)
  | .tube t => C.tube (ρ t.2.2)
  | _ => C.D

end Cable

namespace Model

variable {A : Type} (C : UMTC.Category) (ρ : A → C.Label)

/-- Closed ribbon diagrams on a family of marked labels. -/
def graphAt : (Block.sig A).Family C.Index
  | .metric a b c => graphValue C (.metric (ρ a) (ρ b) (ρ c))
  | .braid a b c => graphValue C (.braid (ρ a) (ρ b) (ρ c))
  | .assoc a b c d e f => graphValue C (.assoc (ρ a) (ρ b) (ρ c) (ρ d) (ρ e) (ρ f))

end Model

namespace Piece

open Model

variable {A : Type}

/-- One port for each of the local meridians in the piece. -/
def Port : Piece A → Type
  | .network N => Wiring.Out N.word
  | .twist _ => Empty
  | _ => Unit

instance portFintype (p : Piece A) : Fintype p.Port := by
  cases p <;> simp only [Port] <;> infer_instance

def cable : (p : Piece A) → p.Port → Cable A
  | .network N, i => .tube (Wiring.src N.word i)
  | .vacuum a, _ => .one a
  | .cylinder a b, _ => .pair a b
  | .pants a b c, _ => .triple a b c
  | .twist _, i => nomatch i

variable (C : UMTC.Category) (ρ : A → C.Label)

abbrev Decorations (p : Piece A) := ∀ k, (p.cable k).Decoration C ρ
abbrev Choices (p : Piece A) := ∀ k, (p.cable k).Choice C

/-- Evaluation after the connecting tubes have been separated.
Every expression here is a quantum trace of actual morphisms in the model. -/
def separated : (p : Piece A) → p.Decorations C ρ → ℂ
  | .vacuum a, u => qtrace (X := simple C (ρ a)) (u ())
  | .cylinder a b, u => qtrace (X := two C (ρ a) (ρ b)) (u ())
  | .pants a b c, u => qtrace (X := three C (ρ a) (ρ b) (ρ c)) (u ())
  | .twist a, _ => qtrace (twistMap (simple C (ρ a)))
  | .network N, u => ∏ k, (Block.sig A).double (graphAt C ρ) (N.word k)
      (fun i => u ⟨k, i⟩) (fun j => u (N.pair.symm ⟨k, j⟩))

end Piece

end UMTC
