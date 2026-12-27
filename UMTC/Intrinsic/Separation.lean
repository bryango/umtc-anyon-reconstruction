module

public import UMTC.Intrinsic.Graph
public import UMTC.Calculus.Exterior

/-!
# Evaluations in disjoint balls

After filling each band by two caps and each connecting tube by a pair
of bent vertices, the remaining closed diagrams are independent.
The ordinary meridian slots may still contain arbitrary endomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

/-- Evaluate one of the original balls, with the chosen vertices at its ends. -/
def evaluatePiece {A : Type} (ρ : A → C.system.Label) :
    (p : Piece A) → p.Decorations C.system ρ → ℂ
  | .vacuum _, u => C.qtrace (C.bases.toSums.functor.map (u ()))
  | .cylinder .., u => C.qtrace (C.bases.toSums.functor.map (u ()))
  | .pants .., u => C.qtrace (C.bases.toSums.functor.map (u ()))
  | .twist a, _ => C.qtrace (BalancedCategory.twist.hom.app (C.strand (ρ a)))
  | .network N, u => ∏ k, (Block.sig A).double (C.graphAt ρ) (N.word k)
      (fun i => u ⟨k, i⟩) (fun j => u (N.pair.symm ⟨k, j⟩))

/-- The split base circles and the closed diagrams in their original balls. -/
def separated (L : BandLink) (ρ : L.Var → C.system.Label) (u : L.Decorations C.system ρ) : ℂ :=
  (∏ a, C.qtrace (𝟙 (C.strand (ρ a)))) *
    ∏ j : L.Ball, C.evaluatePiece ρ (L.pieces.get j) (fun i => u (.inr ⟨j, i⟩))

/-- A slot accepts an endomorphism of the cable in the given ribbon category. -/
abbrev slots (L : BandLink) (ρ : L.Var → C.system.Label) (k : L.Port) :=
  let X := C.bases.T ((L.cable k).obj C.system ρ)
  (X ⟶ X)

end UMTC.PresentedCategory
