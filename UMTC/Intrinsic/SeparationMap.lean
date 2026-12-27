module

public import UMTC.Intrinsic.Separation
public import UMTC.Intrinsic.GraphMap
public import UMTC.Intrinsic.WeightsMap
import UMTC.Calculus.Elementary

/-!
# Comparing the separated diagrams

Each factor is the ribbon trace of an endomorphism or the evaluation of
a closed graph. Both commute with realization.
-/

public section

open CategoryTheory TauCeti

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

theorem evaluatePiece_eq {A : Type} (ρ : A → C.system.Label)
    (p : Piece A) (u : p.Decorations C.system ρ) :
    C.evaluatePiece ρ p u = p.separated C.system ρ u := by
  cases p with
  | vacuum a => exact C.qtrace_map (X := Model.simple C.system (ρ a)) (u ())
  | cylinder a b => exact C.qtrace_map (X := Model.two C.system (ρ a) (ρ b)) (u ())
  | pants a b c => exact C.qtrace_map (X := Model.three C.system (ρ a) (ρ b) (ρ c)) (u ())
  | twist a => exact (C.qtrace_twist (ρ a)).trans (Model.qtrace_twist C.system (ρ a)).symm
  | network N => simp only [evaluatePiece, Piece.separated, graphAt_eq]

theorem separated_eq (L : BandLink) (ρ : L.Var → C.system.Label) (u : L.Decorations C.system ρ) :
    C.separated L ρ u = L.separated C.system ρ u := by
  unfold separated BandLink.separated
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ => ?_)
    (Finset.prod_congr rfl fun j _ => ?_)
  · exact (C.d_eq (ρ a)).trans (Model.qtrace_id_simple C.system (ρ a)).symm
  · exact C.evaluatePiece_eq ρ _ (fun i => u (.inr ⟨j, i⟩))

end UMTC.PresentedCategory
