module

public import UMTC.Surgery.Network
import Mathlib.Tactic.FinCases

/-!
# Colors of the strands after tubing

The two ends of each local edge have the same color,
as do the two ends of each tube.
Thus the color of a component is independent of the point used to read it.
-/

public section

namespace UMTC

namespace Block

variable {A : Type}

private def edgeColor (t : Block A) (k : ℕ) : A :=
  match t with
  | .metric a b c | .braid a b c => if k = 0 then a else if k = 1 then b else c
  | .assoc a b c d e f =>
    match k with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | 4 => e
    | _ => f

private def legColor (t : Channel A) (r : Fin 3) : A :=
  if r = 0 then t.1 else if r = 1 then t.2.1 else t.2.2

private theorem edge_pos (t : Block A) (k : Fin t.arity) (r : Fin 3) :
    edgeColor t (t.edge false k.val r) = legColor (t.positive k) r := by
  cases t <;> simp only [arity] at k <;> fin_cases k <;> fin_cases r <;> rfl

private theorem edge_neg (t : Block A) (k : Fin t.arity) (r : Fin 3) :
    edgeColor t (t.edge true k.val r) = legColor (t.negative k) r := by
  cases t <;> simp only [arity] at k <;> fin_cases k <;> fin_cases r <;> rfl

private theorem edge_source (t : Signed A) (k : Fin ((sig A).signed.pos t)) (r : Fin 3) :
    edgeColor t.1 (t.1.edge t.2 k.val r) = legColor (source t k) r := by
  rcases t with ⟨t, _ | _⟩
  · exact edge_pos t k r
  · exact edge_neg t k r

private theorem edge_target (t : Signed A) (k : Fin ((sig A).signed.neg t)) (r : Fin 3) :
    edgeColor t.1 (t.1.edge (!t.2) k.val r) = legColor (target t k) r := by
  rcases t with ⟨t, _ | _⟩
  · exact edge_neg t k r
  · exact edge_pos t k r

end Block

namespace Network

variable {A : Type} (N : Network A)

private theorem color_endpoint (s : N.Strand) (i : Bool) :
    Block.edgeColor (N.word (N.endpoint s i).1).1 (N.endpoint s i).2 = N.color s := by
  cases i
  · exact Block.edge_source (N.word s.1.1) s.1.2 s.2
  · refine (Block.edge_target (N.word (N.pair s.1).1) (N.pair s.1).2 s.2).trans ?_
    exact congrArg (fun t => Block.legColor t s.2) (N.valid s.1).symm

theorem color_adjacent {s t : N.Strand} (h : N.Adjacent s t) : N.color s = N.color t := by
  obtain ⟨i, j, hij⟩ := h
  rw [← N.color_endpoint s i, ← N.color_endpoint t j, hij]

theorem componentColor_mk (s : N.Strand) :
    N.componentColor (Quot.mk N.Adjacent s) = N.color s := by
  let g : N.Component → A := Quot.lift N.color (fun _ _ => N.color_adjacent)
  exact congrArg g (Quot.out_eq (Quot.mk N.Adjacent s))

end Network

end UMTC
