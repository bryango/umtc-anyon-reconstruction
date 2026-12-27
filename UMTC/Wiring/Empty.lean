module

public import UMTC.Wiring.Rename
public import UMTC.Clear.Marked
public import UMTC.Compiler.Marked

/-!
# Circuits with no original strand colors

Opening a meridian uses a temporary strand name.
If the type of names is empty, all original tensor words have no ports.
We may therefore freely add a temporary name and leave every cycle unmarked.
-/

public section

noncomputable section

namespace UMTC.Circuit.Gate

variable {A : Type} [IsEmpty A]

private theorem empty_ports (X : Tree A) : IsEmpty (Wiring.rename (fun _ => ()) X).Port := by
  induction X with
  | empty => exact inferInstanceAs (IsEmpty Empty)
  | leaf a => exact isEmptyElim a
  | pair X Y hx hy =>
    exact inferInstanceAs (IsEmpty ((Wiring.rename (fun _ => ()) X).Port ⊕
      (Wiring.rename (fun _ => ()) Y).Port))

theorem framed_empty {X : Tree A} (g : Gate X X) :
    ∃ (b : FramedBraid) (m : Crossing.Cycle b.word → Option A),
      (∀ k, b.framing k = 0) ∧
        ∀ (C : UMTC.Category) (ρ : A → C.Label),
        b.marked C m ρ = Model.qtrace (g.eval (fun a => Model.simple C (ρ a))) := by
  let r := fun _ : A => ()
  let t := Wiring.relabel r g
  let : IsEmpty (Wiring.rename r X).Port := empty_ports X
  let : IsEmpty t.Cycle := ⟨fun c => isEmptyElim c.out⟩
  obtain ⟨Y, u, hu, h⟩ := t.clear
  obtain ⟨w, hw, he⟩ := hu.as_word
  refine ⟨⟨_, w, fun _ => 0⟩, fun _ => none, fun _ => rfl, fun C ρ => ?_⟩
  have ht : t.raw C = t.marked C t.named (fun _ => C.unit) := by
    simp only [raw, marked, Fintype.prod_empty]
  have hρ : (fun _ : Unit => Model.simple C C.unit) ∘ r = fun a => Model.simple C (ρ a) := by
    funext a
    exact isEmptyElim a
  simp only [FramedBraid.marked, zpow_zero, mul_one]
  refine (u.weighted_closure w hw he C (fun _ i => C.d i / C.D)).trans ?_
  change u.raw C = _
  rw [h, ht, marked_named, Wiring.relabel_trace, hρ]

end UMTC.Circuit.Gate
