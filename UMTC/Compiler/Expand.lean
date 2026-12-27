module

public import UMTC.Compiler.Elementary
public import UMTC.ArtinWord.Resolution
import UMTC.ArtinWord.ResolutionEval

/-!
# Resolving a block crossing into elementary crossings

The explicit resolution splits a block by the two hexagons and
removes crossings with the tensor unit by unitors. Every crossing
in its output exchanges two individual strands.
-/

public section

open UMTC.ArtinWord

namespace UMTC.Circuit.Gate

variable {A : Type} {X Y : Tree A}

theorem Elementary.pure {g : Gate X Y} (h : g.Elementary) : g.Pure := by
  induction h with
  | seq _ _ hf hg | par _ _ hf hg => exact ⟨hf, hg⟩
  | _ => trivial

theorem elementary_gate (f : Flat X Y) : f.gate.Elementary := by
  induction f with
  | id X => exact .id X
  | left X => exact .left X
  | unleft X => exact .unleft X
  | right X => exact .right X
  | unright X => exact .unright X
  | assoc X Y Z => exact .assoc X Y Z
  | unassoc X Y Z => exact .unassoc X Y Z
  | cross neg a b =>
    cases neg
    · exact .over a b
    · exact .under a b
  | seq _ _ hf hg => exact .seq hf hg
  | par _ _ hf hg => exact .par hf hg

/-- Every ordinary braid expands to a sequence of structural isomorphisms
and elementary crossings, uniformly in the category and strand colors. -/
theorem Pure.expand {g : Gate X Y} (h : g.Pure) :
    ∃ f : Gate X Y, f.Elementary ∧ f.perm = g.perm ∧
      ∀ (C : UMTC.Category) (S : A → Model.Obj C), f.eval S = g.eval S :=
  ⟨(resolve g h).gate, elementary_gate _, resolve_perm g h, resolve_eval g h⟩

end UMTC.Circuit.Gate
