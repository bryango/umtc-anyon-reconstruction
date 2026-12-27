module

public import UMTC.ArtinWord.Action
public import UMTC.Compiler.Expand
public import UMTC.Compiler.Close

/-!
# Compiling parenthesized braids into Artin words

Every ordinary braid expression produces a single framed braid.
The word, its permutation and its framing are independent of the category.
Closing it in the three-sphere contributes the usual inverse total dimension.
-/

public section

open CategoryTheory
open UMTC.Compiler UMTC.ArtinWord

namespace UMTC.Circuit.Gate

variable {A : Type} {X Y : Tree A}

/-- Compile an elementary braid with any number of preceding strands. -/
theorem Elementary.compile {g : Gate X Y} (h : g.Elementary) (n : ℕ) :
    ∃ w, Matches g n w := ⟨_, resolve_matches g h.pure n⟩

/-- The same enumeration identifies the permutation and the categorical action. -/
theorem Pure.as_word {g : Gate X X} (h : g.Pure) :
    ∃ w : List (Crossing (X.width 0)),
      (∀ p, Crossing.permutation w (X.order p) = X.order (g.perm p)) ∧
      ∀ C : UMTC.Category, Model.braidMapWord C w ≫ (X.collapse C).hom =
        (X.collapse C).hom ≫ g.eval (fun _ => Model.generator C) :=
  ⟨h.artinWord, h.artinWord_perm, h.artinWord_eval⟩

/-- Closing the explicit word gives the Kirby sum of the original gate. -/
theorem Pure.artinClosure_eval {g : Gate X X} (h : g.Pure) (C : UMTC.Category) :
    C.toData.braidSum h.artinClosure = C.D⁻¹ * g.raw C :=
  g.raw_eq_braidSum h.artinWord h.artinWord_perm h.artinWord_eval C

/-- The Kirby sum of a pure expression is represented by an ordinary closed braid. -/
theorem Pure.compile {g : Gate X X} (h : g.Pure) :
    ∃ b : FramedBraid, ∀ C : UMTC.Category, C.toData.braidSum b = C.D⁻¹ * g.raw C :=
  ⟨h.artinClosure, h.artinClosure_eval⟩

end UMTC.Circuit.Gate
