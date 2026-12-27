module

public import UMTC.ArtinWord.Compilation
public import UMTC.Compiler.Composition
import UMTC.ArtinWord.ResolutionEval

/-!
# Action of the emitted Artin word

The structural changes of parentheses act by the canonical comparison
with the left comb. Each elementary crossing acts by its Artin generator.
Thus the explicit word and the original gate have the same evaluation
for every choice of category.
-/

public section

open CategoryTheory MonoidalCategory
open UMTC.Circuit UMTC.Compiler UMTC.ArtinWord

namespace UMTC.ArtinWord.Flat

variable {A : Type} {X Y : Circuit.Tree A}

/-- Evaluation commutes with the insertion of the spectator strands. -/
theorem emit_matches (f : Flat X Y) (n : ℕ) : Matches f.gate n (f.emit n) := by
  induction f generalizing n with
  | id X => exact Matches.identity X n
  | left X => exact Matches.left X n
  | unleft X => exact Matches.unleft X n
  | right X => exact Matches.right X n
  | unright X => exact Matches.unright X n
  | assoc X Y Z => exact Matches.assoc X Y Z n
  | unassoc X Y Z => exact Matches.unassoc X Y Z n
  | cross neg a b =>
    cases neg
    · exact Matches.over n a b
    · exact Matches.under n a b
  | seq f g hf hg => exact (hf n).seq (hg n)
  | @par X Y X' Y' f g hf hg => exact (hf n).par (hg (Y.width n))

end UMTC.ArtinWord.Flat

namespace UMTC.ArtinWord

/-- The explicit word matches the original gate after any fixed prefix. -/
theorem resolve_matches {A : Type} {X Y : Circuit.Tree A} (g : Gate X Y) (h : g.Pure) (n : ℕ) :
    Matches g n ((resolve g h).emit n) where
  prefix_pos := (resolve g h).emit_prefix n
  strand p := by
    rw [← resolve_perm g h]
    exact (resolve g h).emit_strand n p
  compare C := by
    rw [← resolve_eval g h C (fun _ => Model.generator C)]
    exact ((resolve g h).emit_matches n).compare C

end UMTC.ArtinWord

namespace UMTC.Circuit.Gate.Pure

variable {A : Type}

/-- The categorical action of the word defined by the combinatorial recursion. -/
theorem artinWord_eval {X : Circuit.Tree A} {g : Gate X X} (h : g.Pure) (C : UMTC.Category) :
    Model.braidMapWord C h.artinWord ≫ (X.collapse C).hom =
      (X.collapse C).hom ≫ g.eval (fun _ => Model.generator C) := by
  change (Word.mk h.artinWord).eval C ≫ ((X.attach C 0).hom ≫ (λ_ (X.full C)).hom) =
    ((X.attach C 0).hom ≫ (λ_ (X.full C)).hom) ≫ g.eval _
  rw [h.artinWord_mk]
  erw [← CategoryTheory.Category.assoc, (resolve_matches g h 0).compare,
    CategoryTheory.Category.assoc, leftUnitor_naturality,
    CategoryTheory.Category.assoc]
  rfl

end UMTC.Circuit.Gate.Pure
