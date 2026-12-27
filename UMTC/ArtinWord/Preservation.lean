module

public import UMTC.ArtinWord.Compilation
public import UMTC.ArtinWord.Writhe
public import UMTC.Surgery.Signature
import UMTC.ArtinWord.ResolutionWrithe
import UMTC.ArtinWord.EmitWrithe

/-!
# The Artin word preserves weighted writhe

Both the resolution of block crossings and the insertion of spectator
strands preserve the signed crossing sum for arbitrary real weights.
-/

public section

open UMTC.Compiler UMTC.ArtinWord

namespace UMTC.Circuit.Gate.Pure

variable {A : Type} {X : Tree A} {g : Gate X X} (h : g.Pure)

theorem artinWord_writhe (x : Fin (X.width 0) → ℝ) :
    Crossing.writhe h.artinWord x = g.writhe (x ∘ X.order) := by
  change (Word.mk h.artinWord).writhe x = _
  rw [h.artinWord_mk, Flat.emit_writhe, resolve_writhe]
  rfl

end UMTC.Circuit.Gate.Pure
