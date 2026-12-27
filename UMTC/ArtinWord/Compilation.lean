module

public import UMTC.ArtinWord.Resolution
public import UMTC.ArtinWord.Emit
import UMTC.Circuit.Cycles
import UMTC.Circuit.Naturality

/-!
# The Artin word of an ordinary braid

Read the input leaves from left to right. Resolve each block crossing,
discard the changes of parentheses and list the adjacent crossings
in order. A marked input port singles out its cycle in the closure.
-/

@[expose] public section

noncomputable section

open UMTC.Compiler UMTC.ArtinWord
open scoped Classical

namespace UMTC.Compiler.Word

variable {n : ℕ}

/-- Read a word whose source and target have the same width. -/
def letters (w : Word n n) : List (Crossing n) := by
  cases w with | mk x => exact x

theorem mk_letters (w : Word n n) : Word.mk w.letters = w := by
  cases w
  rfl

end UMTC.Compiler.Word

namespace UMTC.Circuit.Gate.Pure

variable {A : Type} {X : Tree A} {g : Gate X X} (h : g.Pure)

/-- The adjacent crossings produced by resolving and flattening a gate. -/
def artinWord : List (Crossing (X.width 0)) := ((resolve g h).emit 0).letters

theorem artinWord_mk : Word.mk h.artinWord = (resolve g h).emit 0 := Word.mk_letters _

/-- The emitted permutation is the original strand permutation in leaf order. -/
theorem artinWord_perm (p : X.Port) :
    Crossing.permutation h.artinWord (X.order p) = X.order (g.perm p) := by
  change (Word.mk h.artinWord).perm _ = _
  rw [h.artinWord_mk, ← resolve_perm g h]
  exact (resolve g h).emit_strand 0 p

/-- Close the word with its diagram framing. -/
def artinClosure : FramedBraid := ⟨_, h.artinWord, fun _ => 0⟩

/-- Give the component through the chosen port the additional twists `t`. -/
def artinFramed (p : X.Port) (t : ℤ) : FramedBraid :=
  ⟨_, h.artinWord, fun k => if k = Crossing.cycle h.artinWord (X.order p) then t else 0⟩

/-- Read the name of one of the strands on a component of the closure. -/
def artinMark (k : Crossing.Cycle h.artinWord) : A := X.name (X.order.symm k.out)

/-- Every input on the same component carries the same name. -/
theorem artinMark_apply (p : X.Port) :
    h.artinMark (Crossing.cycle h.artinWord (X.order p)) = X.name p := by
  let name := X.name ∘ X.order.symm
  have step : ∀ i, name (Crossing.permutation h.artinWord i) = name i := by
    intro i
    obtain ⟨q, rfl⟩ := X.order.surjective i
    simp only [name, Function.comp_apply, h.artinWord_perm, Equiv.symm_apply_apply, g.name_perm]
  exact (cycleOut _ name step (X.order p)).trans (congrArg X.name (X.order.symm_apply_apply p))

end UMTC.Circuit.Gate.Pure
