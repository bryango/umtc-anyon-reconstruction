module

public import UMTC.ArtinWord.Word
public import UMTC.ArtinWord.Emit
public import UMTC.ArtinWord.Writhe

/-!
# Weighted writhe of the emitted Artin word

The prefix contains only spectator strands.
In a composite, the permutation carries the weights to the next crossing.
In a tensor product, each factor sees only its own strands.
-/

public section

open UMTC.Circuit UMTC.Circuit.Tree UMTC.Compiler

namespace UMTC.ArtinWord

variable {A : Type} {X Y : Circuit.Tree A}

theorem Flat.emit_writhe (f : Flat X Y) (n : ℕ) (x : Fin (X.width n) → ℝ) :
    (f.emit n).writhe x = f.gate.writhe (fun i => x (X.flat n (.inr i))) := by
  induction f generalizing n with
  | id | left | unleft | right | unright | assoc | unassoc => rfl
  | cross neg a b =>
    let : Unique (leaf a).Port := inferInstanceAs (Unique Unit)
    let : Unique (leaf b).Port := inferInstanceAs (Unique Unit)
    erw [Flat.emit, Word.writhe_last]
    cases neg <;> simp [Flat.gate, Gate.writhe] <;> erw [flat_leaf_inl] <;> rfl
  | @seq X Y Z f g ihf ihg =>
    erw [Flat.emit, Word.writhe_trans, ihf, ihg, Flat.gate, Gate.writhe]
    refine congrArg (_ + ·) (congrArg g.gate.writhe ?_)
    funext i
    simp only [Function.comp_apply]
    apply congrArg x
    erw [Equiv.symm_apply_eq, f.emit_strand, Equiv.apply_symm_apply]
  | @par X Y X' Y' f g ihf ihg =>
    erw [Flat.emit, Word.writhe_trans, Word.writhe_suffix, ihf, ihg, Flat.gate, Gate.writhe]
    refine congrArg (_ + ·) (congrArg g.gate.writhe ?_)
    funext i
    simp only [Function.comp_apply]
    apply congrArg x
    erw [Equiv.symm_apply_eq]
    exact ((f.emit n).perm_suffix_inr X' i).symm

end UMTC.ArtinWord
