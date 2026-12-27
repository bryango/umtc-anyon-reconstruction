module

public import UMTC.ArtinWord.Flat
public import UMTC.Compiler.Suffix

/-!
# Artin words of parenthesized braids

An elementary crossing exchanges the two strands appended to the prefix.
Juxtaposition first acts on the left block with the right block held fixed,
then acts on the right block with all earlier strands as its prefix.
-/

@[expose] public section

noncomputable section

open UMTC.Compiler UMTC.Circuit UMTC.Circuit.Tree

namespace UMTC.ArtinWord.Flat

variable {A : Type} {X Y : Circuit.Tree A}

/-- Read the braid as a word in adjacent crossings after an initial block of strands. -/
def emit : {X Y : Circuit.Tree A} → Flat X Y → (n : ℕ) → Word (X.width n) (Y.width n)
  | _, _, .id _, _ => .refl _
  | _, _, .seq f g, n => (emit f n).trans (emit g n)
  | _, _, @Flat.par _ _ Y X' _ f g, n => ((emit f n).suffix X').trans (emit g (Y.width n))
  | _, _, .assoc .., _ => .refl _
  | _, _, .unassoc .., _ => .refl _
  | _, _, .left _, _ => .refl _
  | _, _, .unleft _, _ => .refl _
  | _, _, .right _, _ => .refl _
  | _, _, .unright _, _ => .refl _
  | _, _, .cross neg _ _, n => .last n neg

/-- Every strand of the initial block is fixed. -/
theorem emit_prefix (f : Flat X Y) (n : ℕ) (i : Fin n) :
    (f.emit n).perm (X.flat n (.inl i)) = Y.flat n (.inl i) := by
  induction f generalizing n with
  | id | assoc | unassoc | left | unleft | right | unright => rfl
  | seq f g ihf ihg =>
    rw [emit, Word.perm_trans, Equiv.trans_apply, ihf, ihg]
  | par f g ihf ihg =>
    erw [emit, Word.perm_trans, Equiv.trans_apply, flat_pair_inl, Word.perm_suffix_inl,
      ihf, ihg, flat_pair_inl]
  | cross neg a b =>
    erw [emit, flat_pair_inl, flat_leaf_inl, flat_leaf_inl, Word.perm_last_castSucc_castSucc]
    rfl

/-- Each input of the braid reaches the output prescribed by the circuit. -/
theorem emit_strand (f : Flat X Y) (n : ℕ) (p : X.Port) :
    (f.emit n).perm (X.flat n (.inr p)) = Y.flat n (.inr (f.gate.perm p)) := by
  induction f generalizing n with
  | id | unleft | unright => rfl
  | assoc => rcases p with (p|p)|p <;> rfl
  | unassoc => rcases p with p|p|p <;> rfl
  | left =>
    rcases p with p|p
    · exact Empty.elim p
    · rfl
  | right =>
    rcases p with p|p
    · rfl
    · exact Empty.elim p
  | seq f g ihf ihg =>
    rw [emit, Word.perm_trans, Equiv.trans_apply, ihf, ihg, gate, Gate.perm, Equiv.trans_apply]
  | par f g ihf ihg =>
    rcases p with p|p
    · erw [emit, Word.perm_trans, Equiv.trans_apply, flat_pair_left, Word.perm_suffix_inl, ihf,
        g.emit_prefix, gate, Gate.perm, flat_pair_left]
    · erw [emit, Word.perm_trans, Equiv.trans_apply, flat_pair_right, Word.perm_suffix_inr,
        ihg, gate, Gate.perm, flat_pair_right]
  | cross neg a b =>
    rcases p with p|p
    · erw [emit, flat_pair_left, flat_leaf_inr, flat_leaf_inl, Word.perm_last_castSucc]
      cases neg <;> rfl
    · erw [emit, flat_pair_right, flat_leaf_inr, Word.perm_last_last]
      cases neg <;> exact (flat_leaf_inl (n+1) a (Fin.last n)).symm

end UMTC.ArtinWord.Flat
