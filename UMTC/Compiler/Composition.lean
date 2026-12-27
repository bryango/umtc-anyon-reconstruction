module

public import UMTC.Compiler.Local
public import UMTC.Compiler.Suffix
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Composition of Artin words

Juxtaposition acts on the left block with the right strands as spectators,
then on the right block with all earlier strands as the prefix.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Circuit UMTC.Circuit.Tree

namespace UMTC.Compiler.Matches

variable {A : Type} {X Y Z X' Y' : Circuit.Tree A}
  {n : ℕ} {f : Gate X Y} {w : Word (X.width n) (Y.width n)}

theorem seq {g : Gate Y Z} {v : Word (Y.width n) (Z.width n)}
    (hf : Matches f n w) (hg : Matches g n v) : Matches (.seq f g) n (w.trans v) where
  prefix_pos i := by rw [Word.perm_trans, Equiv.trans_apply, hf.prefix_pos, hg.prefix_pos]
  strand p := by
    rw [Word.perm_trans, Equiv.trans_apply, hf.strand, hg.strand, Gate.perm, Equiv.trans_apply]
  compare C := by
    rw [Word.eval_trans, CategoryTheory.Category.assoc, hg.compare,
      ← CategoryTheory.Category.assoc, hf.compare, CategoryTheory.Category.assoc,
      Gate.eval, whiskerLeft_comp]

theorem par {g : Gate X' Y'} {v : Word (X'.width (Y.width n)) (Y'.width (Y.width n))}
    (hf : Matches f n w) (hg : Matches g (Y.width n) v) :
    Matches (.par f g) n ((w.suffix X').trans v) where
  prefix_pos i := by
    erw [Word.perm_trans, Equiv.trans_apply, flat_pair_inl, Word.perm_suffix_inl, hf.prefix_pos,
      hg.prefix_pos, flat_pair_inl]
  strand p := by
    rcases p with p|p
    · erw [Word.perm_trans, Equiv.trans_apply, flat_pair_left, Word.perm_suffix_inl, hf.strand,
        hg.prefix_pos, Gate.perm, flat_pair_left]
    · erw [Word.perm_trans, Equiv.trans_apply, flat_pair_right, Word.perm_suffix_inr,
        hg.strand, Gate.perm, flat_pair_right]
  compare C := by
    erw [Word.eval_trans, attach_pair, attach_pair, CategoryTheory.Category.assoc,
      ← CategoryTheory.Category.assoc (v.eval C), hg.compare, CategoryTheory.Category.assoc,
      Word.eval_suffix_assoc, Gate.eval]
    have hw := hf.compare C
    erw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, hw, comp_whiskerRight_assoc, tensorHom_def]
    monoidal

end UMTC.Compiler.Matches
