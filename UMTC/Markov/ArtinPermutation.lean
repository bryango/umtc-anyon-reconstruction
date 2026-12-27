module

public import UMTC.Markov.Artin

/-!
# Strand permutations under the Artin relations

For distant crossings, the last two strands and the original strands are
independent. Both sides of the braid relation reverse the last three strands.
-/

public section

open UMTC.Crossing UMTC.Compiler

namespace UMTC.Markov

variable {n : ℕ}

theorem swap_extend_castSucc (g : Crossing n) (i : Fin n) :
    (Word.extend g).swap i.castSucc = (g.swap i).castSucc :=
  Word.perm_snoc_castSucc (.mk [g]) i

theorem swap_extend_last (g : Crossing n) :
    (Word.extend g).swap (Fin.last n) = Fin.last n :=
  Word.perm_snoc_last (.mk [g])

theorem swap_endCross_castSucc_castSucc (n : ℕ) (neg : Bool) (i : Fin n) :
    (endCross n neg).swap i.castSucc.castSucc = i.castSucc.castSucc :=
  Word.perm_last_castSucc_castSucc n neg i

theorem swap_endCross_castSucc (n : ℕ) (neg : Bool) :
    (endCross n neg).swap (Fin.last n).castSucc = Fin.last (n+1) :=
  Word.perm_last_castSucc n neg

theorem swap_endCross_last (n : ℕ) (neg : Bool) :
    (endCross n neg).swap (Fin.last (n+1)) = (Fin.last n).castSucc :=
  Word.perm_last_last n neg

private theorem far_perm (g : Crossing n) (neg : Bool) :
    permutation [Word.extend (Word.extend g), endCross n neg] =
      permutation [endCross n neg, Word.extend (Word.extend g)] := by
  ext i
  refine Fin.lastCases ?_ (Fin.lastCases ?_ (fun k => ?_)) i
  all_goals
    simp only [permutation, Equiv.trans_apply, Equiv.refl_apply, swap_extend_last,
      swap_endCross_last, swap_extend_castSucc, swap_endCross_castSucc,
      swap_endCross_castSucc_castSucc]

private theorem yang_perm (n : ℕ) : permutation (yangLeft n) = permutation (yangRight n) := by
  ext i
  refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ (fun k => ?_))) i
  all_goals
    simp only [yangLeft, yangRight, penult, finalCross, permutation, Equiv.trans_apply,
      Equiv.refl_apply, swap_extend_last, swap_endCross_last, swap_extend_castSucc,
      swap_endCross_castSucc_castSucc, swap_endCross_castSucc]

theorem Artin.perm {u v : List (Crossing n)} (h : Artin u v) :
    permutation u = permutation v := by
  induction h with
  | cancel g => exact g.swap.self_trans_symm
  | far g neg => exact far_perm g neg
  | yang n => exact yang_perm n
  | @extend n u v _ ih =>
    change (Word.mk u).snoc.perm = (Word.mk v).snoc.perm
    change (Word.mk u).perm = (Word.mk v).perm at ih
    ext i
    induction i using Fin.lastCases with
    | last => rw [Word.perm_snoc_last, Word.perm_snoc_last]
    | cast i => rw [Word.perm_snoc_castSucc, Word.perm_snoc_castSucc, ih]
  | inside u t _ ih => simp only [perm_append, ih]

end UMTC.Markov
