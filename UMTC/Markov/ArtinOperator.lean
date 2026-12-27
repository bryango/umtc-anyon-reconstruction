module

public import UMTC.Markov.Far
public import UMTC.Markov.YangBaxter

/-!
# The braid operator respects the Artin relations
-/

public section

open CategoryTheory MonoidalCategory TauCeti UMTC.Model UMTC.Compiler

namespace UMTC.Markov

theorem Artin.eval {n : ℕ} {w v : List (Crossing n)} (h : Artin w v) (C : UMTC.Category) :
    braidMapWord C w = braidMapWord C v := by
  induction h with
  | cancel g =>
    simp only [braidMapWord, CategoryTheory.Category.comp_id,
      inverse_artin, (artin_unitary g C).hom_dagger_id]
  | far g neg => exact far_commute C g neg
  | yang n => exact yang_baxter C n
  | @extend n w v h ih =>
    have e (s : List (Crossing n)) :
        braidMapWord C (s.map Word.extend) = braidMapWord C s ▷ generator C :=
      Word.eval_snoc (.mk s) C
    rw [e, e, ih]
  | inside u t h ih => simp only [eval_append, ih]

end UMTC.Markov
