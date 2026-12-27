module

public import UMTC.Markov.Basic

/-!
# Inverse braids

Reversing a braid word and exchanging positive and negative crossings
takes the permutation to its inverse and the braid operator to its adjoint.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Markov

variable {n : ℕ}

def inverseCrossing (g : Crossing n) : Crossing n := { g with inverse := !g.inverse }

def inverseWord (u : List (Crossing n)) : List (Crossing n) :=
  u.reverse.map inverseCrossing

theorem inverseWord_cons (g : Crossing n) (u : List (Crossing n)) :
    inverseWord (g :: u) = inverseWord u ++ [inverseCrossing g] := by
  simp only [inverseWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]

@[simp] theorem inverseWord_inverseWord (u : List (Crossing n)) :
    inverseWord (inverseWord u) = u := by
  have h : inverseCrossing (n := n) ∘ inverseCrossing = id := by
    funext g
    simp [inverseCrossing]
  simp only [inverseWord, ← List.map_reverse, List.reverse_reverse, List.map_map, h, List.map_id]

theorem perm_inverseWord (u : List (Crossing n)) :
    Crossing.permutation (inverseWord u) = (Crossing.permutation u).symm := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    rw [inverseWord_cons, perm_append, ih, Crossing.permutation, Crossing.permutation,
      Crossing.permutation, Equiv.trans_refl]
    rfl

private theorem inverse_last {C : UMTC.Category} (X : Model.Obj C) (neg : Bool) :
    signedBraid X (!neg) = dagger (signedBraid X neg) := by
  cases neg <;> simp [signedBraid]

private theorem inverse_surrounded (C : UMTC.Category) (l : ℕ) (neg : Bool) (r : ℕ) :
    surrounded C l (!neg) r = dagger (surrounded C l neg r) := by
  induction r with
  | zero => exact inverse_last _ _
  | succ r ih =>
    change surrounded C l (!neg) r ⊗ₘ 𝟙 (generator C) =
      dagger (surrounded C l neg r ⊗ₘ 𝟙 (generator C))
    rw [ih, dagger_tensorHom, dagger_id]

theorem inverse_artin (g : Crossing n) (C : UMTC.Category) :
    artin C (inverseCrossing g) = dagger (artin C g) := by
  rcases g with ⟨l, r, rfl, neg⟩
  exact inverse_surrounded C l neg r

theorem eval_inverseWord (u : List (Crossing n)) (C : UMTC.Category) :
    braidMapWord C (inverseWord u) = dagger (braidMapWord C u) := by
  induction u with
  | nil => exact (dagger_id _).symm
  | cons g u ih =>
    rw [inverseWord_cons, eval_append, ih, braidMapWord, braidMapWord, braidMapWord,
      CategoryTheory.Category.comp_id, inverse_artin, dagger_comp]

private theorem last_unitary {C : UMTC.Category} (X : Model.Obj C) (neg : Bool) :
    IsUnitary (signedBraid X neg) := by
  have ha := assocMap_unitary X (generator C) (generator C)
  have hb := (IsUnitary.id X).tensorHom (unitary_braiding (generator C) (generator C))
  have h : IsUnitary (lastBraid X) := ha.comp (hb.comp ha.dagger)
  cases neg
  · exact h
  · exact h.dagger

private theorem surrounded_unitary (C : UMTC.Category) (l : ℕ) (neg : Bool) (r : ℕ) :
    IsUnitary (surrounded C l neg r) := by
  induction r with
  | zero => exact last_unitary _ _
  | succ r ih => exact ih.tensorHom (IsUnitary.id _)

theorem artin_unitary (g : Crossing n) (C : UMTC.Category) :
    IsUnitary (artin C g) := by
  rcases g with ⟨l,r,rfl,neg⟩
  exact surrounded_unitary C l neg r

theorem eval_unitary (u : List (Crossing n)) (C : UMTC.Category) :
    IsUnitary (braidMapWord C u) := by
  induction u with
  | nil => exact IsUnitary.id _
  | cons g u ih => exact (artin_unitary g C).comp ih

end UMTC.Markov
