module

public import UMTC.Surgery.Presentation
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Positivity

/-!
# Signature of the surgery linking form

Each signed crossing of strands with real weights x and y contributes ±xy.
An extra framing by p turns contributes p x².
For zero-framed meridians, eliminate the paired directions of opposite signs.
The remaining form is evaluated on assignments with zero total signed weight
through each meridian.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

namespace Linking

variable {A : Type}

/-- Positive index of the real linking form on the admissible subspace. -/
def index (admissible : (A → ℝ) → Prop) (q : (A → ℝ) → ℝ) : ℕ :=
  sSup {n | ∃ W : Submodule ℝ (A → ℝ), Module.finrank ℝ W = n ∧
    ∀ x ∈ W, admissible x ∧ (x ≠ 0 → 0 < q x)}

def signature (admissible : (A → ℝ) → Prop) (q : (A → ℝ) → ℝ) : ℤ :=
  (index admissible q : ℤ) - index admissible (fun x => -q x)

theorem index_pos_definite [Fintype A] (q : (A → ℝ) → ℝ)
    (h : ∀ x, x ≠ 0 → 0 < q x) :
    index (fun _ => True) q = Fintype.card A := by
  unfold index
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨⊤, by rw [finrank_top, Module.finrank_pi], fun x _ => ⟨trivial, h x⟩⟩
  · rintro n ⟨W, rfl, _⟩
    simpa only [Module.finrank_pi] using W.finrank_le

theorem index_nonpositive (q : (A → ℝ) → ℝ) (h : ∀ x, x ≠ 0 → q x ≤ 0) :
    index (fun _ => True) q = 0 := by
  unfold index
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨⊥, by simp, by simp⟩
  · rintro n ⟨W, rfl, hW⟩
    have he : W = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      change x = 0
      by_contra hne
      exact (h x hne).not_gt ((hW x hx).2 hne)
    rw [he]
    simp

theorem signature_pos_definite [Fintype A] (q : (A → ℝ) → ℝ)
    (h : ∀ x, x ≠ 0 → 0 < q x) :
    signature (fun _ => True) q = Fintype.card A := by
  have hn := index_nonpositive (fun x => -q x)
    (fun x hne => neg_nonpos.mpr (h x hne).le)
  rw [signature, index_pos_definite q h, hn, Nat.cast_zero, sub_zero]

end Linking

namespace Crossing

variable {n : ℕ}

/-- Propagate the weights through successive crossings in the word. -/
def writhe : List (Crossing n) → (Fin n → ℝ) → ℝ
  | [], _ => 0
  | g :: w, x =>
    let l : Fin n := ⟨g.left, by have := g.width; omega⟩
    let r : Fin n := ⟨g.left + 1, by have := g.width; omega⟩
    (if g.inverse then -1 else 1) * x l * x r + writhe w (x ∘ g.swap)

end Crossing

namespace FramedBraid

def form (b : FramedBraid) (x : Crossing.Cycle b.word → ℝ) : ℝ :=
  Crossing.writhe b.word (x ∘ Crossing.cycle b.word) +
    ∑ k, (b.framing k : ℝ) * x k ^ 2

def signature (b : FramedBraid) : ℤ :=
  Linking.signature (fun _ => True) b.form

theorem signature_empty : empty.signature = 0 := by
  have : IsEmpty (Crossing.Cycle (n := 0) []) := by unfold Crossing.Cycle; infer_instance
  unfold empty signature
  rw [Linking.signature_pos_definite]
  · simp
  · intro x h
    exact (h (Subsingleton.elim _ _)).elim

theorem signature_zero_unknot : (unknot 0).signature = 0 := by
  have h : ∀ x, (unknot 0).form x = 0 := by
    intro x
    simp [form, unknot, Crossing.writhe]
  unfold signature Linking.signature
  rw [Linking.index_nonpositive _ (fun x _ => (h x).le),
    Linking.index_nonpositive _ (fun x _ => by rw [h, neg_zero]), sub_self]

theorem signature_unknot (p : ℕ) (hp : 0 < p) : (unknot p).signature = 1 := by
  let u : Unique (Crossing.Cycle (n := 1) []) :=
    { default := Crossing.cycle [] 0
      uniq := fun c => by
        obtain ⟨i, rfl⟩ := Quotient.exists_rep c
        have : i = (0 : Fin 1) := Subsingleton.elim _ _
        subst i
        rfl }
  unfold unknot signature
  rw [Linking.signature_pos_definite]
  · simp [Fintype.card_unique]
  · intro x hx
    have hn : x default ≠ 0 := by
      intro he
      apply hx
      funext i
      rw [u.uniq i]
      exact he
    simp only [form, Crossing.writhe, zero_add, Fintype.sum_unique,
      Int.cast_natCast]
    exact mul_pos (by exact_mod_cast hp) (sq_pos_of_ne_zero hn)

end FramedBraid

namespace Piece

variable {A : Type}

/-- A conserved real weight at a trivalent coupling has outgoing weight
equal to the sum of the incoming ones. -/
def conserved (x : A → ℝ) : Piece A → Prop
  | .vacuum a => x a = 0
  | .cylinder a b => x a = x b
  | .pants a b c => x a + x b = x c
  | .twist _ => True
  | .network N => ∀ p : Wiring.Out N.word,
      let t := Wiring.src N.word p
      x t.1 + x t.2.1 = x t.2.2

def crossing (x : A → ℝ) : Block.Signed A → ℝ
  | (.braid a b _, inverse) => (if inverse then -1 else 1) * x a * x b
  | _ => 0

def form (x : A → ℝ) : Piece A → ℝ
  | .twist a => x a ^ 2
  | .network N => ∑ k, crossing x (N.word k)
  | _ => 0

end Piece

def BandLink.signature (L : BandLink) : ℤ :=
  Linking.signature (fun x => ∀ p ∈ L.pieces, Piece.conserved x p)
    (fun x => (L.pieces.map (Piece.form x)).sum)

def linkingSignature : SurgerySignature where
  value
    | .braid b => b.signature
    | .bands L => L.signature
  empty := FramedBraid.signature_empty
  positive := FramedBraid.signature_unknot

end UMTC
