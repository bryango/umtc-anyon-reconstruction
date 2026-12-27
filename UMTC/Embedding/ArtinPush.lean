module

public import UMTC.Embedding.ArtinEvents
public import UMTC.Embedding.ArtinOffset
import Mathlib.Tactic.Linarith

/-!
# Crossings with a radial push-off

At each letter, exactly one original strand passes over the pushed braid.
The shifted crossing lies strictly inside its stage, so the crossings with
the push-off occur in the same order as the original letters.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Artin

variable {n : ℕ}

/-- The time when an original strand passes above a pushed strand. -/
def passTime (δ : Offset) (w : List (Crossing n)) (k : Fin w.length) : Time :=
  window w k (offsetTime δ (w.get k))

/-- Original strand above the push-off at the specified crossing. -/
def above (w : List (Crossing n)) (k : Fin w.length) : Fin n :=
  enter w k (high (w.get k))

/-- Strand whose radial push-off passes below the original braid. -/
def below (w : List (Crossing n)) (k : Fin w.length) : Fin n :=
  enter w k (low (w.get k))

theorem passTime_mem (δ : Offset) (w : List (Crossing n)) (k : Fin w.length) :
    0 < (passTime δ w k).val ∧ (passTime δ w k).val < 1 := by
  obtain ⟨hl, hr⟩ := offsetTime_mem δ (w.get k)
  exact ⟨lt_of_le_of_lt (window w k 0).property.1
    (window_strictMono w k (show (0 : Time) < offsetTime δ (w.get k) from hl)),
    lt_of_lt_of_le (window_strictMono w k (show offsetTime δ (w.get k) < (1 : Time) from hr))
      (window w k 1).property.2⟩

theorem passTime_strictMono (δ : Offset) (w : List (Crossing n)) :
    StrictMono (passTime δ w) := by
  induction w with
  | nil => exact fun {i _} _ => Fin.elim0 i
  | cons g w ih =>
    intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => (lt_irrefl _ h).elim
    · intro _
      change (offsetTime δ g).val / 2 < (1 + (passTime δ w j).val) / 2
      linarith [(offsetTime_mem δ g).2, (passTime δ w j).property.1]
    · exact fun h => (Fin.not_lt_zero _ h).elim
    · exact fun h => last_strictMono (ih (Fin.succ_lt_succ_iff.mp h))

theorem passTime_crossing (δ : Offset) (w : List (Crossing n)) (k : Fin w.length) :
    (word w (above w k) (passTime δ w k)).1 =
      (word w (below w k) (passTime δ w k)).1 + δ.val ∧
    (word w (below w k) (passTime δ w k)).2 < (word w (above w k) (passTime δ w k)).2 := by
  rw [above, below, passTime, word_window, word_window, cross_offset]
  exact ⟨rfl, rfl, rfl⟩

private theorem pass_event (δ : Offset) (w : List (Crossing n)) (i j : Fin n) (t : Time)
    (h : (word w i t).1 = (word w j t).1 + δ.val ∧ (word w j t).2 < (word w i t).2) :
    ∃ k, t = passTime δ w k ∧ i = above w k ∧ j = below w k := by
  induction w generalizing i j t with
  | nil => exact (lt_irrefl (0 : ℝ) h.2).elim
  | cons g w ih =>
    rcases first_or_last t with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · rw [word_first, word_first, cross_offset] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨0, rfl, rfl, rfl⟩
    · rw [word_last, word_last] at h
      obtain ⟨k, rfl, hi, hj⟩ := ih _ _ _ h
      have back {i j : Fin n} (h : g.swap i = j) : i = g.swap j := by
        rw [← h, swap_swap]
      exact ⟨k.succ, rfl, back hi, back hj⟩

/-- Original-over-pushed crossings correspond bijectively to the letters. -/
theorem word_offset (δ : Offset) (w : List (Crossing n)) (i j : Fin n) (t : Time) :
    ((word w i t).1 = (word w j t).1 + δ.val ∧ (word w j t).2 < (word w i t).2) ↔
      ∃! k, t = passTime δ w k ∧ i = above w k ∧ j = below w k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := pass_event δ w i j t h
    exact ⟨k, hk, fun _ h => (passTime_strictMono δ w).injective (h.1.symm.trans hk.1)⟩
  · rintro ⟨k, ⟨rfl, rfl, rfl⟩, _⟩
    exact passTime_crossing δ w k

end UMTC.Embedding.Artin
