module

public import UMTC.Embedding.ArtinWord
public import UMTC.Embedding.ArtinProjection
import Mathlib.Tactic.Linarith

/-!
# Signed crossings of the geometric braid

A stage is a time interval of the word. Its entering strand at each site
is determined by the preceding permutation. In local time the horizontal
difference at a crossing is affine of positive slope, and the vertical
difference is exactly the prescribed sign.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Artin

variable {n : ℕ}

/-- Rescale local time in one letter to the traversal time of the whole word. -/
def window : (w : List (Crossing n)) → Fin w.length → Time → Time
  | [], k => Fin.elim0 k
  | _ :: w, k => Fin.cases first (fun i => last ∘ window w i) k

/-- The original strand occupying a specified site at the start of a letter. -/
def enter : (w : List (Crossing n)) → Fin w.length → Equiv.Perm (Fin n)
  | [], k => Fin.elim0 k
  | g :: w, k => Fin.cases (Equiv.refl _) (fun i => (enter w i).trans g.swap) k

theorem window_zero (g : Crossing n) (w : List (Crossing n)) (t : Time) :
    window (g :: w) 0 t = first t := rfl

theorem window_succ (g : Crossing n) (w : List (Crossing n)) (k : Fin w.length) (t : Time) :
    window (g :: w) k.succ t = last (window w k t) := rfl

theorem enter_zero (g : Crossing n) (w : List (Crossing n)) (i : Fin n) :
    enter (g :: w) 0 i = i := rfl

theorem enter_succ (g : Crossing n) (w : List (Crossing n)) (k : Fin w.length) (i : Fin n) :
    enter (g :: w) k.succ i = g.swap (enter w k i) := rfl

theorem swap_swap (g : Crossing n) (i : Fin n) : g.swap (g.swap i) = i :=
  Equiv.swap_apply_self _ _ _

/-- Restriction to a single stage recovers the full elementary crossing. -/
theorem word_window (w : List (Crossing n)) (k : Fin w.length) (i : Fin n) (t : Time) :
    word w (enter w k i) (window w k t) = cross (w.get k) i t := by
  induction w with
  | nil => exact Fin.elim0 k
  | cons g w ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · exact word_first g w i t
    · rw [window_succ, enter_succ, word_last, swap_swap]
      exact ih j

theorem window_strictMono (w : List (Crossing n)) (k : Fin w.length) :
    StrictMono (window w k) := by
  induction w with
  | nil => exact Fin.elim0 k
  | cons g w ih =>
    exact Fin.cases first_strictMono (fun j => last_strictMono.comp (ih j)) k

def eventTime (w : List (Crossing n)) (k : Fin w.length) : Time := window w k midpoint
def fromLeft (w : List (Crossing n)) (k : Fin w.length) : Fin n := enter w k (left (w.get k))
def fromRight (w : List (Crossing n)) (k : Fin w.length) : Fin n := enter w k (right (w.get k))

theorem fromLeft_ne_fromRight (w : List (Crossing n)) (k : Fin w.length) :
    fromLeft w k ≠ fromRight w k := (enter w k).injective.ne (left_ne_right _)

/-- Projected crossings occur in the order of the word. -/
theorem eventTime_strictMono (w : List (Crossing n)) : StrictMono (eventTime w) := by
  induction w with
  | nil => exact fun {i _} _ => Fin.elim0 i
  | cons g w ih =>
    intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => (lt_irrefl _ h).elim
    · intro _
      change (1 : ℝ) / 2 / 2 < (1 + (eventTime w j).val) / 2
      linarith [(eventTime w j).property.1]
    · intro h
      exact (Fin.not_lt_zero _ h).elim
    · intro h
      exact last_strictMono (ih (Fin.succ_lt_succ_iff.mp h))

theorem word_transverse (w : List (Crossing n)) (k : Fin w.length) (t : Time) :
    (word w (fromLeft w k) (window w k t)).1 -
      (word w (fromRight w k) (window w k t)).1 = 2 * t.val - 1 := by
  rw [fromLeft, fromRight, word_window, word_window, cross_transverse]

/-- Signed separation of the two strands along the viewing direction. -/
def height (w : List (Crossing n)) (k : Fin w.length) : ℝ :=
  (word w (fromLeft w k) (eventTime w k)).2 - (word w (fromRight w k) (eventTime w k)).2

theorem height_eq (w : List (Crossing n)) (k : Fin w.length) :
    height w k = if (w.get k).inverse then (-1 : ℝ) else 1 := by
  rw [height, fromLeft, fromRight, eventTime, word_window, word_window, cross_sign]


theorem event_projected (w : List (Crossing n)) (k : Fin w.length) :
    (word w (fromLeft w k) (eventTime w k)).1 =
      (word w (fromRight w k) (eventTime w k)).1 := by
  apply sub_eq_zero.mp
  rw [eventTime, word_transverse]
  norm_num [midpoint]

private theorem projected_event (w : List (Crossing n)) (i j : Fin n) (t : Time)
    (hij : i ≠ j) (he : (word w i t).1 = (word w j t).1) :
    ∃ k, t = eventTime w k ∧
      (i = fromLeft w k ∧ j = fromRight w k ∨ i = fromRight w k ∧ j = fromLeft w k) := by
  induction w generalizing i j t with
  | nil => exact (hij (Fin.ext (Nat.cast_injective (R := ℝ) he))).elim
  | cons g w ih =>
    rcases first_or_last t with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · rw [word_first, word_first] at he
      obtain ⟨rfl, h⟩ := (cross_projection g i j s hij).mp he
      exact ⟨0, rfl, h⟩
    · rw [word_last, word_last] at he
      obtain ⟨k, rfl, h⟩ := ih _ _ _ (g.swap.injective.ne hij) he
      have back {i j : Fin n} (h : g.swap i = j) : i = g.swap j := by
        rw [← h, swap_swap]
      refine ⟨k.succ, rfl, ?_⟩
      rcases h with h | h
      · exact .inl ⟨back h.1, back h.2⟩
      · exact .inr ⟨back h.1, back h.2⟩

/-- Every double point in the horizontal projection is exactly one letter.
There are no additional crossings or triple points. -/
theorem word_projection (w : List (Crossing n)) (i j : Fin n) (t : Time) (hij : i ≠ j) :
    (word w i t).1 = (word w j t).1 ↔
      ∃! k, t = eventTime w k ∧
        (i = fromLeft w k ∧ j = fromRight w k ∨ i = fromRight w k ∧ j = fromLeft w k) := by
  constructor
  · intro he
    obtain ⟨k, hk⟩ := projected_event w i j t hij he
    exact ⟨k, hk, fun _ h => (eventTime_strictMono w).injective (h.1.symm.trans hk.1)⟩
  · rintro ⟨k, ⟨rfl, (⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩, _⟩
    · exact event_projected w k
    · exact (event_projected w k).symm

end UMTC.Embedding.Artin
