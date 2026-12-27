module

public import UMTC.Embedding.ArtinElementary
public import UMTC.Embedding.ArtinPath

/-!
# Geometric realization of an Artin word

All strands start at the standard horizontal sites. After a crossing,
the remaining braid is read from the sites occupied at the joining plane.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Artin

variable {n : ℕ}

/-- Place the generators in successive subintervals, in word order. -/
def word : List (Crossing n) → Fin n → Time → Plane
  | [] => fun i _ => base i
  | g :: w => append g.swap (cross g) (word w)

@[simp] theorem word_start (w : List (Crossing n)) (i : Fin n) :
    word w i 0 = base i := by
  cases w <;> simp [word]

@[simp] theorem word_finish (w : List (Crossing n)) (i : Fin n) :
    word w i 1 = base (Crossing.permutation w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons g w ih => rw [word, append_finish, ih]; rfl

theorem word_first (g : Crossing n) (w : List (Crossing n)) (i : Fin n) (t : Time) :
    word (g :: w) i (first t) = cross g i t :=
  append_first g.swap (cross g) (word w) i t

theorem word_last (g : Crossing n) (w : List (Crossing n)) (i : Fin n) (t : Time) :
    word (g :: w) i (last t) = word w (g.swap i) t :=
  append_last g.swap (cross g) (word w) (fun _ => by simp) i t

theorem word_continuous (w : List (Crossing n)) (i : Fin n) :
    Continuous (word w i) := by
  induction w generalizing i with
  | nil => exact continuous_const
  | cons g w ih =>
    exact append_continuous g.swap (cross g) (word w) (cross_continuous g)
      ih (fun _ => by simp) i

theorem word_injective (w : List (Crossing n)) (t : Time) :
    Function.Injective (fun i => word w i t) := by
  induction w generalizing t with
  | nil => exact base_injective
  | cons g w ih =>
    exact append_injective g.swap (cross g) (word w) (cross_injective g) ih t

/-- A geometric braid with the permutation of the prescribed crossing sequence. -/
def realize (w : List (Crossing n)) : Braid (Crossing.permutation w) where
  strand := word w
  continuous := word_continuous w
  ends i := by rw [word_finish, word_start]
  injective := word_injective w

end UMTC.Embedding.Artin

/-- The geometric strands of the framed braid before the closure. -/
def UMTC.FramedBraid.braid (b : UMTC.FramedBraid) :
    UMTC.Embedding.Braid (UMTC.Crossing.permutation b.word) :=
  UMTC.Embedding.Artin.realize b.word
