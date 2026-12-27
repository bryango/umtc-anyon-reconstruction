module

public import UMTC.Embedding.ArtinShadow
public import UMTC.Surgery.Signature
import Mathlib.Algebra.BigOperators.Fin

/-!
# Framed surgery links of Artin words

Closing the geometric braid gives embedded, pairwise disjoint oriented
circles. The blackboard framing counts the signed self-crossings of each
component. Extra twists of the word add to this integer framing.
-/

@[expose] public section

noncomputable section

namespace UMTC

open UMTC.Embedding
open scoped Classical

namespace Embedding.Artin

variable {n : ℕ}

/-- Crossings measured from the three-dimensional placement, weighted by strand. -/
def projectedWrithe (w : List (Crossing n)) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin w.length, (crossingSign w k : ℝ) * x (fromLeft w k) * x (fromRight w k)

theorem projectedWrithe_eq (w : List (Crossing n)) (x : Fin n → ℝ) :
    projectedWrithe w x = Crossing.writhe w x := by
  induction w generalizing x with
  | nil => simp [projectedWrithe, Crossing.writhe]
  | cons g w ih =>
    rw [projectedWrithe, Crossing.writhe, ← ih]
    erw [Fin.sum_univ_succ (n := w.length)]
    apply congrArg₂ (· + ·)
    · rw [crossingSign_eq]
      simp only [Int.cast_ite, Int.cast_neg, Int.cast_one]
      rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [crossingSign_eq, crossingSign_eq]
      rfl

end Embedding.Artin

namespace FramedBraid

open Embedding.Artin

variable (b : FramedBraid)

/-- The two components incident to a projected crossing, in radial order
immediately before the crossing. -/
def leftCycle (k : Fin b.word.length) : Crossing.Cycle b.word :=
  Crossing.cycle b.word (fromLeft b.word k)

def rightCycle (k : Fin b.word.length) : Crossing.Cycle b.word :=
  Crossing.cycle b.word (fromRight b.word k)

/-- Blackboard framing measured by signed self-crossings. -/
def blackboard (c : Crossing.Cycle b.word) : ℤ :=
  ∑ k : Fin b.word.length,
    if b.leftCycle k = c ∧ b.rightCycle k = c then crossingSign b.word k else 0

def absoluteFraming (c : Crossing.Cycle b.word) : ℤ := b.blackboard c + b.framing c

/-- The actual framed link in the oriented three-space chart of the sphere. -/
def link : FramedLink := b.braid.framedClosure b.absoluteFraming

theorem link_strand (i : Fin b.strands) (t : Time) (c : Crossing.Cycle b.word) :
    b.braid.strand3 i t ∈ Set.range (b.link.circle c) ↔ Crossing.cycle b.word i = c :=
  b.braid.strand_mem_iff i t c

theorem link_framing (c : Crossing.Cycle b.word) :
    b.link.framing c = b.blackboard c + b.framing c := rfl

/-- Computing the surgery form from the projected crossing signs and extra twists. -/
theorem form_eq_projection (x : Crossing.Cycle b.word → ℝ) :
    b.form x =
      (∑ k : Fin b.word.length, (crossingSign b.word k : ℝ) * x (b.leftCycle k) * x (b.rightCycle k))
        + ∑ c, (b.framing c : ℝ) * x c ^ 2 := by
  rw [form, ← projectedWrithe_eq]
  rfl

/-- The diagonal of the linking form is exactly the integer surgery framing. -/
theorem form_component (c : Crossing.Cycle b.word) :
    b.form (fun d => if d = c then 1 else 0) = (b.link.framing c : ℝ) := by
  rw [form_eq_projection, link_framing, blackboard, Int.cast_add, Int.cast_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp_all
  · rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hd
      simp [hd]
    · simp

end FramedBraid

end UMTC
