module

public import UMTC.Embedding.Braid
import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith

/-!
# Vertical composition of geometric braids

The strands of the lower braid meet the upper braid in the order prescribed
by the lower permutation. Both stages are traversed at double speed.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Artin

open unitInterval (mul_pos_mem_iff two_mul_sub_one_mem_iff)

def first (t : Time) : Time :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

def last (t : Time) : Time :=
  ⟨(1 + (t : ℝ)) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

theorem first_val (t : Time) : (first t).val = t.val / 2 := rfl

theorem last_val (t : Time) : (last t).val = (1 + t.val) / 2 := rfl

theorem first_strictMono : StrictMono first := by
  intro a b hab
  exact div_lt_div_of_pos_right (show a.val < b.val from hab) zero_lt_two

theorem last_strictMono : StrictMono last := by
  intro a b hab
  exact div_lt_div_of_pos_right (add_lt_add_right (show a.val < b.val from hab) 1) zero_lt_two

theorem first_injective : Function.Injective first := first_strictMono.injective

theorem last_injective : Function.Injective last := last_strictMono.injective

theorem first_or_last (t : Time) : (∃ s, t = first s) ∨ ∃ s, t = last s := by
  rcases le_total (t : ℝ) (1 / 2) with h | h
  · refine .inl ⟨⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, h⟩⟩, ?_⟩
    apply Subtype.ext
    change (t : ℝ) = 2 * (t : ℝ) / 2
    linarith
  · refine .inr ⟨⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨h, t.property.2⟩⟩, ?_⟩
    apply Subtype.ext
    change (t : ℝ) = (1 + (2 * (t : ℝ) - 1)) / 2
    linarith

variable {ι : Type} (σ : Equiv.Perm ι) (p q : ι → Time → Plane)

/-- At the joining plane, the strand starting at `i` continues along `σ i`. -/
def append (i : ι) (t : Time) : Plane :=
  if h : (t : ℝ) ≤ 1 / 2 then p i ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, h⟩⟩
  else q (σ i) ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.property.2⟩⟩

@[simp] theorem append_start (i : ι) : append σ p q i 0 = p i 0 := by
  simp [append]

@[simp] theorem append_finish (i : ι) : append σ p q i 1 = q (σ i) 1 := by
  norm_num [append]

theorem append_continuous (hp : ∀ i, Continuous (p i)) (hq : ∀ i, Continuous (q i))
    (h : ∀ i, p i 1 = q (σ i) 0) (i : ι) : Continuous (append σ p q i) := by
  let a : Path (p i 0) (p i 1) := ⟨⟨p i, hp i⟩, rfl, rfl⟩
  let b : Path (p i 1) (q (σ i) 1) := ⟨⟨q (σ i), hq (σ i)⟩, (h i).symm, rfl⟩
  have he : append σ p q i = (a.trans b : Time → Plane) :=
    funext fun t => (Path.trans_apply a b t).symm
  rw [he]
  exact (a.trans b).continuous

theorem append_injective (hp : ∀ t, Function.Injective (fun i => p i t))
    (hq : ∀ t, Function.Injective (fun i => q i t)) (t : Time) :
    Function.Injective (fun i => append σ p q i t) := by
  intro i j hij
  unfold append at hij
  split at hij
  · exact hp _ hij
  · exact σ.injective (hq _ hij)

theorem append_first (i : ι) (t : Time) : append σ p q i (first t) = p i t := by
  have ht : (first t : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_right t.property.2 zero_le_two
  rw [append, dite_eq_left ht]
  refine congrArg (p i) (Subtype.ext ?_)
  change 2 * ((t : ℝ) / 2) = (t : ℝ)
  linarith

theorem append_last (h : ∀ i, p i 1 = q (σ i) 0) (i : ι) (t : Time) :
    append σ p q i (last t) = q (σ i) t := by
  unfold append
  split
  · rename_i ht
    have hz : t = 0 := by
      change (1 + (t : ℝ)) / 2 ≤ 1 / 2 at ht
      apply Subtype.ext
      change (t : ℝ) = 0
      linarith [t.property.1]
    subst t
    rw [← h]
    refine congrArg (p i) (Subtype.ext ?_)
    norm_num [last]
  · refine congrArg (q (σ i)) (Subtype.ext ?_)
    change 2 * ((1 + (t : ℝ)) / 2) - 1 = (t : ℝ)
    linarith

end UMTC.Embedding.Artin
