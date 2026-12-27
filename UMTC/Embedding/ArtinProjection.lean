module

public import UMTC.Embedding.ArtinElementary
public import UMTC.Embedding.Braid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The signed crossing in horizontal projection

The two moving strands cross transversely at time one half.
Their vertical order distinguishes the generator from its inverse.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Artin

variable {n : ℕ}

def left (g : Crossing n) : Fin n := ⟨g.left, by have := g.width; omega⟩
def right (g : Crossing n) : Fin n := ⟨g.left + 1, by have := g.width; omega⟩

def midpoint : Time := ⟨1 / 2, by constructor <;> norm_num⟩

theorem left_ne_right (g : Crossing n) : left g ≠ right g := by
  intro h
  have he := congrArg Fin.val h
  simp [left, right] at he

theorem swap_left (g : Crossing n) : g.swap (left g) = right g :=
  Equiv.swap_apply_left _ _

theorem swap_right (g : Crossing n) : g.swap (right g) = left g :=
  Equiv.swap_apply_right _ _

theorem cross_left (g : Crossing n) (t : Time) :
    (cross g (left g) t).1 = g.left + (t : ℝ) := by
  simp only [cross, swap_left]
  simp only [left, right, Nat.cast_add, Nat.cast_one]
  ring

theorem cross_right (g : Crossing n) (t : Time) :
    (cross g (right g) t).1 = g.left + 1 - (t : ℝ) := by
  simp only [cross, swap_right]
  simp only [left, right, Nat.cast_add, Nat.cast_one]
  ring

theorem cross_fixed (g : Crossing n) (i : Fin n) (t : Time)
    (hl : i ≠ left g) (hr : i ≠ right g) : cross g i t = base i := by
  have h : g.swap i = i := Equiv.swap_apply_of_ne_of_ne hl hr
  simp [cross, h, base]

theorem cross_transverse (g : Crossing n) (t : Time) :
    (cross g (left g) t).1 - (cross g (right g) t).1 = 2 * t.val - 1 := by
  rw [cross_left, cross_right]
  ring

theorem cross_sign (g : Crossing n) :
    (cross g (left g) midpoint).2 - (cross g (right g) midpoint).2 =
      (if g.inverse then (-1 : ℝ) else 1) := by
  simp only [cross, swap_left, swap_right]
  simp only [left, right, Nat.cast_add, Nat.cast_one, midpoint]
  rw [min_eq_left (by norm_num)]
  ring

private theorem moving_of_equal (g : Crossing n) (i j : Fin n) (t : Time)
    (hij : i ≠ j) (he : (cross g i t).1 = (cross g j t).1) :
    i = left g ∨ i = right g := by
  by_contra! hi
  rw [cross_fixed g i t hi.1 hi.2] at he
  have hdist : (i.val : ℝ) < g.left ∨ (g.left : ℝ) + 1 < i.val := by
    have hl : i.val ≠ g.left := fun h => hi.1 (Fin.ext h)
    have hr : i.val ≠ g.left + 1 := fun h => hi.2 (Fin.ext h)
    exact_mod_cast (show i.val < g.left ∨ g.left + 1 < i.val by omega)
  by_cases hj : j = left g
  · rw [hj, cross_left, base] at he
    rcases hdist with h|h <;> linarith [t.property.1, t.property.2]
  by_cases hk : j = right g
  · rw [hk, cross_right, base] at he
    rcases hdist with h|h <;> linarith [t.property.1, t.property.2]
  rw [cross_fixed g j t hj hk] at he
  exact hij (Fin.ext (Nat.cast_injective (R := ℝ) he))

private theorem meet (g : Crossing n) (t : Time) :
    (cross g (left g) t).1 = (cross g (right g) t).1 ↔ t = midpoint := by
  rw [← sub_eq_zero, cross_transverse]
  constructor
  · intro h
    apply Subtype.ext
    change (t : ℝ) = 1 / 2
    linarith
  · rintro rfl
    norm_num [midpoint]

/-- Every projected crossing is exactly the intended pair at the midpoint. -/
theorem cross_projection (g : Crossing n) (i j : Fin n) (t : Time) (hij : i ≠ j) :
    (cross g i t).1 = (cross g j t).1 ↔ t = midpoint ∧
      (i = left g ∧ j = right g ∨ i = right g ∧ j = left g) := by
  constructor
  · intro h
    have hi := moving_of_equal g i j t hij h
    have hj := moving_of_equal g j i t hij.symm h.symm
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact (hij rfl).elim
    · exact ⟨(meet g t).mp h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(meet g t).mp h.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact (hij rfl).elim
  · rintro ⟨ht, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (meet g t).mpr ht
    · exact ((meet g t).mpr ht).symm

end UMTC.Embedding.Artin
