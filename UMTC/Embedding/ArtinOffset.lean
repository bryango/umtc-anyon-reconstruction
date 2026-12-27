module

public import UMTC.Embedding.ArtinProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Crossing a parallel copy of an Artin strand

A horizontal displacement smaller than the neighboring strand spacing
keeps all spectators clear of the crossing. Only the upper strand
passes over the shifted lower strand.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Artin

variable {n : ℕ}

abbrev Offset := ↥(Set.Ioo (0 : ℝ) 1)

/-- Time at which the upper strand passes over the shifted lower strand. -/
def offsetTime (δ : Offset) (g : Crossing n) : Time :=
  ⟨if g.inverse then (1 - δ.val) / 2 else (1 + δ.val) / 2, by
    split <;> constructor <;> linarith [δ.property.1, δ.property.2]⟩

def high (g : Crossing n) : Fin n := if g.inverse then right g else left g
def low (g : Crossing n) : Fin n := if g.inverse then left g else right g

theorem offsetTime_mem (δ : Offset) (g : Crossing n) :
    0 < (offsetTime δ g).val ∧ (offsetTime δ g).val < 1 := by
  simp only [offsetTime]
  split <;> constructor <;> linarith [δ.property.1, δ.property.2]

theorem high_ne_low (g : Crossing n) : high g ≠ low g := by
  unfold high low
  split
  · exact (left_ne_right g).symm
  · exact left_ne_right g

theorem cross_high (g : Crossing n) (t : Time) :
    (cross g (high g) t).2 = min t.val (1 - t.val) := by
  cases h : g.inverse <;> simp [high, h, cross, swap_left, swap_right] <;>
    simp only [left, right, Nat.cast_add, Nat.cast_one] <;> ring

theorem cross_low (g : Crossing n) (t : Time) :
    (cross g (low g) t).2 = -min t.val (1 - t.val) := by
  cases h : g.inverse <;> simp [low, h, cross, swap_left, swap_right] <;>
    simp only [left, right, Nat.cast_add, Nat.cast_one] <;> ring

private theorem pair_of_gap (g : Crossing n) (i j : Fin n) (t : Time)
    (h₁ : (cross g i t).1 < (cross g j t).1 + 1)
    (h₂ : (cross g j t).1 < (cross g i t).1 + 1)
    (hy : (cross g i t).2 ≠ (cross g j t).2) :
    i = high g ∨ i = low g := by
  suffices h : i = left g ∨ i = right g by
    unfold high low
    split
    · exact h.symm
    · exact h
  by_contra! hi
  rw [cross_fixed g i t hi.1 hi.2, base] at h₁ h₂ hy
  have hdist : (i.val : ℝ) + 1 ≤ g.left ∨ (g.left : ℝ) + 2 ≤ i.val := by
    have hl : i.val ≠ g.left := fun h => hi.1 (Fin.ext h)
    have hr : i.val ≠ g.left + 1 := fun h => hi.2 (Fin.ext h)
    exact_mod_cast (show i.val + 1 ≤ g.left ∨ g.left + 2 ≤ i.val by omega)
  by_cases hj : j = left g
  · rw [hj, cross_left] at h₁ h₂
    rcases hdist with h|h <;> linarith [t.property.1, t.property.2]
  by_cases hk : j = right g
  · rw [hk, cross_right] at h₁ h₂
    rcases hdist with h|h <;> linarith [t.property.1, t.property.2]
  exact hy (by rw [cross_fixed g j t hj hk]; rfl)

theorem cross_offset_time (δ : Offset) (g : Crossing n) (t : Time) :
    (cross g (high g) t).1 = (cross g (low g) t).1 + δ.val ↔ t = offsetTime δ g := by
  rw [← Subtype.val_inj]
  cases h : g.inverse <;> simp only [high, low, h, Bool.false_eq_true, ↓reduceIte,
    cross_left, cross_right, offsetTime] <;> constructor <;> intro ht <;> linarith

/-- The unique overcrossing of the original strands with a horizontal push-off. -/
theorem cross_offset (δ : Offset) (g : Crossing n) (i j : Fin n) (t : Time) :
    ((cross g i t).1 = (cross g j t).1 + δ.val ∧ (cross g j t).2 < (cross g i t).2) ↔
      (t = offsetTime δ g ∧ i = high g ∧ j = low g) := by
  constructor
  · rintro ⟨hx,hy⟩
    have h₁ : (cross g i t).1 < (cross g j t).1 + 1 := by linarith [δ.property.2]
    have h₂ : (cross g j t).1 < (cross g i t).1 + 1 := by linarith [δ.property.1]
    have hi := pair_of_gap g i j t h₁ h₂ hy.ne'
    have hj := pair_of_gap g j i t h₂ h₁ hy.ne
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact (hy.ne rfl).elim
    · exact ⟨(cross_offset_time δ g t).mp hx, rfl, rfl⟩
    · rw [cross_high, cross_low] at hy
      have h : 0 ≤ min t.val (1 - t.val) := le_min t.property.1 (sub_nonneg.mpr t.property.2)
      linarith
    · exact (hy.ne rfl).elim
  · rintro ⟨rfl,rfl,rfl⟩
    refine ⟨(cross_offset_time δ g _).mpr rfl, ?_⟩
    rw [cross_low, cross_high]
    obtain ⟨hl,hr⟩ := offsetTime_mem δ g
    have h := lt_min hl (sub_pos.mpr hr)
    linarith

end UMTC.Embedding.Artin
