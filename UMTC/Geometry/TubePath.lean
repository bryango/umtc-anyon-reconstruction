module

public import UMTC.Geometry.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A center line for each tube

Each straight leg takes one unit of parameter time.
The coefficient of the displacement to the waypoint rises from zero to one
and falls to zero on the second leg.
-/

@[expose] public section

noncomputable section

namespace UMTC.Geometry

abbrev Length := Set.Icc (0 : ℝ) 2

def center (e : Edge) (w : Point) (t : Length) : Point :=
  e.1 + min (t : ℝ) (2 - (t : ℝ)) • (w - e.1) +
    max ((t : ℝ) - 1) 0 • (e.2 - e.1)

theorem center_continuous (e : Edge) (w : Point) : Continuous (center e w) := by
  unfold center
  fun_prop

theorem center_first (e : Edge) (w : Point) {t : Length} (h : (t : ℝ) ≤ 1) :
    center e w t = e.1 + (t : ℝ) • (w - e.1) := by
  rw [center, min_eq_left (by linarith), max_eq_right (by linarith), zero_smul, add_zero]

theorem center_second (e : Edge) (w : Point) {t : Length} (h : 1 ≤ (t : ℝ)) :
    center e w t = e.2 + (2 - (t : ℝ)) • (w - e.2) := by
  rw [center, min_eq_right (by linarith), max_eq_left (by linarith)]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem center_start (e : Edge) (w : Point) :
    center e w ⟨0, by norm_num⟩ = e.1 := by
  rw [center_first e w (by norm_num)]
  simp

theorem center_end (e : Edge) (w : Point) :
    center e w ⟨2, by norm_num⟩ = e.2 := by
  rw [center_second e w (by norm_num)]
  simp

theorem center_range (e : Edge) (w : Point) : Set.range (center e w) = arc e w := by
  rw [arc, segment_eq_image', segment_eq_image']
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_total (t : ℝ) 1 with ht | ht
    · exact Or.inl ⟨t, ⟨t.property.1, ht⟩, (center_first e w ht).symm⟩
    · exact Or.inr ⟨2 - (t : ℝ), ⟨sub_nonneg.mpr t.property.2, by linarith⟩,
        (center_second e w ht).symm⟩
  · rintro (⟨t, ⟨ht, ht'⟩, rfl⟩ | ⟨t, ⟨ht, ht'⟩, rfl⟩)
    · exact ⟨⟨t, ht, by linarith⟩, center_first e w ht'⟩
    · refine ⟨⟨2 - t, by constructor <;> linarith⟩, ?_⟩
      rw [center_second e w (by change 1 ≤ 2 - t; linarith)]
      simp

end UMTC.Geometry
