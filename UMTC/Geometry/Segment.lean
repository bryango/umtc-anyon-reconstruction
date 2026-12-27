module

public import UMTC.Geometry.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Segment intersections

A waypoint outside the affine span of an edge and a prescribed endpoint
prevents the connecting segment from crossing the edge.
Two segments from distinct endpoints to the waypoint meet only there.
-/

public section

namespace UMTC.Geometry

private theorem on_line {a b x : Point} (hx : x ∈ segment ℝ a b) :
    x ∈ line[ℝ, a, b] := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  exact AffineMap.lineMap_mem_affineSpan_pair t a b

/-- The original endpoint may itself lie on the obstacle. -/
theorem segment_avoid {a b c w x : Point} (hw : w ∉ plane a b c)
    (hx : x ∈ segment ℝ a w) (ho : x ∈ segment ℝ b c) : x = a := by
  by_contra h
  apply hw
  have hax := affineSpan_pair_eq_of_right_mem_of_ne (on_line hx) h
  have ha : a ∈ plane a b c := mem_affineSpan ℝ (by simp)
  have hb : b ∈ plane a b c := mem_affineSpan ℝ (by simp)
  have hc : c ∈ plane a b c := mem_affineSpan ℝ (by simp)
  have hxp : x ∈ plane a b c := affineSpan_pair_le_of_mem_of_mem hb hc (on_line ho)
  apply affineSpan_pair_le_of_mem_of_mem ha hxp
  rw [hax]
  exact right_mem_affineSpan_pair ℝ a w

/-- Noncollinear endpoint segments intersect only at the waypoint. -/
theorem segment_join {a b w x : Point} (hab : a ≠ b) (hw : w ∉ plane a b a)
    (h₁ : x ∈ segment ℝ a w) (h₂ : x ∈ segment ℝ b w) : x = w := by
  by_contra h
  apply hw
  have ha : a ∈ line[ℝ, x, w] := by
    rw [affineSpan_pair_eq_of_left_mem_of_ne (on_line h₁) h]
    exact left_mem_affineSpan_pair ℝ a w
  have hb : b ∈ line[ℝ, x, w] := by
    rw [affineSpan_pair_eq_of_left_mem_of_ne (on_line h₂) h]
    exact left_mem_affineSpan_pair ℝ b w
  have hline := affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab
  have hwa : w ∈ line[ℝ, a, b] := hline.symm ▸ right_mem_affineSpan_pair ℝ x w
  exact affineSpan_pair_le_of_mem_of_mem (s := plane a b a)
    (mem_affineSpan ℝ (by simp)) (mem_affineSpan ℝ (by simp)) hwa

end UMTC.Geometry
