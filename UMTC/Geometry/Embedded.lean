module

public import UMTC.Geometry.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith

/-!
# Embedded polygonal paths

A pair of straight segments which meet only at their common vertex
give a closed embedding of the unit interval.
-/

public section

open scoped unitInterval

namespace UMTC.Geometry

/-- Concatenating two injective paths with just one common point
does not identify any distinct parameters. -/
private theorem trans_injective {X : Type*} [TopologicalSpace X] {a b c : X}
    (f : Path a b) (g : Path b c) (hf : Function.Injective f) (hg : Function.Injective g)
    (hd : ∀ x, x ∈ Set.range f → x ∈ Set.range g → x = b) :
    Function.Injective (f.trans g) := by
  have meet (s t : I) (h : f s = g t) : (t : ℝ) = 0 := by
    have h' := hd (g t) ⟨s, h⟩ ⟨t, rfl⟩
    have ht : t = 0 := hg (h'.trans g.source.symm)
    rw [ht]; rfl
  intro s t he
  rw [Path.trans_apply, Path.trans_apply] at he
  apply Subtype.ext
  split_ifs at he with hs ht ht
  · have h := congrArg Subtype.val (hf he)
    change 2 * (s : ℝ) = 2 * (t : ℝ) at h
    linarith
  · have h := meet _ _ he
    change 2 * (t : ℝ) - 1 = 0 at h
    linarith
  · have h := meet _ _ he.symm
    change 2 * (s : ℝ) - 1 = 0 at h
    linarith
  · have h := congrArg Subtype.val (hg he)
    change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at h
    linarith

theorem arc_closedEmbedding (e : Edge) (w : Point) (h₁ : w ≠ e.1) (h₂ : w ≠ e.2)
    (hj : ∀ x, x ∈ segment ℝ e.1 w → x ∈ segment ℝ e.2 w → x = w) :
    ∃ f : Path e.1 e.2, Topology.IsClosedEmbedding f ∧ Set.range f = arc e w := by
  let f := Path.segment e.1 w
  let g := Path.segment w e.2
  have hr : Set.range g = segment ℝ e.2 w :=
    (Path.range_segment w e.2).trans (segment_symm ℝ w e.2)
  refine ⟨f.trans g, (f.trans g).continuous.isClosedEmbedding ?_, ?_⟩
  · apply trans_injective f g (Path.segment_injective_of_ne h₁.symm)
      (Path.segment_injective_of_ne h₂)
    rw [hr, show Set.range f = _ from Path.range_segment e.1 w]
    exact hj
  · rw [Path.trans_range, hr, show Set.range f = _ from Path.range_segment e.1 w]
    rfl

theorem arc_embedded (e : Edge) (w : Point) (h₁ : w ≠ e.1) (h₂ : w ≠ e.2)
    (hj : ∀ x, x ∈ segment ℝ e.1 w → x ∈ segment ℝ e.2 w → x = w) :
    ∃ f : Path e.1 e.2, Function.Injective f ∧ Set.range f = arc e w := by
  obtain ⟨f, hf, hr⟩ := arc_closedEmbedding e w h₁ h₂ hj
  exact ⟨f, hf.injective, hr⟩

end UMTC.Geometry
