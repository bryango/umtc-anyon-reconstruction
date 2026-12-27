module

public import UMTC.Geometry.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Avoiding finitely many planes

Three points span a proper affine subspace of real three-space,
including when two points coincide or all three are collinear.
The available waypoints form a dense set.
-/

public section

namespace UMTC.Geometry

theorem plane_ne_top (a b c : Point) : plane a b c ≠ ⊤ := by
  have h : ({a, b, c} : Set Point).encard ≤ Module.finrank ℝ Point := by
    refine (Set.encard_insert_le _ a).trans ?_
    refine (add_le_add_left (Set.encard_insert_le _ b) _).trans ?_
    simp [Point]
    exact le_rfl
  simpa [plane] using affineSpan_image_ne_top_of_encard_le_finrank ℝ h id

private theorem dense_compl_plane (a b c : Point) :
    Dense ((plane a b c : Set Point)ᶜ) := by
  refine dense_iff_inter_open.mpr fun U ho hn => Set.not_subset.mp ?_
  intro hs
  have h : affineSpan ℝ U ≤ plane a b c := affineSpan_le_of_subset_coe hs
  rw [ho.affineSpan_eq_top hn] at h
  exact plane_ne_top a b c (top_unique h)

theorem dense_off_planes (s : Finset (Point × Edge)) :
    Dense {w : Point | ∀ p ∈ s, w ∉ plane p.1 p.2.1 p.2.2} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s _ ih =>
    simp only [Finset.forall_mem_insert, Set.ofPred_and]
    exact (dense_compl_plane _ _ _).inter_of_isOpen_left ih
      (AffineSubspace.isClosed_of_finiteDimensional _).isOpen_compl

theorem exists_off_planes (s : Finset (Point × Edge)) :
    ∃ w : Point, ∀ p ∈ s, w ∉ plane p.1 p.2.1 p.2.2 :=
  (dense_off_planes s).nonempty

end UMTC.Geometry
