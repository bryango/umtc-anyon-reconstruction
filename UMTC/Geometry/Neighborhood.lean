module

public import UMTC.Geometry.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Order.Filter.Finite

/-!
# Disjoint neighborhoods of polygonal arcs

A finite family of disjoint compact cores admits a common positive
thickening radius, even with the boundaries of the tubes included.
-/

public section

open Metric Filter
open scoped Topology

namespace UMTC.Geometry

theorem arc_compact (e : Edge) (w : Point) : IsCompact (arc e w) := by
  have h (x : Point) : IsCompact (segment ℝ x w) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact (h e.1).union (h e.2)

variable {ι : Type} [Fintype ι] (s : ι → Set Point)
  (hc : ∀ i, IsCompact (s i)) (hd : Pairwise fun i j => Disjoint (s i) (s j))

include hc hd

/-- One radius works simultaneously for every pair, including the case
of an empty family where no minimum of pairwise distances is defined. -/
theorem separated_thickenings :
    ∃ r : ℝ, 0 < r ∧ Pairwise fun i j => Disjoint (cthickening r (s i)) (cthickening r (s j)) := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j : ι, i ≠ j →
      Disjoint (cthickening r (s i)) (cthickening r (s j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne => (hne hij).elim
    obtain ⟨δ, hδ, hsep⟩ := (hd hij).exists_cthickenings (hc i) (hc j).isClosed
    exact ((eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds).mono fun _ hr _ =>
      hsep.mono (cthickening_mono hr _) (cthickening_mono hr _)
  obtain ⟨r, hr, hdis⟩ := (eventually_mem_nhdsWithin.and h).exists
  exact ⟨r, hr, fun {i j} hij => hdis i j hij⟩

/-- If a closed obstacle misses all the cores, the same can be arranged
for their closed thickenings. Applications can remove small endpoint
neighborhoods from any obstacles incident to a core. -/
theorem separated_thickenings_avoiding (K : Set Point) (hK : IsClosed K)
    (hs : ∀ i, Disjoint (s i) K) :
    ∃ r : ℝ, 0 < r ∧
      (Pairwise fun i j => Disjoint (cthickening r (s i)) (cthickening r (s j))) ∧
      (∀ i, Disjoint (cthickening r (s i)) K) := by
  obtain ⟨δ, hδ, hd'⟩ := separated_thickenings s hc hd
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, Disjoint (cthickening r (s i)) K := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨ε, hε, hsep⟩ := (hs i).exists_cthickenings (hc i) hK
    exact ((eventually_le_nhds hε).filter_mono nhdsWithin_le_nhds).mono fun _ hr =>
      hsep.mono (cthickening_mono hr _) (self_subset_cthickening _)
  obtain ⟨r, hr, hav, hle⟩ := (eventually_mem_nhdsWithin.and
    (h.and ((eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨r, hr, fun {_ _} hne =>
    (hd' hne).mono (cthickening_mono hle _) (cthickening_mono hle _), hav⟩

theorem separated_neighborhoods :
    ∃ U : ι → Set Point, (∀ i, IsOpen (U i)) ∧ (∀ i, s i ⊆ U i) ∧
      (Pairwise fun i j => Disjoint (U i) (U j)) := by
  obtain ⟨r, hr, h⟩ := separated_thickenings s hc hd
  exact ⟨fun i => thickening r (s i), fun _ => isOpen_thickening,
    fun _ => self_subset_thickening hr _, fun {_ _} hne =>
      (h hne).mono (thickening_subset_cthickening _ _) (thickening_subset_cthickening _ _)⟩

end UMTC.Geometry
