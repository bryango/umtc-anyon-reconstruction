module

public import UMTC.Geometry.Choice
public import UMTC.Geometry.Embedded
public import UMTC.Geometry.Neighborhood

/-!
# Disjoint embedded cores for bands and tubes

For a finite polygonal graph, choose pairwise distinct attachment points.
There are disjoint polygonal arcs joining the prescribed pairs.
Their interiors avoid every edge of the graph. One common positive radius
gives disjoint neighborhoods, meeting the graph only in arbitrarily small
prescribed regions around the attachment points.
-/

@[expose] public section

noncomputable section

open Metric Filter
open scoped Topology Classical

namespace UMTC.Geometry

/-- Underlying subset of a finite polygonal graph. -/
def graph (s : Finset Edge) : Set Point := ⋃ o ∈ s, segment ℝ o.1 o.2

theorem graph_closed (s : Finset Edge) : IsClosed (graph s) := by
  apply s.finite_toSet.isClosed_biUnion
  intro o _
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

variable {ι : Type} {e : ι → Edge} {s : Finset Edge}

namespace Routing

variable (R : Routing e s)

def core (i : ι) := arc (e i) (R.waypoint i)

theorem compact (i : ι) : IsCompact (R.core i) := arc_compact _ _

theorem embedded (i : ι) (hne : (e i).1 ≠ (e i).2) :
    ∃ f : Path (e i).1 (e i).2, Topology.IsClosedEmbedding f ∧ Set.range f = R.core i := by
  have ha : (e i).1 ∈ plane (e i).1 (e i).2 (e i).1 := mem_affineSpan ℝ (by simp)
  have hb : (e i).2 ∈ plane (e i).1 (e i).2 (e i).1 := mem_affineSpan ℝ (by simp)
  refine arc_closedEmbedding _ _ (fun h => R.off i (h.symm ▸ ha))
    (fun h => R.off i (h.symm ▸ hb)) ?_
  exact fun _ => segment_join hne (R.off i)

theorem meets_graph (i : ι) : R.core i ∩ graph s ⊆ ends (e i) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨o, ho, he⟩ := Set.mem_iUnion₂.mp hx'
  exact R.avoids i o ho ⟨hx,he⟩

/-- Give the cores a common positive clearance. Each individual thickening
meets the original graph only in its own prescribed open end regions. -/
theorem clearance [Fintype ι] (U : ι → Set Point) (ho : ∀ i, IsOpen (U i))
    (hu : ∀ i, ends (e i) ⊆ U i) :
    ∃ r : ℝ, 0 < r ∧
      (Pairwise fun i j => Disjoint (cthickening r (R.core i)) (cthickening r (R.core j))) ∧
      ∀ i, cthickening r (R.core i) ∩ graph s ⊆ U i := by
  obtain ⟨δ, hδ, hd⟩ := separated_thickenings R.core R.compact R.disjoint
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, cthickening r (R.core i) ∩ graph s ⊆ U i := by
    refine eventually_all.mpr fun i => ?_
    have sep : Disjoint (R.core i) (graph s ∩ (U i)ᶜ) := by
      exact Set.disjoint_left.mpr fun _ hx hy => hy.2 (hu i (R.meets_graph i ⟨hx,hy.1⟩))
    obtain ⟨ε, hε, hsep⟩ := sep.exists_cthickenings (R.compact i)
      ((graph_closed s).inter (ho i).isClosed_compl)
    apply ((eventually_le_nhds hε).filter_mono nhdsWithin_le_nhds).mono
    intro r hr x hx
    by_contra h'
    exact Set.disjoint_left.mp hsep (cthickening_mono hr _ hx.1)
      (self_subset_cthickening _ ⟨hx.2, h'⟩)
  obtain ⟨r, hr, hav, hle⟩ := (eventually_mem_nhdsWithin.and
    (h.and ((eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨r, hr, fun {_ _} hne =>
    (hd hne).mono (cthickening_mono hle _) (cthickening_mono hle _), hav⟩

end Routing

/-- Simultaneously route all connections. Attachment points can lie in the
interiors of old edges. The obstacle set and the index set may be empty. -/
theorem disjoint_routing [Fintype ι] (e : ι → Edge)
    (hne : ∀ i, (e i).1 ≠ (e i).2)
    (he : Pairwise fun i j => Disjoint (ends (e i)) (ends (e j)))
    (s : Finset Edge) (U : ι → Set Point) (ho : ∀ i, IsOpen (U i))
    (hu : ∀ i, ends (e i) ⊆ U i) :
    ∃ (R : Routing e s) (f : ∀ i, Path (e i).1 (e i).2) (r : ℝ),
      0 < r ∧ (∀ i, Topology.IsClosedEmbedding (f i)) ∧
      (∀ i, Set.range (f i) = R.core i) ∧
      (∀ i, Set.range (f i) ∩ graph s ⊆ ends (e i)) ∧
      (Pairwise fun i j => Disjoint (cthickening r (Set.range (f i)))
        (cthickening r (Set.range (f j)))) ∧
      ∀ i, cthickening r (Set.range (f i)) ∩ graph s ⊆ U i := by
  obtain ⟨R, _⟩ := route_in e he s (fun _ => Set.univ)
    (fun _ => isOpen_univ) (fun _ => Set.univ_nonempty)
  choose f hf hrange using fun i => R.embedded i (hne i)
  obtain ⟨r, hr, hd, hp⟩ := R.clearance U ho hu
  refine ⟨R, f, r, hr, hf, hrange, ?_⟩
  simp_rw [hrange]
  exact ⟨R.meets_graph, hd, hp⟩

end UMTC.Geometry
