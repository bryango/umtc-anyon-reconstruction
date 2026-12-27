module

public import UMTC.Geometry.Connections
public import UMTC.Geometry.Strands

/-!
# Product neighborhoods for the connections of a surgery diagram

Place distinct attachment points on the graph before surgery.
One mark on each component and one corresponding interval on a base circle
supply the ends of a band. Splitting and merging vertices supply the ends
of each three-strand tube. The pairing and every attached color are those of
the given band presentation.

Each connection admits a disjoint solid tube. Its transverse meridian disk
misses the original graph entirely, while the rest of the tube may meet the
graph in arbitrarily small prescribed regions about the two endpoints.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC.Geometry

namespace Routing

variable {ι : Type} {e : ι → Edge} {s : Finset Edge} (R : Routing e s)

theorem waypoint_outside (i : ι) : R.waypoint i ∉ graph s := by
  intro h
  have ho : R.waypoint i ∈ ends (e i) :=
    R.meets_graph i ⟨Or.inl (right_mem_segment ℝ _ _),h⟩
  apply R.off i
  exact mem_affineSpan ℝ (by simpa [ends, or_comm] using ho)

private theorem thicken_core (i : ι) (hne : (e i).1 ≠ (e i).2) {r : ℝ} (hr : 0 < r) :
    ∃ T : Tube (e i) (R.waypoint i), Set.range T.coord ⊆ Metric.cthickening r (R.core i) ∧
      Disjoint (Set.range T.sectionDisk) (graph s) := by
  have hsep : Disjoint {R.waypoint i} (graph s) :=
    Set.disjoint_singleton_left.mpr (R.waypoint_outside i)
  obtain ⟨δ,hδ,hdis⟩ := hsep.exists_cthickenings isCompact_singleton (graph_closed s)
  obtain ⟨T,ht⟩ := tube_exists (e i) (R.waypoint i) hne (R.off i) (lt_min hr hδ)
  refine ⟨T, T.inside (fun p => (ht p).trans (min_le_left _ _)), ?_⟩
  refine hdis.mono ?_ (Metric.self_subset_cthickening _)
  rintro _ ⟨z,rfl⟩
  have h := (ht (midway,z)).trans (min_le_right _ _)
  have hw : center (e i) (R.waypoint i) midway = R.waypoint i := by
    rw [center_first _ _ (le_refl _)]
    change (e i).1 + (1 : ℝ) • (R.waypoint i - (e i).1) = R.waypoint i
    rw [one_smul, add_sub_cancel]
  rw [show (midway,z).1 = midway from rfl, hw] at h
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ (Set.mem_singleton _) h

/-- Disjoint solid cylinders with transverse sections away from the old edges. -/
theorem tubes [Fintype ι] (hne : ∀ i, (e i).1 ≠ (e i).2)
    (U : ι → Set Point) (ho : ∀ i, IsOpen (U i)) (hu : ∀ i, ends (e i) ⊆ U i) :
    ∃ T : ∀ i, Tube (e i) (R.waypoint i),
      (Pairwise fun i j => Disjoint (Set.range (T i).coord) (Set.range (T j).coord)) ∧
      (∀ i, Set.range (T i).coord ∩ graph s ⊆ U i) ∧
      ∀ i, Disjoint (Set.range (T i).sectionDisk) (graph s) := by
  obtain ⟨r,hr,hd,hs⟩ := R.clearance U ho hu
  choose T hin hdis using fun i => R.thicken_core i (hne i) hr
  exact ⟨T, fun {i j} h => (hd h).mono (hin i) (hin j),
    fun i x hx => hs i ⟨hin i hx.1, hx.2⟩, hdis⟩

end Routing

end UMTC.Geometry

namespace UMTC.BandLink

open Geometry

variable (L : BandLink)

/-- Centers of the two end disks, for a given geometric placement of all sites. -/
def attachmentPair (loc : L.Attachment ↪ Point) (i : L.Connection) : Edge :=
  (loc (.inl i), loc (.inr (L.partner i)))

/-- The same oriented word appears at the two ends, including the dual leg. -/
theorem partner_word (i : L.Connection) :
    (L.cable (L.connectionPort i)).strandWord = (L.destinationCable (L.partner i)).strandWord :=
  congrArg Cable.strandWord (L.partner_cable i)

/-- The section cuts both sides of a band or all three legs of a matched vertex. -/
theorem section_count (loc : L.Attachment ↪ Point) (i : L.Connection)
    {w : Point} (T : Tube (L.attachmentPair loc i) w) :
    (Set.range T.sectionDisk ∩
      ⋃ j, Set.range ((L.cable (L.connectionPort i)).strand T j)).ncard =
      Sum.elim (fun _ => 2) (fun _ => 3) i := by
  rw [Cable.section_count, L.partner_word]
  cases i <;> rfl

theorem attachment_distinct (loc : L.Attachment ↪ Point) (i : L.Connection) :
    (L.attachmentPair loc i).1 ≠ (L.attachmentPair loc i).2 :=
  by intro h; cases loc.injective h

theorem attachment_disjoint (loc : L.Attachment ↪ Point) :
    Pairwise fun i j => Disjoint (ends (L.attachmentPair loc i)) (ends (L.attachmentPair loc j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  simp only [ends, attachmentPair, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;>
    simp [loc.injective.eq_iff, L.partner.injective.eq_iff, hij] at hy

/-- Route every band and every matched pair of vertices simultaneously.
The supporting graph may have any number of polygonal edges. All old edges
are avoided outside the chosen end regions, even by the solid tubes.
The two- and three-strand cables in the tubes have product framings. -/
theorem route_connections (loc : L.Attachment ↪ Point) (s : Finset Edge)
    (U : L.Connection → Set Point) (ho : ∀ i, IsOpen (U i))
    (hu : ∀ i, ends (L.attachmentPair loc i) ⊆ U i) :
    ∃ (R : Routing (L.attachmentPair loc) s) (T : ∀ i, Tube (L.attachmentPair loc i) (R.waypoint i)),
      (Pairwise fun i j => Disjoint (Set.range (T i).coord) (Set.range (T j).coord)) ∧
      (∀ i, Set.range (T i).coord ∩ graph s ⊆ U i) ∧
      ∀ i, Disjoint (Set.range (T i).sectionDisk) (graph s) := by
  obtain ⟨R,_⟩ := route_in _ (L.attachment_disjoint loc) s (fun _ => Set.univ)
    (fun _ => isOpen_univ) (fun _ => Set.univ_nonempty)
  exact ⟨R, R.tubes (L.attachment_distinct loc) U ho hu⟩

end UMTC.BandLink
