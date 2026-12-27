module

public import UMTC.Geometry.Planes
public import UMTC.Geometry.Segment

/-!
# Simultaneous routing of polygonal arcs

Choose the bends of the paths one at a time.
At each step we exclude the given obstacles, all previously routed paths,
and all prescribed endpoints. A path may meet an obstacle at its own endpoints.
The waypoint of each path can be chosen in any specified nonempty open set.
-/

@[expose] public section

noncomputable section

namespace UMTC.Geometry

open scoped Classical

def ends (e : Edge) : Set Point := {e.1, e.2}

/-- An obstacle is allowed to contain either endpoint or both of them. -/
def Avoids (e : Edge) (w : Point) (o : Edge) : Prop :=
  arc e w ∩ segment ℝ o.1 o.2 ⊆ ends e

private theorem choose_waypoint (e : Edge) (s : Finset Edge)
    (U : Set Point) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ w ∈ U, w ∉ plane e.1 e.2 e.1 ∧ ∀ o ∈ s, Avoids e w o := by
  let forbidden : Finset (Point × Edge) :=
    insert (e.1, e.2, e.1) (({e.1, e.2} : Finset Point) ×ˢ s)
  obtain ⟨w, hwU, hw⟩ := dense_iff_inter_open.mp (dense_off_planes forbidden) U ho hn
  change ∀ p ∈ forbidden, w ∉ plane p.1 p.2.1 p.2.2 at hw
  refine ⟨w, hwU, hw _ (Finset.mem_insert_self _ _), ?_⟩
  rintro o h₀ x ⟨hx, hs⟩
  rcases hx with hx | hx
  · have h : w ∉ plane e.1 o.1 o.2 := hw (e.1, o) (by simp [forbidden, h₀])
    exact Or.inl (segment_avoid h hx hs)
  · have h : w ∉ plane e.2 o.1 o.2 := hw (e.2, o) (by simp [forbidden, h₀])
    exact Or.inr (segment_avoid h hx hs)

variable {ι : Type} [Fintype ι] (e : ι → Edge)

/-- Degenerate obstacle segments protect all prescribed endpoints,
including those of paths that have yet to be routed. -/
private def pins : Finset Edge :=
  Finset.univ.image (fun i => ((e i).1, (e i).1)) ∪
  Finset.univ.image (fun i => ((e i).2, (e i).2))

private theorem pin_mem {i : ι} {x : Point} (hx : x ∈ ends (e i)) :
    (x,x) ∈ pins e := by
  rcases hx with h | h
  · rw [h]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · change x = (e i).2 at h
    rw [h]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- A family of two-segment cores, with no intersections between different arcs. -/
structure Routing (obstacles : Finset Edge) where
  waypoint : ι → Point
  off : ∀ i, waypoint i ∉ plane (e i).1 (e i).2 (e i).1
  avoids : ∀ i, ∀ o ∈ obstacles, Avoids (e i) (waypoint i) o
  disjoint : Pairwise fun i j => Disjoint (arc (e i) (waypoint i)) (arc (e j) (waypoint j))

private theorem route_finset
    (he : Pairwise fun i j => Disjoint (ends (e i)) (ends (e j)))
    (s : Finset Edge) (U : ι → Set Point) (ho : ∀ i, IsOpen (U i))
    (hn : ∀ i, (U i).Nonempty) (t : Finset ι) :
    ∃ w : ι → Point,
      (∀ i ∈ t, w i ∈ U i ∧ w i ∉ plane (e i).1 (e i).2 (e i).1 ∧
        ∀ o ∈ s ∪ pins e, Avoids (e i) (w i) o) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (arc (e i) (w i)) (arc (e j) (w j))) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert i t hi ih =>
    obtain ⟨w, hw, hd⟩ := ih
    let h₁ (j : ι) : Edge := ((e j).1, w j)
    let h₂ (j : ι) : Edge := ((e j).2, w j)
    let allEdges := (s ∪ pins e) ∪ (t.image h₁ ∪ t.image h₂)
    obtain ⟨p, hp, hwp, avoid⟩ := choose_waypoint (e i) allEdges (U i) (ho i) (hn i)
    have sep (j : ι) (hj : j ∈ t) : Disjoint (arc (e i) p) (arc (e j) (w j)) := by
      refine Set.disjoint_left.mpr fun x hxi hxj => ?_
      have h : x ∈ ends (e i) := by
        rcases hxj with h | h
        · exact avoid (h₁ j) (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))) ⟨hxi,h⟩
        · exact avoid (h₂ j) (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))) ⟨hxi,h⟩
      have h' : x ∈ ends (e j) := (hw j hj).2.2 (x,x)
        (Finset.mem_union_right _ (pin_mem e h)) ⟨hxj, left_mem_segment ℝ x x⟩
      exact Set.disjoint_left.mp (he (show i ≠ j from fun a => hi (a.symm ▸ hj))) h h'
    refine ⟨Function.update w i p, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]
        exact ⟨hp, hwp, fun o h => avoid o (Finset.mem_union_left _ h)⟩
      · rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
        exact hw j hj
    · intro j hj0 k hk0 hjk
      rcases Finset.mem_insert.mp hj0 with rfl | hj
      · rw [Function.update_self, Function.update_of_ne hjk.symm]
        exact sep _ ((Finset.mem_insert.mp hk0).resolve_left hjk.symm)
      · rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
        rcases Finset.mem_insert.mp hk0 with rfl | hk
        · rw [Function.update_self]
          exact (sep _ hj).symm
        · rw [Function.update_of_ne (show k ≠ i from fun h => hi (h ▸ hk))]
          exact hd j hj k hk hjk

/-- All bends can be required to lie in prescribed open regions. -/
theorem route_in (he : Pairwise fun i j => Disjoint (ends (e i)) (ends (e j)))
    (s : Finset Edge) (U : ι → Set Point) (ho : ∀ i, IsOpen (U i))
    (hn : ∀ i, (U i).Nonempty) :
    ∃ R : Routing e s, ∀ i, R.waypoint i ∈ U i := by
  obtain ⟨w, hw, hd⟩ := route_finset e he s U ho hn Finset.univ
  simp only [Finset.mem_univ, forall_true_left] at hw hd
  exact ⟨⟨w, fun i => (hw i).2.1,
    fun i o h => (hw i).2.2 o (Finset.mem_union_left _ h),
    fun {i j} => hd i j⟩, fun i => (hw i).1⟩

end UMTC.Geometry
