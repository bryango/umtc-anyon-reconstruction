module

public import UMTC.Embedding.Link
public import UMTC.Embedding.Subdivision

/-!
# Completing a partially drawn polygonal link

Prescribe some of the arcs of a permutation diagram, for example the
strands already drawn inside a collection of local tangles. The remaining
arcs can be routed in the complement, preserving the given parametrizations
and avoiding any additional finite family of segments.
-/

public section

open scoped Classical

namespace UMTC.Embedding

open Geometry

variable {ι : Type}

/-- The existing edges of the diagram. Their only contacts with marked
vertices are their own ends, including the two ends of a one-edge loop. -/
structure PartialDiagram (σ : Equiv.Perm ι) (loc : ι ↪ Point) (drawn : Set ι) where
  edge : drawn → Time → Point
  continuous : ∀ i, Continuous (edge i)
  source : ∀ i, edge i 0 = loc i
  target : ∀ i, edge i 1 = loc (σ i)
  vertices : ∀ i j t, edge i t = loc j → (i.val = j ∧ t = 0) ∨ (σ i = j ∧ t = 1)
  intersections : ∀ i j t u, edge i t = edge j u →
    (i.val = j.val ∧ t = u) ∨ (σ i = j.val ∧ t = 1 ∧ u = 0) ∨ (σ j = i.val ∧ u = 1 ∧ t = 0)
  polygonal : ∀ i, ∃ p : Finset Edge, Set.range (edge i) = graph p

variable [Fintype ι]

/-- Draw a link with any prescribed permutation of the edges and any
injective placement of its vertices. -/
theorem ArcDiagram.realize_polygonal (σ : Equiv.Perm ι) (loc : ι ↪ Point) (s : Finset Edge) :
    ∃ D : ArcDiagram σ,
      (∀ i, D.edge i 0 = loc i) ∧
      (∀ i, D.edge i 1 = loc (σ i)) ∧
      (∀ i, Set.range (D.edge i) ∩ graph s ⊆ Geometry.ends (loc i, loc (σ i))) ∧
      ∀ i, ∃ p : Finset Edge, Set.range (D.edge i) = graph p := by
  obtain ⟨f, hf, h₀, h₁, hmeet, hs, hp⟩ := realize_edges σ loc s
  exact ⟨⟨f, hf, fun i => (h₁ i).trans (h₀ (σ i)).symm, hmeet⟩, h₀, h₁, hs, hp⟩

/-- Each new edge stays off the old diagram away from its two ends.
Only the original arcs can meet the extra obstacles in their interiors. -/
theorem extend_edges (σ : Equiv.Perm ι) (loc : ι ↪ Point) (drawn : Set ι)
    (P : PartialDiagram σ loc drawn) (s : Finset Edge) :
    ∃ D : ArcDiagram σ,
      (∀ i : drawn, D.edge i = P.edge i) ∧
      (∀ i, D.edge i 0 = loc i) ∧
      (∀ i, D.edge i 1 = loc (σ i)) ∧
      (∀ i ∉ drawn, Set.range (D.edge i) ∩ graph s ⊆ Geometry.ends (loc i, loc (σ i))) ∧
      ∀ i, ∃ p : Finset Edge, Set.range (D.edge i) = graph p := by
  choose p hp using P.polygonal
  let obstacles := s ∪ Finset.univ.biUnion p
  have hs : graph s ⊆ graph obstacles := by
    intro x hx
    obtain ⟨o, ho, he⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨o, Finset.mem_union_left _ ho, he⟩
  have hold (i : drawn) : Set.range (P.edge i) ⊆ graph obstacles := by
    rw [hp]
    intro x hx
    obtain ⟨o, ho, he⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨o, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ho⟩), he⟩
  let a : ↥(drawnᶜ) ↪ Point := ⟨fun i => loc i.val,
    fun _ _ h => Subtype.ext (loc.injective h)⟩
  let b : ↥(drawnᶜ) ↪ Point := ⟨fun i => loc (σ i.val),
    fun _ _ h => Subtype.ext (σ.injective (loc.injective h))⟩
  obtain ⟨g, hg, h₀, h₁, hmeet, hav, hgpoly⟩ := connect_ports a b obstacles
  have mixed (i : drawn) (j : ↥(drawnᶜ)) (t u : Time) (h : P.edge i t = g j u) :
      (σ i = j.val ∧ t = 1 ∧ u = 0) ∨ (σ j = i.val ∧ u = 1 ∧ t = 0) := by
    have hij : i.val ≠ j.val := fun he => j.property (he ▸ i.property)
    have hx : g j u = a j ∨ g j u = b j :=
      hav j ⟨Set.mem_range_self _, hold i ⟨t,h⟩⟩
    have hu : u = 0 ∨ u = 1 := by
      rcases hx with hz | ho
      · rcases hmeet j j u 0 (hz.trans (h₀ j).symm) with ⟨_,hu⟩ | ⟨_,hu,_⟩ | ⟨_,_,hu⟩
        · exact .inl hu
        · exact .inr hu
        · exact .inl hu
      · rcases hmeet j j u 1 (ho.trans (h₁ j).symm) with ⟨_,hu⟩ | ⟨_,hu,_⟩ | ⟨_,_,hu⟩
        · exact .inr hu
        · exact .inr hu
        · exact .inl hu
    rcases hu with rfl | rfl
    · rcases P.vertices i j t (h.trans (h₀ j)) with ⟨he,_⟩ | ⟨he,ht⟩
      · exact (hij he).elim
      · exact .inl ⟨he,ht,rfl⟩
    · rcases P.vertices i (σ j) t (h.trans (h₁ j)) with ⟨he,ht⟩ | ⟨he,_⟩
      · exact .inr ⟨he.symm,rfl,ht⟩
      · exact (hij (σ.injective he)).elim
  let f (i : ι) := if h : i ∈ drawn then P.edge ⟨i,h⟩ else g ⟨i,h⟩
  have hc (i : ι) : Continuous (f i) := by
    unfold f
    split
    · exact P.continuous _
    · exact hg _
  have hsource (i : ι) : f i 0 = loc i := by
    unfold f
    split
    · exact P.source _
    · exact h₀ _
  have htarget (i : ι) : f i 1 = loc (σ i) := by
    unfold f
    split
    · exact P.target _
    · exact h₁ _
  have hinter (i j : ι) (t u : Time) (h : f i t = f j u) :
      (i = j ∧ t = u) ∨ (σ i = j ∧ t = 1 ∧ u = 0) ∨ (σ j = i ∧ u = 1 ∧ t = 0) := by
    unfold f at h
    split_ifs at h with hi hj hj
    · exact P.intersections _ _ _ _ h
    · exact .inr (mixed _ _ _ _ h)
    · exact .inr (Or.symm (mixed _ _ _ _ h.symm))
    · rcases hmeet _ _ _ _ h with ⟨he,ht⟩ | ⟨he,ht,hu⟩ | ⟨he,hu,ht⟩
      · exact .inl ⟨congrArg Subtype.val he,ht⟩
      · exact .inr (.inl ⟨loc.injective he,ht,hu⟩)
      · exact .inr (.inr ⟨loc.injective he,hu,ht⟩)
  refine ⟨⟨f, hc, fun i => (htarget i).trans (hsource (σ i)).symm, hinter⟩,
    ?_, hsource, htarget, ?_, ?_⟩
  · intro i
    change f i = P.edge i
    simp only [f, dite_eq_left i.property]
  · intro i hi
    change Set.range (f i) ∩ graph s ⊆ _
    rw [show f i = g ⟨i,hi⟩ from dite_eq_right hi]
    exact fun _ hx => hav ⟨i,hi⟩ ⟨hx.1, hs hx.2⟩
  · intro i
    change ∃ p : Finset Edge, Set.range (f i) = graph p
    unfold f
    split
    · exact P.polygonal _
    · exact hgpoly _

namespace ArcDiagram

variable {σ : Equiv.Perm ι} (D : ArcDiagram σ)

/-- A closed component is a polygonal circle when all its edges are polygonal. -/
theorem link_polygonal (hp : ∀ i, ∃ p : Finset Edge, Set.range (D.edge i) = graph p)
    (c : (cycleIndex σ).Component) :
    ∃ p : Finset Edge, Set.range (D.link.circle c) = graph p := by
  choose p hp using hp
  let ind (i : Fin ((cycleIndex σ).length c)) := (cycleIndex σ).edge ⟨c,i⟩
  refine ⟨Finset.univ.biUnion (fun i => p (ind i)), Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨i,t,rfl⟩ := (cycleIndex σ).param_surjective c x
    rw [D.link_edge]
    have hx : D.edge (ind i) t ∈ graph (p (ind i)) := by
      rw [← hp]
      exact Set.mem_range_self _
    obtain ⟨o, ho, he⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨o, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ho⟩, he⟩
  · intro x hx
    obtain ⟨o, ho, he⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ho
    have h : x ∈ graph (p (ind i)) := Set.mem_iUnion₂.mpr ⟨o, hi, he⟩
    rw [← hp] at h
    obtain ⟨t,rfl⟩ := h
    exact ⟨wrap (slot i t), D.link_edge c i t⟩

/-- Passing to circles introduces no new contacts with the old graph. -/
theorem link_meets_graph (loc : ι ↪ Point) (s : Finset Edge)
    (hs : ∀ i, Set.range (D.edge i) ∩ graph s ⊆ Geometry.ends (loc i, loc (σ i))) :
    (⋃ c, Set.range (D.link.circle c)) ∩ graph s ⊆ Set.range loc := by
  rw [D.link_range]
  rintro x ⟨hx, ho⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have h : x = loc i ∨ x = loc (σ i) := hs i ⟨hi, ho⟩
  rcases h with rfl | rfl <;> exact Set.mem_range_self _

end ArcDiagram

end UMTC.Embedding
