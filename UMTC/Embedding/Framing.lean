module

public import UMTC.Embedding.Solid
public import UMTC.Embedding.Pages

/-!
# Framed tubular neighborhoods of a closed braid

Each circle has its own closed solid torus, with the circle in its interior.
The coordinates transport the transverse disk with a chosen integer twist
relative to the page framing of the braid.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding

open Geometry

/-- A family of disjoint embedded solid tori with the given oriented cores. -/
structure OrientedLink.Tubes (L : OrientedLink) where
  coord : L.Component → Loop × RoundDisk → Point
  embedding : ∀ c, Topology.IsClosedEmbedding (coord c)
  core : ∀ c θ, coord c (θ,roundOrigin) = L.circle c θ
  disjoint : Pairwise fun c d => Disjoint (Set.range (coord c)) (Set.range (coord d))
  thick : ∀ c, Set.range (L.circle c) ⊆ interior (Set.range (coord c))

namespace Braid

variable {ι : Type} {σ : Equiv.Perm ι} [Fintype ι] (B : Braid σ)
    (k : Cycles.Component σ → ℤ)

/-- Remove the other closed tubes from the union of the small open pages. -/
theorem twisted_thick (c : Cycles.Component σ) :
    Set.range (B.closure.circle c) ⊆ interior (Set.range (B.twisted k c)) := by
  obtain ⟨U,hU,hc,hu⟩ := B.open_pages (half_pos B.radius_pos)
  let other := ⋃ d : {d : Cycles.Component σ // d ≠ c}, Set.range (B.twisted k d.val)
  have hclosed : IsClosed other :=
    isClosed_iUnion_of_finite fun d => (B.twisted_embedding k d.val).isClosed_range
  refine Set.Subset.trans (b := U \ other) ?_ (interior_maximal ?_ (hU.sdiff hclosed))
  · rintro _ ⟨θ,rfl⟩
    refine ⟨hc c (Set.mem_range_self θ), ?_⟩
    intro ho
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp ho
    exact Set.disjoint_left.mp (B.twisted_disjoint k d.property) hd
      ⟨(θ,roundOrigin),B.twisted_core k c θ⟩
  · rintro x ⟨hx,hother⟩
    obtain ⟨i,t,p,rfl,hp⟩ := hu x hx
    have hm := B.page_mem_twisted k i t p hp
    by_cases he : (cycleIndex σ).component i = c
    · exact he ▸ hm
    · exact (hother (Set.mem_iUnion.mpr ⟨⟨_,he⟩,hm⟩)).elim

/-- A positive twist rotates the component's normal disk once per turn. -/
def neighborhood : B.closure.Tubes where
  coord := B.twisted k
  embedding := B.twisted_embedding k
  core := B.twisted_core k
  disjoint := B.twisted_disjoint k
  thick := B.twisted_thick k

theorem neighborhood_edge (c : Cycles.Component σ) (i : Fin ((cycleIndex σ).length c))
    (t : Time) (z : RoundDisk) :
    (B.neighborhood k).coord c (wrap (slot i t),z) =
      torus (wrap t) (B.strand ((cycleIndex σ).edge ⟨c,i⟩) t +
        B.radius • page (rotateDisk (k c) (wrap (slot i t)) z).val) :=
  B.twisted_edge k c i t z

end Braid

end UMTC.Embedding
