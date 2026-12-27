module

public import UMTC.Embedding.Link
public import UMTC.Embedding.Torus

/-!
# Geometric braid closure

The time coordinate goes once around the braid axis. Each page carries
the entire planar configuration of strands, so the only identifications
in three-space are those prescribed by the endpoint permutation.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Braid

open Geometry

variable {ι : Type} {σ : Equiv.Perm ι} (B : Braid σ)

/-- A strand after embedding the open solid torus in three-space. -/
def strand3 (i : ι) (t : Time) : Point := torus (wrap t) (B.strand i t)

theorem strand3_continuous (i : ι) : Continuous (B.strand3 i) :=
  torus_continuous.comp (wrap_continuous.prodMk (B.continuous i))

theorem strand3_ends (i : ι) : B.strand3 i 1 = B.strand3 (σ i) 0 := by
  rw [strand3, strand3, B.ends, wrap_zero_one]

theorem strand3_intersections (i j : ι) (t u : Time) (h : B.strand3 i t = B.strand3 j u) :
    (i = j ∧ t = u) ∨ (σ i = j ∧ t = 1 ∧ u = 0) ∨ (σ j = i ∧ u = 1 ∧ t = 0) := by
  have h' : (wrap t, B.strand i t) = (wrap u, B.strand j u) := torus_injective h
  obtain ⟨ha,hp⟩ := Prod.mk.inj h'
  rcases (wrap_eq_iff t u).mp ha with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨B.injective _ hp, rfl⟩
  · rw [B.ends] at hp
    exact Or.inr (.inr ⟨B.injective _ hp.symm, rfl, rfl⟩)
  · rw [B.ends] at hp
    exact Or.inr (.inl ⟨B.injective _ hp, rfl, rfl⟩)

def diagram : ArcDiagram σ where
  edge := B.strand3
  continuous := B.strand3_continuous
  ends := B.strand3_ends
  intersections := B.strand3_intersections

variable [Fintype ι]

/-- The closure is a finite family of disjoint embedded oriented circles. -/
def closure : OrientedLink := B.diagram.link

def framedClosure (framing : Cycles.Component σ → ℤ) : FramedLink := B.diagram.framed framing

theorem closure_edge (c : (cycleIndex σ).Component)
    (i : Fin ((cycleIndex σ).length c)) (t : Time) :
    B.closure.circle c (wrap (slot i t)) =
      torus (wrap t) (B.strand ((cycleIndex σ).edge ⟨c,i⟩) t) :=
  B.diagram.link_edge c i t

theorem closure_range :
    (⋃ a, Set.range (B.closure.circle a)) = ⋃ i, Set.range (B.strand3 i) :=
  B.diagram.link_range

/-- A strand is on precisely the component of its permutation orbit. -/
theorem strand_mem_iff (i : ι) (t : Time) (c : Cycles.Component σ) :
    B.strand3 i t ∈ Set.range (B.closure.circle c) ↔
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c := by
  have h : B.strand3 i t ∈ Set.range (B.closure.circle ((cycleIndex σ).component i)) :=
    B.diagram.edge_subset i (Set.mem_range_self t)
  rw [cycleIndex_component] at h
  constructor
  · intro h'
    by_contra hne
    exact Set.disjoint_left.mp (B.closure.disjoint hne) h h'
  · rintro rfl
    exact h

end UMTC.Embedding.Braid
