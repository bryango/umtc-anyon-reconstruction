module

public import UMTC.Embedding.Seam
public import UMTC.Embedding.Cycles
public import UMTC.Geometry.Basic

/-!
# Closing oriented arcs into a link in three-space

A permutation prescribes the successor of each arc. The parametrizations
agree at the prescribed endpoints, and those are the only intersections.
One circuit of a permutation cycle traces a component in the positive
direction on the circle of period one. This includes one-edge loops.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding

open Geometry

/-- A finite family of mutually disjoint oriented embedded circles in three-space. -/
structure OrientedLink where
  Component : Type
  [finite : Fintype Component]
  circle : Component → Loop → Point
  embedding : ∀ c, Topology.IsClosedEmbedding (circle c)
  disjoint : Pairwise fun c d => Disjoint (Set.range (circle c)) (Set.range (circle d))

attribute [instance] OrientedLink.finite

/-- Integer framing data for every component of an oriented link. -/
structure FramedLink extends OrientedLink where
  framing : Component → ℤ

/-- An arc runs from its initial point to the initial point of its successor.
The only identifications are the two descriptions of each joint. -/
structure ArcDiagram {ι : Type} (σ : Equiv.Perm ι) where
  edge : ι → Time → Point
  continuous : ∀ i, Continuous (edge i)
  ends : ∀ i, edge i 1 = edge (σ i) 0
  intersections : ∀ i j t u, edge i t = edge j u →
    (i = j ∧ t = u) ∨ (σ i = j ∧ t = 1 ∧ u = 0) ∨ (σ j = i ∧ u = 1 ∧ t = 0)

variable {ι : Type} {σ : Equiv.Perm ι}

namespace CycleIndex

variable (I : CycleIndex σ) (c : I.Component)

/-- The point of the oriented circle corresponding to a local time on one edge. -/
def param : C(Fin (I.length c) × Time, Loop) :=
  ⟨fun p => wrap (slot p.1 p.2),
    wrap_continuous.comp (slot_isQuotientMap (I.positive c)).continuous⟩

theorem param_quotient : Topology.IsQuotientMap (I.param c) :=
  wrap_isQuotientMap.comp (slot_isQuotientMap (I.positive c))

theorem param_surjective (x : Loop) :
    ∃ (i : Fin (I.length c)) (t : Time), wrap (slot i t) = x := by
  obtain ⟨⟨i,t⟩,h⟩ := (I.param_quotient c).surjective x
  exact ⟨i,t,h⟩

theorem edge_eq_iff (i j : Fin (I.length c)) :
    I.edge ⟨c,i⟩ = I.edge ⟨c,j⟩ ↔ i = j := by
  rw [I.edge.injective.eq_iff, Sigma.mk.inj_iff, and_iff_right rfl]
  exact ⟨eq_of_heq, heq_of_eq⟩

theorem successor_eq_iff (i j : Fin (I.length c)) :
    σ (I.edge ⟨c,i⟩) = I.edge ⟨c,j⟩ ↔ (i.val + 1) % I.length c = j.val := by
  rw [I.next, I.edge_eq_iff, Fin.ext_iff]

end CycleIndex

namespace ArcDiagram

variable (D : ArcDiagram σ)

theorem edge_eq_iff (i j : ι) (t u : Time) :
    D.edge i t = D.edge j u ↔
      (i = j ∧ t = u) ∨ (σ i = j ∧ t = 1 ∧ u = 0) ∨ (σ j = i ∧ u = 1 ∧ t = 0) := by
  refine ⟨D.intersections i j t u, ?_⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
  · rfl
  · exact D.ends i
  · exact (D.ends j).symm

variable (I : CycleIndex σ) (c : I.Component)

/-- The edge parametrizations before their endpoints are identified. -/
def pieces : C(Fin (I.length c) × Time, Point) :=
  ⟨fun p => D.edge (I.edge ⟨c,p.1⟩) p.2,
    continuous_prod_of_discrete_left.mpr fun i => D.continuous (I.edge ⟨c,i⟩)⟩

theorem pieces_eq_iff (i j : Fin (I.length c)) (t u : Time) :
    D.edge (I.edge ⟨c,i⟩) t = D.edge (I.edge ⟨c,j⟩) u ↔ wrap (slot i t) = wrap (slot j u) := by
  rw [D.edge_eq_iff, wrap_slot_eq_iff, I.edge_eq_iff, I.successor_eq_iff, I.successor_eq_iff]

theorem pieces_factor : Function.FactorsThrough (D.pieces I c) (I.param c) :=
  fun p q h => (D.pieces_eq_iff I c p.1 q.1 p.2 q.2).mpr h

/-- Join the arcs around one cycle by descent along the circle parametrization. -/
def circuit : C(Loop, Point) :=
  (I.param_quotient c).lift (D.pieces I c) (D.pieces_factor I c)

theorem circuit_edge (i : Fin (I.length c)) (t : Time) :
    D.circuit I c (wrap (slot i t)) = D.edge (I.edge ⟨c,i⟩) t :=
  DFunLike.congr_fun ((I.param_quotient c).lift_comp (D.pieces I c) (D.pieces_factor I c)) (i,t)

theorem circuit_embedding : Topology.IsClosedEmbedding (D.circuit I c) := by
  apply (D.circuit I c).continuous.isClosedEmbedding
  intro x y h
  obtain ⟨i,t,rfl⟩ := I.param_surjective c x
  obtain ⟨j,u,rfl⟩ := I.param_surjective c y
  rw [D.circuit_edge, D.circuit_edge] at h
  exact (D.pieces_eq_iff I c i j t u).mp h

theorem component_eq {i j : ι} {t u : Time} (h : D.edge i t = D.edge j u) :
    I.component i = I.component j := by
  rcases D.intersections i j t u h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · rfl
  · exact (I.component_next _).symm
  · exact I.component_next _

theorem circuit_disjoint : Pairwise fun a b =>
    Disjoint (Set.range (D.circuit I a)) (Set.range (D.circuit I b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  obtain ⟨i,t,rfl⟩ := I.param_surjective a x
  obtain ⟨j,u,rfl⟩ := I.param_surjective b y
  rw [D.circuit_edge, D.circuit_edge] at h
  apply hab
  simpa only [CycleIndex.component_edge] using D.component_eq I h.symm

/-- Each permutation orbit gives one embedded oriented component. -/
def assemble : OrientedLink where
  Component := I.Component
  finite := I.finite
  circle c := D.circuit I c
  embedding c := D.circuit_embedding I c
  disjoint := D.circuit_disjoint I

variable [Fintype ι]

def link := D.assemble (cycleIndex σ)

theorem link_edge (a : (cycleIndex σ).Component) (i : Fin ((cycleIndex σ).length a)) (t : Time) :
    D.link.circle a (wrap (slot i t)) = D.edge ((cycleIndex σ).edge ⟨a,i⟩) t :=
  D.circuit_edge _ _ _ _

theorem edge_subset (i : ι) :
    Set.range (D.edge i) ⊆ Set.range (D.link.circle ((cycleIndex σ).component i)) := by
  obtain ⟨⟨a,k⟩,rfl⟩ := (cycleIndex σ).edge.surjective i
  rw [CycleIndex.component_edge]
  rintro _ ⟨t,rfl⟩
  exact ⟨wrap (slot k t), D.link_edge a k t⟩

/-- The union of the circles is exactly the union of the given arcs. -/
theorem link_range :
    (⋃ a, Set.range (D.link.circle a)) = ⋃ i, Set.range (D.edge i) := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun a => ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,t,rfl⟩ := (cycleIndex σ).param_surjective a x
    exact Set.mem_iUnion.mpr ⟨(cycleIndex σ).edge ⟨a,i⟩, t, (D.link_edge a i t).symm⟩
  · exact Set.iUnion_subset fun i _ h =>
      Set.mem_iUnion.mpr ⟨(cycleIndex σ).component i, D.edge_subset i h⟩

def framed (f : Cycles.Component σ → ℤ) : FramedLink := ⟨D.link, f⟩

end ArcDiagram

end UMTC.Embedding
