module

public import UMTC.Geometry.Routing
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Linarith

/-!
# Polygonal realizations of permutation graphs

Put a fresh vertex in the middle of every edge. The first halves then
have pairwise distinct endpoints, as do the second halves. We can route
the first family and add its segments to the obstacles for the second.
This also draws a simple loop at each fixed point of the permutation.
-/

public section

open scoped Classical unitInterval

namespace UMTC.Embedding

open Geometry

variable {ι : Type}

private theorem graph_mono {s t : Finset Edge} (h : s ⊆ t) : graph s ⊆ graph t := by
  intro x hx
  obtain ⟨o, ho, he⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨o, h ho, he⟩

private theorem graph_union (s t : Finset Edge) : graph (s ∪ t) = graph s ∪ graph t := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨o, ho, he⟩ := Set.mem_iUnion₂.mp hx
    rcases Finset.mem_union.mp ho with h | h
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨o, h, he⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨o, h, he⟩)
  · exact Set.union_subset (graph_mono Finset.subset_union_left)
      (graph_mono Finset.subset_union_right)

private theorem fresh [Fintype ι] (a : ι ↪ Point) (s : Finset Edge) :
    ∃ m : ι ↪ Point, (∀ i j, a i ≠ m j) ∧ ∀ i, m i ∉ graph s := by
  let forbidden := Finset.univ.image (fun i => (a i, a i, a i)) ∪ s.image (fun o => (o.1, o))
  let p := (Fintype.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans ((dense_off_planes forbidden).infinite.natEmbedding _))
  let m := p.trans (Function.Embedding.subtype _)
  have hm (i : ι) : ∀ v ∈ forbidden, m i ∉ plane v.1 v.2.1 v.2.2 := (p i).property
  refine ⟨m, ?_, ?_⟩
  · intro i j he
    apply hm j (a i, a i, a i) (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [← he]
    exact mem_affineSpan ℝ (by simp)
  · intro i hx
    obtain ⟨o, ho, he⟩ := Set.mem_iUnion₂.mp hx
    apply hm i (o.1, o) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ho))
    have h₁ : o.1 ∈ plane o.1 o.1 o.2 := mem_affineSpan ℝ (by simp)
    have h₂ : o.2 ∈ plane o.1 o.1 o.2 := mem_affineSpan ℝ (by simp)
    apply affineSpan_pair_le_of_mem_of_mem h₁ h₂
    rw [segment_eq_image_lineMap] at he
    obtain ⟨t, _, ht⟩ := he
    rw [← ht]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private theorem halves [Fintype ι] (a b : ι ↪ Point) (hab : ∀ i j, a i ≠ b j)
    (s : Finset Edge) :
    ∃ f : ∀ i, Path (a i) (b i),
      (∀ i j t u, f i t = f j u → i = j ∧ t = u) ∧
      (∀ i, Set.range (f i) ∩ graph s ⊆ ends (a i, b i)) ∧
      ∀ i, ∃ p : Finset Edge, Set.range (f i) = graph p := by
  let e (i : ι) : Edge := (a i,b i)
  have he : Pairwise fun i j => Disjoint (ends (e i)) (ends (e j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [ends, e, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl
    · exact hy.elim (fun h => hij (a.injective h)) (hab i j)
    · exact hy.elim (hab j i).symm (fun h => hij (b.injective h))
  obtain ⟨R, _⟩ := route_in e he s (fun _ => Set.univ)
    (fun _ => isOpen_univ) (fun _ => Set.univ_nonempty)
  choose f hf hr using fun i => R.embedded i (hab i i)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j t u h
    have hij : i = j := by
      by_contra hne
      have hd : Disjoint (Set.range (f i)) (Set.range (f j)) := by
        rw [hr, hr]
        exact R.disjoint hne
      exact Set.disjoint_left.mp hd ⟨t, h⟩ ⟨u, rfl⟩
    subst j
    exact ⟨rfl, (hf i).injective h⟩
  · intro i
    rw [hr]
    exact R.meets_graph i
  · intro i
    refine ⟨{(a i, R.waypoint i),(b i, R.waypoint i)}, ?_⟩
    rw [hr]
    ext x
    simp [Routing.core, e, arc, graph]

private theorem join {a m b : ι → Point}
    (f : ∀ i, Path (a i) (m i)) (g : ∀ i, Path (m i) (b i))
    (hf : ∀ i j t u, f i t = f j u → i = j ∧ t = u)
    (hg : ∀ i j t u, g i t = g j u → i = j ∧ t = u)
    (hfg : ∀ i j t u, f i t = g j u →
      (i = j ∧ t = 1 ∧ u = 0) ∨ (b j = a i ∧ t = 0 ∧ u = 1))
    (i j : ι) (t u : I) (h : ((f i).trans (g i)) t = ((f j).trans (g j)) u) :
    (i = j ∧ t = u) ∨ (b i = a j ∧ t = 1 ∧ u = 0) ∨ (b j = a i ∧ u = 1 ∧ t = 0) := by
  rw [Path.trans_apply, Path.trans_apply] at h
  split_ifs at h with ht hu hu
  · obtain ⟨he, ht'⟩ := hf _ _ _ _ h
    have htu := congrArg Subtype.val ht'
    change 2 * (t : ℝ) = 2 * (u : ℝ) at htu
    exact .inl ⟨he, Subtype.ext (by linarith)⟩
  · rcases hfg _ _ _ _ h with ⟨_, _, hz⟩ | ⟨he, hz, ho⟩
    · have hu' := congrArg Subtype.val hz
      change 2 * (u : ℝ) - 1 = 0 at hu'
      linarith
    · have ht' := congrArg Subtype.val hz
      have hu' := congrArg Subtype.val ho
      change 2 * (t : ℝ) = 0 at ht'
      change 2 * (u : ℝ) - 1 = 1 at hu'
      exact .inr (.inr ⟨he, Subtype.ext (show (u : ℝ) = 1 by linarith),
        Subtype.ext (show (t : ℝ) = 0 by linarith)⟩)
  · rcases hfg _ _ _ _ h.symm with ⟨_, _, hz⟩ | ⟨he, hz, ho⟩
    · have ht' := congrArg Subtype.val hz
      change 2 * (t : ℝ) - 1 = 0 at ht'
      linarith
    · have hu' := congrArg Subtype.val hz
      have ht' := congrArg Subtype.val ho
      change 2 * (u : ℝ) = 0 at hu'
      change 2 * (t : ℝ) - 1 = 1 at ht'
      exact .inr (.inl ⟨he, Subtype.ext (show (t : ℝ) = 1 by linarith),
        Subtype.ext (show (u : ℝ) = 0 by linarith)⟩)
  · obtain ⟨he, ht'⟩ := hg _ _ _ _ h
    have htu := congrArg Subtype.val ht'
    change 2 * (t : ℝ) - 1 = 2 * (u : ℝ) - 1 at htu
    exact .inl ⟨he, Subtype.ext (by linarith)⟩

/-- Complete an existing polygonal tangle by joining its open ports.
Source and target positions may coincide, even for the same edge.
Each edge meets the given graph only at its prescribed ends. -/
theorem connect_ports [Fintype ι] (a b : ι ↪ Point) (s : Finset Edge) :
    ∃ f : ι → I → Point,
      (∀ i, Continuous (f i)) ∧
      (∀ i, f i 0 = a i) ∧
      (∀ i, f i 1 = b i) ∧
      (∀ i j t u, f i t = f j u →
        (i = j ∧ t = u) ∨ (b i = a j ∧ t = 1 ∧ u = 0) ∨ (b j = a i ∧ u = 1 ∧ t = 0)) ∧
      (∀ i, Set.range (f i) ∩ graph s ⊆ ends (a i, b i)) ∧
      ∀ i, ∃ p : Finset Edge, Set.range (f i) = graph p := by
  let obstacles := s ∪ Finset.univ.image (fun i => (b i,b i))
  have hsub : graph s ⊆ graph obstacles := graph_mono Finset.subset_union_left
  have pinned (i : ι) : b i ∈ graph obstacles :=
    Set.mem_iUnion₂.mpr ⟨(b i,b i), Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), left_mem_segment ℝ _ _⟩
  obtain ⟨m, hm, hs⟩ := fresh a obstacles
  have hmb (i j : ι) : m i ≠ b j := fun h => hs i (h.symm ▸ pinned j)
  obtain ⟨f, hf, hf₀, hfp⟩ := halves a m hm obstacles
  choose p hp using hfp
  let all := s ∪ Finset.univ.biUnion p
  have hf₁ (i : ι) : Set.range (f i) ⊆ graph all := by
    rw [hp]
    exact graph_mono ((Finset.subset_biUnion_of_mem p (Finset.mem_univ i)).trans
      Finset.subset_union_right)
  have hall : graph s ⊆ graph all := graph_mono Finset.subset_union_left
  obtain ⟨g, hg, hg₀, hgp⟩ := halves m b hmb all
  have hfg (i j : ι) (t u : I) (h : f i t = g j u) :
      (i = j ∧ t = 1 ∧ u = 0) ∨ (b j = a i ∧ t = 0 ∧ u = 1) := by
    have h' : g j u = m j ∨ g j u = b j :=
      hg₀ j ⟨Set.mem_range_self _, hf₁ i ⟨t, h⟩⟩
    rcases h' with hz | ho
    · obtain ⟨he, ht⟩ := hf i j t 1 (h.trans (hz.trans (f j).target.symm))
      exact .inl ⟨he, ht, (hg j j u 0 (hz.trans (g j).source.symm)).2⟩
    · have he : b j = a i :=
        Or.resolve_right (hf₀ i ⟨⟨t,h.trans ho⟩, pinned j⟩) (hmb i j).symm
      have ht := (hf i i t 0 ((h.trans ho).trans (he.trans (f i).source.symm))).2
      exact .inr ⟨he, ht, (hg j j u 1 (ho.trans (g j).target.symm)).2⟩
  let F (i : ι) : Path (a i) (b i) := (f i).trans (g i)
  refine ⟨fun i => F i, fun i => (F i).continuous, fun i => (F i).source,
    fun i => (F i).target, join f g hf hg hfg, ?_, ?_⟩
  · intro i
    change Set.range ((f i).trans (g i)) ∩ graph s ⊆ _
    rw [Path.trans_range]
    rintro x ⟨hx, hxs⟩
    have hne : x ≠ m i := fun h => hs i (hsub (h ▸ hxs))
    rcases hx with hx | hx
    · exact Or.inl (Or.resolve_right (hf₀ i ⟨hx,hsub hxs⟩) hne)
    · exact Or.inr (Or.resolve_left (hg₀ i ⟨hx,hall hxs⟩) hne)
  · intro i
    obtain ⟨q, hq⟩ := hgp i
    refine ⟨p i ∪ q, ?_⟩
    change Set.range ((f i).trans (g i)) = _
    rw [Path.trans_range, hp, hq, graph_union]

/-- Draw each directed edge of a permutation through a fresh intermediate
vertex. Two parameters can coincide in space only when equal on the same
edge or when the permutation identifies a target with the next source.
The interiors of the edges avoid the prescribed polygonal graph. -/
theorem realize_edges [Fintype ι] (τ : Equiv.Perm ι) (loc : ι ↪ Point) (s : Finset Edge) :
    ∃ f : ι → I → Point,
      (∀ i, Continuous (f i)) ∧
      (∀ i, f i 0 = loc i) ∧
      (∀ i, f i 1 = loc (τ i)) ∧
      (∀ i j t u, f i t = f j u →
        (i = j ∧ t = u) ∨ (τ i = j ∧ t = 1 ∧ u = 0) ∨ (τ j = i ∧ u = 1 ∧ t = 0)) ∧
      (∀ i, Set.range (f i) ∩ graph s ⊆ ends (loc i, loc (τ i))) ∧
      ∀ i, ∃ p : Finset Edge, Set.range (f i) = graph p := by
  obtain ⟨f, hf, h₀, h₁, he, hs, hp⟩ := connect_ports loc (τ.toEmbedding.trans loc) s
  refine ⟨f, hf, h₀, h₁, ?_, hs, hp⟩
  intro i j t u h
  rcases he i j t u h with h' | ⟨h', ht, hu⟩ | ⟨h', hu, ht⟩
  · exact .inl h'
  · exact .inr (.inl ⟨loc.injective h',ht,hu⟩)
  · exact .inr (.inr ⟨loc.injective h',hu,ht⟩)

end UMTC.Embedding
