module

public import Mathlib.Topology.Connected.Basic

/-!
# Preconnectedness of a link exterior

Consider a closed cover of the space left after removing an open set.
If both sides of the cover are nonempty, adjoining the closure of the
removed set to one side forces the other side to meet the frontier,
unless the two sides already meet. A preconnected frontier therefore
prevents the removal from separating the space.
-/

@[expose] public section

namespace UMTC.Filling

open Set

variable {X ι : Type} [TopologicalSpace X]

/-- Removing one open set whose frontier remains in the ambient set. -/
theorem preconnected_sdiff {S U : Set X} (hs : IsPreconnected S) (ho : IsOpen U)
    (hsf : frontier U ⊆ S) (hf : IsPreconnected (frontier U)) :
    IsPreconnected (S \ U) := by
  have hsub : frontier U ⊆ S \ U := by
    intro x hx
    exact ⟨hsf hx, (ho.frontier_eq ▸ hx : x ∈ closure U \ U).2⟩
  have meet (A B : Set X) (ha : IsClosed A) (hb : IsClosed B) (hc : S \ U ⊆ A ∪ B)
      (hA : ((S \ U) ∩ A).Nonempty) (hB : ((S \ U) ∩ B).Nonempty) :
      ((S \ U) ∩ (A ∩ B)).Nonempty ∨ (frontier U ∩ A).Nonempty := by
    have hcov : S ⊆ (A \ U) ∪ (B ∪ closure U) := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inr (.inr (subset_closure hxU))
      exact (hc ⟨hx, hxU⟩).imp (fun h => ⟨h, hxU⟩) Or.inl
    obtain ⟨x, ⟨hxs, hxu⟩, hxa⟩ := hA
    obtain ⟨y, ⟨hys, _⟩, hyb⟩ := hB
    obtain ⟨z, hzs, ⟨hza, hzu⟩, hzb | hzf⟩ :=
      isPreconnected_closed_iff.mp hs _ _ (ha.sdiff ho) (hb.union isClosed_closure)
        hcov ⟨x, hxs, hxa, hxu⟩ ⟨y, hys, Or.inl hyb⟩
    · exact Or.inl ⟨z, ⟨hzs, hzu⟩, hza, hzb⟩
    · exact Or.inr ⟨z, by rw [ho.frontier_eq]; exact ⟨hzf, hzu⟩, hza⟩
  refine isPreconnected_closed_iff.mpr ?_
  intro A B ha hb hc hA hB
  rcases meet A B ha hb hc hA hB with h | hfa
  · exact h
  rcases meet B A hb ha (by rwa [union_comm]) hB hA with h | hfb
  · rwa [inter_comm B A] at h
  obtain ⟨x, hx, hxAB⟩ := isPreconnected_closed_iff.mp hf A B ha hb (hsub.trans hc) hfa hfb
  exact ⟨x, hsub hx, hxAB⟩

/-- The exterior of finitely many pairwise disjoint open sets with
preconnected frontiers in a connected space is preconnected. -/
theorem exterior_preconnected [ConnectedSpace X] [Fintype ι]
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hf : ∀ i, IsPreconnected (frontier (U i)))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    IsPreconnected (⋃ i, U i)ᶜ := by
  suffices ∀ s : Set ι, s.Finite → IsPreconnected (⋃ i ∈ s, U i)ᶜ by
    simpa using this univ finite_univ
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using (isPreconnected_univ : IsPreconnected (univ : Set X))
  | @insert i s hi _ ih =>
    rw [biUnion_insert, union_comm, compl_union, ← sdiff_eq]
    refine preconnected_sdiff ih (ho i) ?_ (hf i)
    intro x hx hu
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hu
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    exact Set.disjoint_left.mp ((hd hne).closure_left (ho j)) (frontier_subset_closure hx) hxj

end UMTC.Filling
