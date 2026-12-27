module

public import UMTC.Detection.LinkMatching
public import UMTC.Detection.Pair

/-!
# Dual color constraints on marked links

For each name, close two upward strands with a meridian projecting
onto the tensor unit. The product of these observations vanishes
unless the two copies of every name carry dual colors.
-/

public section

open scoped Classical

namespace UMTC.MarkedLink

/-- A family of blackboard-framed links imposing all the duality constraints
at once, independently of the category and of the color assignment. -/
theorem dual_constraints (A : Type) [Fintype A] :
    ∃ l : List (MarkedLink (A ⊕ A)),
      (∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) ∧
      ∀ (C : UMTC.Category) (ρ : A ⊕ A → C.Label),
        (l.map (fun L => L.observe C ρ)).prod =
          ∏ a : A, if ρ (.inr a) = C.duality.dual (ρ (.inl a))
            then C.D * (C.D / C.d (ρ (.inl a))) ^ 2 else 0 := by
  choose L h using fun a : A => (Circuit.Test.dualTest (Sum.inl a) (Sum.inr a)).asLink
  refine ⟨(Finset.univ : Finset A).toList.map L, ?_, fun C ρ => ?_⟩
  · intro K hK
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hK
    exact (h a).1
  · rw [List.map_map, Finset.prod_map_toList]
    refine Finset.prod_congr rfl fun a _ => ?_
    exact ((h a).2 C ρ).trans (Circuit.Test.observe_dualTest C ρ (.inl a) (.inr a))

end UMTC.MarkedLink
