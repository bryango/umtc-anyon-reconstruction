module

public import UMTC.Topology.BasicInputs

/-!
# Restricting a compactly supported motion to link exteriors

Extend the ambient homeomorphism over the point at infinity. Matching
the open tubes component by component identifies their complements,
retaining the boundary tori and the same fixed neighborhood of infinity.
-/

public section

noncomputable section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Geometry

theorem exterior_map {L K : OrientedLink} (T : L.Tubes) (S : K.Tubes)
    (e : L.Component ≃ K.Component) (F : Point ≃ₜ Point) (hF : CompactMotion F)
    (ht : ∀ c, F '' T.inside c = S.inside (e c)) :
    ∃ f : T.Exterior ≃ₜ S.Exterior, FixedNearInfinity T S f ∧
      ∀ (x : T.Exterior) (p : Point), x.val = OnePoint.some p →
        (f x).val = OnePoint.some (F p) := by
  have he (x : OnePoint Point) : x ∈ T.exteriorSet ↔ F.onePointCongr x ∈ S.exteriorSet := by
    apply not_congr
    constructor
    · intro hx
      obtain ⟨c,p,hp,rfl⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨e c, F p, ht c ▸ Set.mem_image_of_mem F hp, rfl⟩
    · intro hx
      obtain ⟨d,p,hp,h⟩ := Set.mem_iUnion.mp hx
      obtain ⟨c,rfl⟩ := e.surjective d
      rw [← ht c] at hp
      obtain ⟨q,hq,rfl⟩ := hp
      exact Set.mem_iUnion.mpr ⟨c, q, hq, F.onePointCongr.injective h⟩
  let f : T.Exterior ≃ₜ S.Exterior := F.onePointCongr.subtype he
  have hf (x : T.Exterior) (p : Point) (hx : x.val = OnePoint.some p) :
      (f x).val = OnePoint.some (F p) := congrArg F.onePointCongr hx
  obtain ⟨B,hB,hfixed⟩ := hF
  refine ⟨f, ⟨B,hB,?_⟩, hf⟩
  intro x p hx hp
  rw [hf x p hx, hfixed p hp, hx]

end UMTC.Topology
