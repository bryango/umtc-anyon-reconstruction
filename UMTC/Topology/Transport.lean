module

public import UMTC.Topology.BasicInputs
import UMTC.Topology.Reframe

/-!
# Transport of tubular neighborhoods

An ambient homeomorphism identifying the oriented cores transports
the entire system of tubular coordinates. It preserves the admissible
radii for each component, so it transports the smaller open tubes as well.
Regular neighborhood uniqueness then matches the prescribed target tubes.
-/

public section

noncomputable section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Geometry

/-- A composition is supported in the union of the two compact sets. -/
theorem CompactMotion.trans {f g : Point ≃ₜ Point} (hf : CompactMotion f)
    (hg : CompactMotion g) : CompactMotion (f.trans g) := by
  obtain ⟨A, ha, hfa⟩ := hf
  obtain ⟨B, hb, hgb⟩ := hg
  refine ⟨A ∪ B, ha.union hb, fun x hx => ?_⟩
  change g (f x) = x
  rw [hfa x (fun h => hx (.inl h)), hgb x (fun h => hx (.inr h))]

variable {L K : OrientedLink} (T : L.Tubes) (e : L.Component ≃ K.Component)
    (f : Point ≃ₜ Point) (hc : ∀ c t, f (L.circle c t) = K.circle (e c) t)

private def pushTubes : K.Tubes where
  coord c := f ∘ T.coord (e.symm c)
  embedding c := f.isClosedEmbedding.comp (T.embedding (e.symm c))
  core c t := by
    rw [Function.comp_apply, T.core, hc, e.apply_symm_apply]
  disjoint := by
    intro c d h
    rw [Set.range_comp, Set.range_comp]
    exact Set.disjoint_image_of_injective f.injective (T.disjoint (e.symm.injective.ne h))
  thick c := by
    rintro _ ⟨t,rfl⟩
    rw [Set.range_comp, ← f.image_interior]
    exact ⟨L.circle (e.symm c) t, T.thick _ (Set.mem_range_self t),
      by rw [hc, e.apply_symm_apply]⟩

private theorem push_coord (c : L.Component) :
    (pushTubes T e f hc).coord (e c) = f ∘ T.coord c := by
  change f ∘ T.coord (e.symm (e c)) = _
  rw [e.symm_apply_apply]

private theorem push_inside (c : L.Component) :
    f '' T.inside c = (pushTubes T e f hc).inside (e c) := by
  have hr : T.radius c = (pushTubes T e f hc).radius (e c) := by
    apply radius_eq
    intro r
    simp only [push_coord, Set.range_comp, ← f.image_interior, Function.comp_apply,
      f.injective.mem_set_image]
  rw [OrientedLink.Tubes.inside, OrientedLink.Tubes.inside, hr, Set.image_image,
    push_coord]
  rfl

/-- Extend the matching of oriented core circles to an ambient homeomorphism
carrying the open solid torus around each component to the prescribed one. -/
theorem TubularUniqueness.transport (u : TubularUniqueness) {L K : OrientedLink}
    (T : L.Tubes) (S : K.Tubes) (e : L.Component ≃ K.Component) (f : Point ≃ₜ Point)
    (hf : CompactMotion f) (hc : ∀ c t, f (L.circle c t) = K.circle (e c) t) :
    ∃ F : Point ≃ₜ Point, CompactMotion F ∧ (∀ c t, F (L.circle c t) = K.circle (e c) t) ∧
      ∀ c, F '' T.inside c = S.inside (e c) := by
  obtain ⟨g, hg, hgcore, hgtube⟩ := u K (pushTubes T e f hc) S
  refine ⟨f.trans g, hf.trans hg, fun c t => ?_, fun c => ?_⟩
  · change g (f (L.circle c t)) = _
    rw [hc, hgcore]
  · change (g ∘ f) '' T.inside c = _
    rw [Set.image_comp, push_inside T e f hc c, hgtube]

end UMTC.Topology
