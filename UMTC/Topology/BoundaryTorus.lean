module

public import UMTC.Topology.BasicInputs
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Boundary tori of corresponding tubes

A homeomorphism taking one open tube to another takes their frontiers
to one another. The longitude and meridian parametrizations express
its restriction as a homeomorphism of the standard torus.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Geometry

theorem boundary_torus {L K : OrientedLink} (T : L.Tubes) (S : K.Tubes)
    (c : L.Component) (d : K.Component) (F : Point ≃ₜ Point)
    (ht : F '' T.inside c = S.inside d) :
    ∃ φ : Torus ≃ₜ Torus, ∀ x, F (T.boundary c x) = S.boundary d (φ x) := by
  have he : F '' Set.range (T.boundary c) = Set.range (S.boundary d) := by
    rw [T.boundary_range, S.boundary_range, F.image_frontier, ht]
  let u := (T.boundary_embedding c).toIsEmbedding.toHomeomorph
  let v := (S.boundary_embedding d).toIsEmbedding.toHomeomorph
  let g := (F.image (Set.range (T.boundary c))).trans (Homeomorph.setCongr he)
  refine ⟨(u.trans g).trans v.symm, fun x => ?_⟩
  exact congrArg Subtype.val (v.apply_symm_apply (g (u x))).symm

end UMTC.Topology
