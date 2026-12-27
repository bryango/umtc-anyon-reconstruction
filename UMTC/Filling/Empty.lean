module

public import UMTC.Filling.Realization

/-!
# Empty surgery

For the empty link the compactified exterior is the entire sphere.
The quotient has no further points or identifications.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.OrientedLink.Tubes

open Filling

variable {L : OrientedLink} [IsEmpty L.Component] (T : L.Tubes) (k : L.Component → ℤ)

theorem empty_exterior : T.exteriorSet = Set.univ := by
  simp [exteriorSet]

def emptyExteriorHomeomorph : T.Exterior ≃ₜ Sphere3 :=
  Topology.IsEmbedding.subtypeVal.toHomeomorphOfSurjective fun p =>
    ⟨⟨p, by rw [T.empty_exterior]; trivial⟩,rfl⟩

def emptyQuotientHomeomorph : T.Exterior ≃ₜ T.Filled k :=
  (T.includeExterior_embedding k).toIsEmbedding.toHomeomorphOfSurjective fun p => by
    rcases T.filled_cases k p with h | ⟨c,_⟩
    · exact h
    · exact isEmptyElim c

def emptyHomeomorph : T.Filled k ≃ₜ Sphere3 :=
  (T.emptyQuotientHomeomorph k).symm.trans T.emptyExteriorHomeomorph

theorem emptyHomeomorph_apply (x : T.Exterior) :
    T.emptyHomeomorph k (T.includeExterior k x) = x.val := by
  change T.emptyExteriorHomeomorph
    ((T.emptyQuotientHomeomorph k).symm (T.emptyQuotientHomeomorph k x)) = x.val
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem emptyHomeomorph_finite (p : Geometry.Point) :
    ∃ x : T.outside, T.emptyHomeomorph k (T.untouched k x) = OnePoint.some p := by
  refine ⟨⟨p, by simp [outside]⟩,?_⟩
  exact T.emptyHomeomorph_apply k _

end UMTC.Embedding.OrientedLink.Tubes

namespace UMTC.FramedBraid

instance emptyComponents : IsEmpty empty.link.Component :=
  ⟨fun c => Fin.elim0 (Quotient.out (c : Crossing.Cycle empty.word))⟩

/-- Empty surgery recovers the original three-sphere. -/
def emptySurgery : empty.SurgerySpace ≃ₜ Filling.Sphere3 :=
  empty.tubes.emptyHomeomorph 0

end UMTC.FramedBraid
