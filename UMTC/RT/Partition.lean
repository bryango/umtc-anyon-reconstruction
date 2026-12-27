module

public import UMTC.RT.Statement

/-!
# The partition function defined by surgery

The value at an oriented diffeomorphism class is computed by choosing
one presentation. Independence of the ordinary surgery sum is the
standard well-definedness theorem for the RT invariant.
-/

@[expose] public section

noncomputable section

namespace UMTC

/-- Two presentations of the same oriented manifold have the same
signature-corrected surgery sum. -/
def SurgeryIndependence (C : UnitaryModularCategory) : Prop :=
  ∀ (b : FramedBraid) (s : b.Smoothing) (d : FramedBraid) (t : d.Smoothing),
    s.manifold.OrientedDiffeomorphic t.manifold → C.braidRT b = C.braidRT d

namespace BraidPresentation

variable (cover : BraidPresentation)

include cover in
/-- Each oriented class has an ordinary braid surgery presentation. -/
theorem exists_braid (x : OrientedThreeManifold.{0}) :
    ∃ (b : FramedBraid) (s : b.Smoothing), b.surgeryClass s = x := by
  obtain ⟨M, rfl⟩ := ClosedThreeManifold.toClass_surjective x
  obtain ⟨b, s, h⟩ := cover M
  exact ⟨b, s, (b.surgeryClass_eq_iff s M).mpr h⟩

def braid (x : OrientedThreeManifold.{0}) : FramedBraid :=
  (cover.exists_braid x).choose

theorem braid_spec (x : OrientedThreeManifold.{0}) :
    ∃ s, (cover.braid x).surgeryClass s = x := (cover.exists_braid x).choose_spec

end BraidPresentation

/-- Compute the RT partition function using an ordinary framed braid
presentation of the given oriented diffeomorphism class. -/
def UnitaryModularCategory.Z (C : UnitaryModularCategory) (cover : BraidPresentation)
    (x : OrientedThreeManifold.{0}) : ℂ :=
  C.braidRT (cover.braid x)

end UMTC
