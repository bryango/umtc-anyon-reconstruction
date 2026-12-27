module

public import UMTC.Topology.Compare
public import UMTC.RT.Statement
import UMTC.Smoothing.Realization

/-!
# From link surgery to closed braid surgery

Braid the framed link and glue the transported exterior to the same
incoming solid tori. The resulting homeomorphism agrees with the original
Cartesian coordinates on an open patch away from the link motion.
Uniqueness of oriented smoothing then applies to any smooth realization.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Filling

/-- The framed braid theorem transports surgery on a given smooth link. -/
theorem FramedAlexander.surgery (alex : FramedAlexander) (moise : MoiseUniqueness)
    {L : OrientedLink} {T : L.Tubes} (hT : SmoothPositive T)
    (k : L.Component → ℤ) (s : T.Smooth k) :
    ∃ b : FramedBraid, ∀ t : b.Smoothing, t.manifold.OrientedDiffeomorphic s.manifold := by
  obtain ⟨b,e,f,hf,hs⟩ := alex L T hT k
  refine ⟨b, fun t => oriented_fillings e f ?_ moise hf t s⟩
  intro c x
  simpa only [Pi.zero_apply, sub_zero] using hs c x

/-- Coverage holds for every choice of oriented smoothing of the braid fillings. -/
theorem braidCoverage (lw : LickorishWallace) (alex : FramedAlexander)
    (moise : MoiseUniqueness) (M : ClosedThreeManifold.{0}) :
    ∃ b : FramedBraid, ∀ s : b.Smoothing, s.manifold.OrientedDiffeomorphic M := by
  obtain ⟨L,T,hT,k,s,hM⟩ := lw M
  obtain ⟨b,hb⟩ := alex.surgery moise hT k s
  exact ⟨b, fun t => (hb t).trans hM⟩

/-- A relative smoothing of the constructed topological filling exists in Lean. -/
theorem braidPresentation (lw : LickorishWallace) (alex : FramedAlexander)
    (moise : MoiseUniqueness) : BraidPresentation := by
  intro M
  obtain ⟨b,hb⟩ := braidCoverage lw alex moise M
  exact ⟨b,relativeSmoothing.choose b,hb _⟩

end UMTC.Topology
