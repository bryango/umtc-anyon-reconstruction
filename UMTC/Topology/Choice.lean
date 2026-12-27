module

public import UMTC.Topology.Presentation

/-!
# Independence of relative smoothing

The orientation on the untouched exterior determines the oriented
diffeomorphism class. Any choice of relative smoothings therefore gives
a surjection onto oriented diffeomorphism classes.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Filling

/-- All relative smoothings of a fixed oriented filling give the same class. -/
theorem smoothing_independent (moise : MoiseUniqueness) {L : OrientedLink} {T : L.Tubes}
    {k : L.Component → ℤ} (s t : T.Smooth k) : s.toClass = t.toClass := by
  apply (s.toClass_eq_iff t.manifold).mpr
  exact moise _ _ (Homeomorph.refl (T.Filled k))
    (filled_patch s t (Homeomorph.refl T.Exterior) _
      ⟨∅, isCompact_empty, fun _ _ _ _ => rfl⟩ (fun _ => rfl))

/-- In particular, the surgery class is independent of how one smooths the seams. -/
theorem surgeryClass_independent (moise : MoiseUniqueness) (b : FramedBraid)
    (s t : b.Smoothing) : b.surgeryClass s = b.surgeryClass t :=
  smoothing_independent moise s t

/-- Any choice of relative smoothings gives all oriented diffeomorphism classes. -/
theorem fill_surjective (lw : LickorishWallace) (alex : FramedAlexander)
    (moise : MoiseUniqueness) (h : RelativeSmoothing) : Function.Surjective h.fill := by
  apply h.surjective_iff.mpr
  intro M
  obtain ⟨b,hb⟩ := braidCoverage lw alex moise M
  exact ⟨b,hb _⟩

end UMTC.Topology
