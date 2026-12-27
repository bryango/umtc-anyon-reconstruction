module

public import UMTC.Embedding.Artin
public import UMTC.Embedding.Framing

/-!
# Surgery neighborhoods of Artin closures

Each page of the solid torus carries an oriented normal disk with axes
given by increasing log radius and decreasing height. Following one
component rotates this disk by the specified number of extra twists.
-/

@[expose] public section

noncomputable section

namespace UMTC.FramedBraid

open UMTC.Embedding

variable (b : FramedBraid)

/-- Disjoint closed solid tori with the prescribed cores and extra twists. -/
def tubes : b.link.toOrientedLink.Tubes := b.braid.neighborhood b.framing

theorem tubes_edge (c : Crossing.Cycle b.word)
    (i : Fin ((cycleIndex (Crossing.permutation b.word)).length c)) (t : Time) (z : RoundDisk) :
    b.tubes.coord c (wrap (slot i t),z) =
      torus (wrap t) (b.braid.strand ((cycleIndex (Crossing.permutation b.word)).edge ⟨c,i⟩) t +
        b.braid.radius • page (rotateDisk (b.framing c) (wrap (slot i t)) z).val) :=
  b.braid.neighborhood_edge b.framing c i t z

end UMTC.FramedBraid
