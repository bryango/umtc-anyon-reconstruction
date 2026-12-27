module

public import UMTC.Filling.Surgery
public import UMTC.Embedding.ArtinBlackboard

/-!
# The attaching curves in writhe-corrected coordinates

The page longitude on the boundary is an outward radial parallel of
the projected braid. Subtracting its measured self-writhe from the
transverse coordinate puts the gluing map in the usual absolute
integer-framing convention.
-/

@[expose] public section

noncomputable section

namespace UMTC.FramedBraid

open UMTC.Embedding UMTC.Embedding.Artin UMTC.Filling

variable (b : FramedBraid)

/-- Logarithmic radial displacement at the actual boundary. -/
def pageRadius (c : Crossing.Cycle b.word) : ℝ :=
  b.braid.radius * b.tubes.radius c

theorem pageRadius_pos (c : Crossing.Cycle b.word) : 0 < b.pageRadius c :=
  mul_pos b.braid.radius_pos (b.tubes.radius_pos c)

/-- The zero-angle section is the radial push-off used to compute writhe. -/
theorem page_longitude (c : Crossing.Cycle b.word) (t : Loop) :
    b.pageBoundary c (t,0) = (b.braid.radial (b.pageRadius c)).closure.circle c t := by
  have hr : |b.tubes.radius c| ≤ 1 := by
    rw [abs_of_pos (b.tubes.radius_pos c)]
    exact (b.tubes.radius_lt_one c).le
  refine Eq.trans ?_ (b.braid.radial_solid _ hr c t).symm
  rw [pageBoundary]
  refine congrArg (fun z => b.braid.solid c (t,z)) (Subtype.ext ?_)
  simp [pageDisk, page, rotateDisk, OrientedLink.Tubes.meridian, loopHomeomorphCircle,
    AddCircle.homeomorphCircle_apply]

theorem page_longitude_disjoint (c d : Crossing.Cycle b.word) :
    Disjoint (Set.range (b.link.circle c)) (Set.range fun t => b.pageBoundary d (t,0)) := by
  simp only [page_longitude, pageRadius]
  exact b.braid.radial_disjoint _ (b.tubes.radius_pos d) (b.tubes.radius_lt_one d).le c d

/-- A nonempty word has at least two sites, so the whole boundary
displacement lies below the site spacing. -/
theorem pageRadius_lt_one (c : Crossing.Cycle b.word) (hw : b.word ≠ []) :
    b.pageRadius c < 1 := by
  have hn : 2 ≤ b.strands := by
    have g := (b.word.head hw).width
    omega
  exact (mul_lt_of_lt_one_right b.braid.radius_pos (b.tubes.radius_lt_one c)).trans
    (radius_lt_one b.word hn)

theorem page_longitude_count (c : Crossing.Cycle b.word) (hw : b.word ≠ []) :
    b.parallelCount ⟨b.pageRadius c, b.pageRadius_pos c, b.pageRadius_lt_one c hw⟩ c c =
      b.blackboard c :=
  b.radial_blackboard _ c

/-- For the identity braid all strands and their boundary parallels lie at height zero. -/
theorem page_flat (c : Crossing.Cycle b.word) (hw : b.word = [])
    (i j : Fin b.strands) (t u : Time) :
    b.braid.strand3 i t 2 =
      (b.braid.radial (b.pageRadius c)).strand3 j u 2 ∧ b.blackboard c = 0 := by
  constructor
  · rw [Braid.strand3, Braid.strand3, Braid.radial_strand]
    change (Artin.word b.word i t).2 = (Artin.word b.word j u).2
    rw [hw]
    rfl
  · let _ : IsEmpty (Fin b.word.length) := by rw [hw, List.length_nil]; infer_instance
    exact Finset.sum_of_isEmpty _

/-- In the corrected coordinates the attachment uses the absolute framing. -/
theorem boundary_absolute (c : Crossing.Cycle b.word) (x : Loop × Loop) :
    b.tubes.boundary c (slope 0 x) =
      b.correctedBoundary c (slope (b.link.framing c) x) := by
  have h := b.braid.boundary_slope b.framing c 0 x
  rw [add_zero] at h
  change _ = b.pageBoundary c (x.2, b.link.framing c • x.2 - x.1 - b.blackboard c • x.2)
  rw [link_framing, add_smul, add_sub_assoc, add_sub_cancel_left]
  exact h

/-- The meridian of the incoming solid torus is identified with this exact curve
in the topological quotient used by the reconstruction theorem. -/
theorem surgery_meridian_absolute (c : Crossing.Cycle b.word) (t : Loop) :
    ∃ x : b.tubes.Exterior,
      x.val = OnePoint.some (b.correctedBoundary c (t,b.link.framing c • t)) ∧
      b.tubes.plug 0 c (rim (0,t)) = b.tubes.includeExterior 0 x := by
  refine ⟨b.tubes.site c (slope 0 (0,t)),?_,(b.tubes.seam 0 c (0,t)).symm⟩
  apply congrArg OnePoint.some
  rw [← slope_meridian, boundary_absolute]

end UMTC.FramedBraid
