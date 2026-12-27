module

public import UMTC.Filling.Atlas
public import UMTC.Filling.Orientation
public import UMTC.Filling.BraidSlope
public import UMTC.Embedding.ArtinFraming

/-!
# Oriented surgery on a framed braid closure

The chosen product coordinates already incorporate the extra twists on
each component. We therefore attach the incoming meridian with coefficient
zero in these coordinates. Its slope in the page framing includes the
extra twists exactly once.

The topological manifold, its attaching curves and its untouched Cartesian
chart are constructed before any choice of relative smoothing.
-/

@[expose] public section

noncomputable section

namespace UMTC

open UMTC.Embedding Filling
open scoped Classical

namespace FramedBraid

variable (b : FramedBraid)

/-- Dehn surgery on the actual embedded framed closure. -/
abbrev SurgerySpace := b.tubes.Filled 0

/-- The topological atlas includes charts across the attaching tori. -/
@[instance_reducible] def surgeryAtlas : ChartedSpace Model3 b.SurgerySpace :=
  b.tubes.topologicalCharts 0

theorem surgery_chart_nonempty : (b.tubes.fixedChart 0).source.Nonempty := by
  rw [b.tubes.fixedChart_source]
  exact Set.range_nonempty _

/-- The incoming meridian winds once around the component.
Its transverse winding is measured from the page framing. -/
theorem surgery_meridian (c : Crossing.Cycle b.word) (t : Loop) :
    ∃ x : b.tubes.Exterior,
      x.val = OnePoint.some (b.braid.solid c
        (t,pageDisk (rotateDisk 0 t (b.tubes.meridian c (b.framing c • t))))) ∧
      b.tubes.plug 0 c (rim (0,t)) = b.tubes.includeExterior 0 x := by
  refine ⟨b.tubes.site c (slope 0 (0,t)),?_,(b.tubes.seam 0 c (0,t)).symm⟩
  apply congrArg OnePoint.some
  have hm := b.braid.boundary_meridian b.framing c 0 t
  rw [add_zero] at hm
  exact hm

/-- The diagonal records the blackboard writhe and the page-relative winding. -/
theorem surgery_framing (c : Crossing.Cycle b.word) :
    b.form (fun d => if d = c then 1 else 0) =
      (b.blackboard c : ℝ) + (b.framing c : ℝ) := by
  rw [b.form_component, b.link_framing, Int.cast_add]

/-- An oriented smoothing of this quotient relative to its untouched chart. -/
abbrev Smoothing := b.tubes.Smooth 0

def surgeryClass (s : b.Smoothing) : OrientedThreeManifold := s.toClass

theorem surgeryClass_eq_iff (s : b.Smoothing) (M : ClosedThreeManifold) :
    b.surgeryClass s = M.toClass ↔ s.manifold.OrientedDiffeomorphic M :=
  s.toClass_eq_iff M

end FramedBraid

namespace Filling

/-- The relative smoothing existence statement for the constructed spaces. -/
def RelativeSmoothing : Prop := ∀ b : FramedBraid, Nonempty b.Smoothing

namespace RelativeSmoothing

variable (h : RelativeSmoothing)

def choose (b : FramedBraid) : b.Smoothing := Classical.choice (h b)

def fill (b : FramedBraid) : OrientedThreeManifold := b.surgeryClass (h.choose b)

theorem fill_eq_iff (b : FramedBraid) (M : ClosedThreeManifold) :
    h.fill b = M.toClass ↔ (h.choose b).manifold.OrientedDiffeomorphic M :=
  b.surgeryClass_eq_iff _ _

/-- Coverage by these surgeries is exactly the oriented presentation theorem
for the selected smooth representatives. -/
theorem surjective_iff : Function.Surjective h.fill ↔
    ∀ M : ClosedThreeManifold, ∃ b : FramedBraid, (h.choose b).manifold.OrientedDiffeomorphic M := by
  constructor
  · intro hs M
    obtain ⟨b,hb⟩ := hs M.toClass
    exact ⟨b,(h.fill_eq_iff b M).mp hb⟩
  · intro hp m
    obtain ⟨M,rfl⟩ := ClosedThreeManifold.toClass_surjective m
    obtain ⟨b,hb⟩ := hp M
    exact ⟨b,(h.fill_eq_iff b M).mpr hb⟩

end RelativeSmoothing

end Filling

end UMTC
