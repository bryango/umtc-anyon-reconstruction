module

public import UMTC.Topology.BasicInputs

/-!
# Descent of doubly periodic functions

The quotient by the two independent unit translations is the product
of the two oriented circles. Its projection is an open quotient map.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding

/-- A continuous function on the plane with both unit periods descends
to a continuous function on the torus. -/
theorem torus_descent (G : ℝ × ℝ → ℝ) (hG : Continuous G)
    (hx : ∀ z, G (z + (1,0)) = G z) (hy : ∀ z, G (z + (0,1)) = G z) :
    ∃ g : Torus → ℝ, Continuous g ∧ ∀ z : ℝ × ℝ, g ((z.1 : Loop), (z.2 : Loop)) = G z := by
  have hq : IsOpenQuotientMap ((↑) : ℝ → Loop) :=
    QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))
  have px (y : ℝ) : Function.Periodic (fun x : ℝ => G (x,y)) 1 := by
    intro x
    simpa using hx (x,y)
  have py : Function.Periodic (fun y : ℝ => (px y).lift) 1 := by
    intro y
    funext u
    obtain ⟨x,rfl⟩ := hq.surjective u
    change G (x,y + 1) = G (x,y)
    simpa using hy (x,y)
  refine ⟨fun z => py.lift z.2 z.1, ?_, fun _ => rfl⟩
  exact (hq.prodMap hq).continuous_comp_iff.mp hG

end UMTC.Topology
