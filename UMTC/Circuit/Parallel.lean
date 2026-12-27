module

public import UMTC.Circuit.Test
import UMTC.Circuit.Naturality
import UMTC.Probe.Trace
import UMTC.Calculus.Elementary

/-!
# Parallel products of observations

Side by side placement keeps the two cycle sets disjoint. The ribbon
trace and both color weights are multiplicative under this operation.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open UMTC.Model

namespace UMTC.Circuit.Test

variable {A : Type}

/-- The empty test has trace one. -/
def empty : Test A := ⟨.empty, .id _⟩

/-- Place two tests side by side, preserving each strand name. -/
def par (s t : Test A) : Test A :=
  ⟨s.tree.pair t.tree, s.gate.par t.gate⟩

/-- Simultaneous observation of a list of closed braids. -/
def parallel : List (Test A) → Test A
  | [] => empty
  | s :: l => s.par (parallel l)

variable (s t : Test A) (C : UMTC.Category) (ρ : A → C.Label)

theorem observe_empty : (empty : Test A).observe C ρ = 1 := by
  let z : Test A := empty
  let _ : IsEmpty z.gate.Cycle := ⟨fun c => Empty.elim c.out⟩
  let _ : IsEmpty z.tree.Port := inferInstanceAs (IsEmpty Empty)
  change z.observe C ρ = _
  rw [observe, cycleWeight, probeWeight, Fintype.prod_empty, Fintype.prod_empty,
    one_mul, one_mul]
  change qtrace (𝟙 (simple C C.unit)) = _
  rw [qtrace_id_simple, C.coherent.modular.unit_dim]

theorem cycleWeight_par :
    (s.par t).cycleWeight C ρ = s.cycleWeight C ρ * t.cycleWeight C ρ := by
  let _ : Fintype (Cycle s.gate.perm) := inferInstanceAs (Fintype s.gate.Cycle)
  let _ : Fintype (Cycle t.gate.perm) := inferInstanceAs (Fintype t.gate.Cycle)
  let _ : Fintype (Cycle (ι := s.tree.Port ⊕ t.tree.Port) (s.par t).gate.perm) :=
    inferInstanceAs (Fintype (s.par t).gate.Cycle)
  exact prodCycles s.gate.perm t.gate.perm (s.par t).gate.perm rfl (fun i => C.d (ρ i) / C.D)
    (s.par t).tree.name (s.par t).gate.name_perm

theorem probeWeight_par :
    (s.par t).probeWeight C ρ = s.probeWeight C ρ * t.probeWeight C ρ := by
  change (∏ p : s.tree.Port ⊕ t.tree.Port, (C.D / C.d (ρ ((s.par t).tree.name p))) ^ 2) = _
  rw [Fintype.prod_sum_type]
  rfl

theorem value_par :
    (s.par t).value C ρ = s.value C ρ * t.value C ρ :=
  qtrace_tensor (s.gate.eval (fun a => simple C (ρ a))) (t.gate.eval (fun a => simple C (ρ a)))

theorem observe_par :
    (s.par t).observe C ρ = s.observe C ρ * t.observe C ρ := by
  rw [observe, cycleWeight_par, probeWeight_par, value_par, observe, observe]
  ac_rfl

theorem observe_parallel (l : List (Test A)) (C : UMTC.Category) (ρ : A → C.Label) :
    (parallel l).observe C ρ = (l.map (fun t => t.observe C ρ)).prod := by
  induction l with
  | nil => exact observe_empty C ρ
  | cons s l ih => rw [parallel, observe_par, ih, List.map_cons, List.prod_cons]

end UMTC.Circuit.Test
