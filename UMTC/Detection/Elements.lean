module

public import UMTC.Circuit.Test
public import UMTC.Calculus.Elementary
import UMTC.Calculus.RibbonTraceSpin
import UMTC.Probe.Trace

/-!
# Elementary closed braids

A Kirby meridian detects the tensor unit on one strand and the vacuum
multiplicity on three upward strands. Closing a single crossing gives
the ribbon twist weighted by the dimension of its strand.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace UMTC.Circuit.Test

variable {A : Type}

def vacuum (a : A) : Test A := ⟨.leaf a, .meridian _⟩

def triple (a b c : A) : Test A :=
  ⟨.pair (.pair (.leaf a) (.leaf b)) (.leaf c), .meridian _⟩

def selfCross (a : A) : Test A :=
  ⟨.pair (.leaf a) (.leaf a), .over _ _⟩

variable (C : UMTC.Category) (ρ : A → C.Label)

theorem value_vacuum (a : A) :
    (vacuum a).value C ρ = C.D * Tensor.delta C.unit (ρ a) := by
  change Model.qtrace (Model.kirbyMap (Model.simple C (ρ a))) = _
  rw [Model.kirbyMap_eq, Model.qtrace_smul, Model.qtrace_vacuum_one]

theorem value_triple (a b c : A) :
    (triple a b c).value C ρ = C.D * (C.mult (ρ a, ρ b, C.duality.dual (ρ c)) : ℂ) := by
  let X := Model.tensor (Model.simple C (ρ a)) (Model.simple C (ρ b))
  have h := Model.qtrace_vacuum_three C (ρ a) (ρ b) (C.duality.dual (ρ c))
  change Model.qtrace (Model.vacuum
    (Model.tensor X (Model.dual (Model.dual (Model.simple C (ρ c)))))) = _ at h
  rw [Model.dual_dual] at h
  change Model.qtrace (Model.kirbyMap (Model.tensor X (Model.simple C (ρ c)))) = _
  rw [Model.kirbyMap_eq, Model.qtrace_smul, h]

theorem value_selfCross (a : A) :
    (selfCross a).value C ρ = C.d (ρ a) * C.twist (ρ a) := by
  have h := Model.trace_braid_spin (Model.simple C (ρ a)) (𝟙 _)
  rw [Model.tensorMap_id, CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp,
    Model.qtrace_twist] at h
  exact h

end UMTC.Circuit.Test
