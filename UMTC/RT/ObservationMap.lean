module

public import UMTC.RT.Observation
public import UMTC.Detection.LinkStatement
public import UMTC.Foundation.BraidMap
import UMTC.Intrinsic.BraidMap
import UMTC.Intrinsic.WeightsMap
import UMTC.BraidColor.Evaluation

/-!
# Invariance of marked link observations under fusion coordinates

The ordinary braid trace on simple colors agrees term by term with the
corresponding trace in the additive model. Thus the color sums, including
the joint moment of any list, can be evaluated in either description.
-/

public section

noncomputable section

namespace UMTC.UnitaryModularCategory

open scoped Classical

variable (C : UnitaryModularCategory) {A : Type}

theorem coloredTrace_eq {n : ℕ} (w : List (Crossing n)) (x : Crossing.Cycle w → C.Label) :
    C.coloredTrace w x = Model.closedBraid C.presentation.system w (x ∘ Crossing.cycle w) := by
  rw [← C.closedBraid_eq_coloredTrace, C.closedBraid_eq]
  exact C.presentation.closedBraid_eq w _

theorem dim_in_coordinates (a : C.Label) : C.d a = C.presentation.system.d a :=
  (C.d_eq a).trans (C.presentation.d_eq a)

theorem total_in_coordinates : C.D = C.presentation.system.D :=
  C.D_eq.trans C.presentation.D_eq

theorem twist_in_coordinates (a : C.Label) : C.twist a = C.presentation.system.twist a :=
  (C.twist_eq a).trans (C.presentation.twist_eq a)

variable (L : MarkedLink A) (ρ : A → C.Label)

theorem componentWeight_eq (m : Option A) (i : C.Label) :
    C.componentWeight ρ m i = Circuit.markWeight C.presentation.system ρ m i := by
  cases m with
  | none => exact congrArg₂ (· / ·) (C.dim_in_coordinates i) C.total_in_coordinates
  | some a => rfl

theorem linkValue_eq : C.linkValue L ρ = L.value C.presentation.system ρ := by
  unfold linkValue MarkedLink.value
  refine Finset.sum_congr rfl fun x _ => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_) (C.coloredTrace_eq _ x)
  rw [C.componentWeight_eq, C.twist_in_coordinates]

theorem namedFactor_eq (m : Option A) :
    C.namedFactor ρ m = MarkedLink.namedWeight C.presentation.system ρ m := by
  cases m with
  | none => rfl
  | some a => exact congrArg₂ (· / ·) (C.dim_in_coordinates _) C.total_in_coordinates

theorem strandFactor_eq (m : Option A) :
    C.strandFactor ρ m = MarkedLink.testWeight C.presentation.system ρ m := by
  cases m with
  | none => rfl
  | some a => exact congrArg (· ^ 2) (congrArg₂ (· / ·) C.total_in_coordinates
      (C.dim_in_coordinates (ρ a)))

theorem observation_eq : C.observation L ρ = L.observe C.presentation.system ρ := by
  unfold observation MarkedLink.observe MarkedLink.cycleFactor MarkedLink.strandFactor
  simp only [C.linkValue_eq, C.namedFactor_eq, C.strandFactor_eq]

theorem jointMoment_eq [Fintype A] (l : List (MarkedLink A)) :
    C.jointMoment l =
      ∑ σ : A → C.presentation.system.Label, (C.presentation.system.weight σ : ℂ) *
        (l.map (fun P => P.observe C.presentation.system σ)).prod := by
  unfold jointMoment
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [C.observation_eq]
  refine congrArg (· * _) ?_
  simp only [Data.weight, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_mul]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [C.dim_in_coordinates, C.total_in_coordinates, sq, mul_div_right_comm]
  rfl

end UMTC.UnitaryModularCategory
