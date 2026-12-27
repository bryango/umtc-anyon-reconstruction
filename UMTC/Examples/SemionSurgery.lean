module

public import UMTC.Examples.Semion
public import UMTC.Foundation.ModelStandard
public import UMTC.RT.Statement
public import UMTC.RT.Realization
import UMTC.Braid.Examples
import UMTC.Calculus.Elementary
import UMTC.Calculus.RibbonTraceDual

/-!
# The intrinsic semion invariant of positive four-surgery

The single-strand closure is the identity on the strand tensored with
the unit. Its ribbon trace gives the simple dimension. The fourth twist
is trivial, leaving the inverse anomaly in the oriented invariant.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Classical

namespace UMTC

namespace UnitaryModularCategory

variable (C : UMTC.Category)

private theorem model_unknot_trace (x : Crossing.Cycle (n := 1) [] → C.Label) :
    (model C).coloredTrace [] x = C.braidTrace [] (x ∘ Crossing.cycle []) := by
  let a := x (Crossing.cycle [] 0)
  have he : x ∘ Crossing.cycle [] = fun _ : Fin 1 => a :=
    funext fun i => congrArg (x ∘ Crossing.cycle []) (Subsingleton.elim i 0)
  rw [he, C.braidTrace_unknot C.coherent.modular]
  change (model C).qtrace (𝟙 (Model.tensor (Model.unitObj C) (Model.simple C a))) = _
  rw [model_qtrace, Model.qtrace_tensor_id, Model.qtrace_id_simple, Model.qtrace_id_simple,
    C.coherent.modular.unit_dim, one_mul]

/-- For an unknot, the intrinsic formula agrees with the fusion-coordinate sum. -/
theorem model_braidRT_unknot (p : ℕ) :
    (model C).braidRT (.unknot p) = C.partition (.braid (.unknot p)) := by
  let b := FramedBraid.unknot p
  change ((model C).anomaly ^ b.linkingSignature)⁻¹ * (model C).coloredSurgery b =
    (C.anomaly ^ b.signature)⁻¹ * C.braidSum b
  rw [model_anomaly, ← show b.signature = b.linkingSignature from b.signature_linkingMatrix,
    coloredSurgery, model_D, Data.braidSum]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_))
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_) (model_unknot_trace C x)
  rw [model_twist]
  rfl

end UnitaryModularCategory

namespace Examples

open UnitaryModularCategory

/-- The signature of the positive four-framed unknot detects the semion phase. -/
theorem semion_braid_lens_four :
    (model semion).braidRT (.unknot 4) = ((1 + Complex.I) / (Real.sqrt 2 : ℂ))⁻¹ :=
  (model_braidRT_unknot semion 4).trans semion_lens_four

theorem semion_braid_lens_four_ne_one :
    (model semion).braidRT (.unknot 4) ≠ 1 := by
  rw [semion_braid_lens_four, ← semion_anomaly, ne_eq, inv_eq_one]
  exact semion_anomaly_ne_one

/-- Every oriented smoothing of this Dehn filling gives the same value. -/
theorem semion_surgery_lens_four {Z : OrientedThreeManifold.{0} → ℂ}
    (h : RTFormula (model semion) Z) (s : (FramedBraid.unknot 4).Smoothing) :
    Z ((FramedBraid.unknot 4).surgeryClass s) = ((1 + Complex.I) / (Real.sqrt 2 : ℂ))⁻¹ :=
  (h _ s).trans semion_braid_lens_four

theorem semion_surgery_lens_four_ne_one {Z : OrientedThreeManifold.{0} → ℂ}
    (h : RTFormula (model semion) Z) (s : (FramedBraid.unknot 4).Smoothing) :
    Z ((FramedBraid.unknot 4).surgeryClass s) ≠ 1 := by
  rw [h]
  exact semion_braid_lens_four_ne_one

/-- The explicit smoothing supplies a closed connected oriented witness. -/
theorem semion_closed_witness {Z : OrientedThreeManifold.{0} → ℂ}
    (h : RTFormula (model semion) Z) :
    ∃ M : ClosedThreeManifold.{0},
      Z M.toClass = ((1 + Complex.I) / (Real.sqrt 2 : ℂ))⁻¹ ∧ Z M.toClass ≠ 1 :=
  let s := (FramedBraid.unknot 4).surgery.smoothing
  ⟨s.manifold, semion_surgery_lens_four h s, semion_surgery_lens_four_ne_one h s⟩

end Examples

end UMTC
