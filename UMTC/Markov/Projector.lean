module

public import UMTC.Markov.Spin
public import UMTC.Model.Linear
import UMTC.Markov.Signed
import UMTC.Probe.Trace

/-!
# Stabilization with a fixed strand color

Both strands at the stabilization crossing have the same color. Slide the
new projector through the crossing and around the closure. It meets the old
one, and their product is a single projector. After taking the partial
trace the signed twist acts on this projector by a scalar.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC.Markov

variable {C : UMTC.Category}

private theorem slide (X Y : Obj C) (P : Y ⟶ Y) (neg : Bool) :
    (X ⊗ Y) ◁ P ≫ (α_ X Y Y).hom ≫
        X ◁ (if neg then (β_ Y Y).inv else (β_ Y Y).hom) ≫ (α_ X Y Y).inv =
      ((α_ X Y Y).hom ≫ X ◁ (if neg then (β_ Y Y).inv else (β_ Y Y).hom) ≫
        (α_ X Y Y).inv) ≫ (X ◁ P) ▷ Y := by
  have h : Y ◁ P ≫ (if neg then (β_ Y Y).inv else (β_ Y Y).hom) =
      (if neg then (β_ Y Y).inv else (β_ Y Y).hom) ≫ P ▷ Y := by
    cases neg
    · exact braiding_naturality_right Y P
    · exact braiding_inv_naturality_right Y P
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc]

private theorem projected (X Y : Obj C) (P : Y ⟶ Y) (neg : Bool)
    (f : X ⊗ Y ⟶ X ⊗ Y) (hf : X ◁ P ≫ f = f) (z : ℂ)
    (ht : X ◁ (if neg then dagger (twistMap Y) else twistMap Y) ≫ f = z • f) :
    qtrace ((f ⊗ₘ P) ≫ (α_ X Y Y).hom ≫
      X ◁ (if neg then (β_ Y Y).inv else (β_ Y Y).hom) ≫ (α_ X Y Y).inv) = z * qtrace f := by
  rw [tensorHom_def, CategoryTheory.Category.assoc, slide, ← CategoryTheory.Category.assoc,
    qtrace_cyclic, ← CategoryTheory.Category.assoc, ← comp_whiskerRight, hf,
    spin_general, qtrace_cyclic, ht, qtrace_smul]

private theorem projection_sq (a : C.Label) :
    let P := central (generator C) (fun i => Tensor.delta i a)
    P ≫ P = P := by
  dsimp only
  apply hom_ext
  intro i j
  simp only [entry_comp, entry_central, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  split <;> simp [Tensor.delta, mul_ite]

private theorem projection_twist (a : C.Label) (neg : Bool) :
    let P := central (generator C) (fun i => Tensor.delta i a)
    (if neg then dagger (twistMap (generator C)) else twistMap (generator C)) ≫ P =
      C.twist a ^ sign neg • P := by
  dsimp only
  apply hom_ext
  intro i j
  simp only [entry_comp, entry_smul, entry_central, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Tensor.delta]
  by_cases he : i = j
  · subst j
    by_cases ha : i = a
    · cases neg
      · simp [sign, ha]
      · have hi : (C.twist a)⁻¹ = star (C.twist a) :=
          inv_eq_of_mul_eq_one_right (C.coherent.ribbon.twist_unitary a)
        simp [sign, ha, hi]
    · simp [ha]
  · cases neg <;> simp [he, Ne.symm he]

/-- Close the extra strand of a fixed color and read its signed twist. -/
theorem projected_spin (X : Obj C) (a : C.Label) (neg : Bool) (R : X ⟶ X)
    (g : X ⊗ generator C ⟶ X ⊗ generator C) :
    let P := central (generator C) (fun i => Tensor.delta i a)
    qtrace (((R ⊗ₘ P) ⊗ₘ P) ≫ g ▷ generator C ≫ signedBraid X neg) =
      C.twist a ^ sign neg * qtrace ((R ⊗ₘ P) ≫ g) := by
  dsimp only
  erw [← CategoryTheory.Category.assoc, tensorHom_comp_whiskerRight, signed_eq]
  apply projected
  · rw [whiskerLeft_comp_tensorHom_assoc, projection_sq]
  · rw [whiskerLeft_comp_tensorHom_assoc, projection_twist, tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, tensorHom_def,
      Linear.smul_comp]

end UMTC.Markov
