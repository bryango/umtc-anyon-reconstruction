module

public import UMTC.Ambient.Frame
public import UMTC.Ambient.Composition
public import UMTC.Ambient.Inverse
public import UMTC.Ambient.Associativity
public import UMTC.Ambient.Unit
public import UMTC.Ambient.Braiding
public import UMTC.Ambient.Naturality

/-!
# The realization functor is a unitary ribbon equivalence

The four diagrams on the chosen simple objects extend by additivity.
The comparison morphisms on sums give the strong tensor functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Ambient.Frame

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [MonoidalCategory A] [DaggerCategory A]
  [MonoidalPreadditive A] [MonoidalLinear ℂ A] [DaggerMonoidalCategory A]
  [BraidedCategory A] [BalancedCategory A] (R : Frame C A)

def iso {X Y : A} {f : X ⟶ Y} (hf : IsUnitary f) : X ≅ Y where
  hom := f
  inv := dagger f
  hom_inv_id := ((isUnitary_iff f).mp hf).1
  inv_hom_id := ((isUnitary_iff f).mp hf).2

def comparison (h : R.Laws) : R.F.CoreMonoidal where
  εIso := iso R.ε_unitary
  μIso X Y := iso (R.J_unitary X Y)
  μIso_hom_natural_left f Y := by
    have hn := R.J_natural f (𝟙 Y)
    rw [R.F.map_id, tensorHom_id, tensorHom_id] at hn
    exact hn
  μIso_hom_natural_right X g := by
    have hn := R.J_natural (𝟙 X) g
    rw [R.F.map_id, id_tensorHom, id_tensorHom] at hn
    exact hn
  associativity := R.J_assoc h
  left_unitality X := (R.J_left h X).symm
  right_unitality X := (R.J_right h X).symm

/-- Realize the entire ribbon category in the specified orthonormal coordinates. -/
def equivalence (h : R.Laws) : UMTC.Ambient.RibbonEquivalence (Obj C) A := by
  let _ : R.F.Braided := { toMonoidal := (R.comparison h).toMonoidal, braided := R.J_braid h }
  let _ : R.F.IsUnitaryMonoidal :=
    { isUnitary_ε := R.ε_unitary
      isUnitary_μ := R.J_unitary }
  exact { F := R.F, twist := R.map_twist h }

theorem reverse (h : R.Laws) : Nonempty (UMTC.Ambient.RibbonEquivalence A (Obj C)) :=
  (R.equivalence h).reverse R.onto

end UMTC.Ambient.Frame
