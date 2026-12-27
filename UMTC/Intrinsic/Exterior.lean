module

public import UMTC.Intrinsic.Separation
public import UMTC.Intrinsic.Coupons
public import UMTC.Intrinsic.Braid
public import UMTC.Intrinsic.Meridian
public import UMTC.Intrinsic.Weights

/-!
# Surgery in the given ribbon category

The inputs are endomorphisms on the cables at the meridian balls.
The exterior evaluates these inputs multilinearly. On a tuple of separated
coupons, gluing leaves a product of evaluations in disjoint balls.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace UMTC

/-- The colored exterior of the chosen meridian balls, before any Kirby sums. -/
structure Exterior (C : PresentedCategory) where
  form : ∀ (L : BandLink) (ρ : L.Var → C.system.Label),
    MultilinearMap (RingHom.id ℂ) (C.slots L ρ) ℂ
  separate : ∀ L ρ (u : L.Decorations C.system ρ),
    form L ρ (fun k => C.insert ρ (L.cable k) (u k)) = C.separated L ρ u

namespace Exterior

variable {C : PresentedCategory} (E : Exterior C)

/-- Gluing a double braiding closed on its simple strand into every ball. -/
def colored (L : BandLink) (ρ : L.Var → C.system.Label) (s : L.Port → C.system.Label) : ℂ :=
  E.form L ρ (fun k => C.meridian (C.bases.T ((L.cable k).obj C.system ρ)) (s k))

/-- The sum over all base colors and independently over all meridian colors. -/
def surgery (L : BandLink) : ℂ :=
  C.D⁻¹ * ∑ ρ : L.Var → C.system.Label, (∏ a, C.d (ρ a) / C.D) *
    ∑ s : L.Port → C.system.Label, (∏ k, C.d (s k) / C.D) * E.colored L ρ s

/-- The oriented Reshetikhin–Turaev surgery formula with its signature correction. -/
def partition (σ : SurgerySignature) (P : Surgery) : ℂ :=
  (C.anomaly ^ σ.value P)⁻¹ * match P with
    | .braid b => C.surgeryBraid b
    | .bands L => E.surgery L

end Exterior

end UMTC
