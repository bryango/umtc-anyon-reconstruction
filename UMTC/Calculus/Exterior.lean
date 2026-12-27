module

public import UMTC.Calculus.Cable
public import UMTC.Calculus.PartialClosure
public import UMTC.Braid.Comb
public import UMTC.Surgery.Presentation

/-!
# The RT functional of a link exterior

Remove a little ball about each designated meridian and its cable.
Gluing in a coupon in each ball is multilinear in the coupons.
When the two ends of each connecting tube are filled separately,
the remaining closed diagrams are in disjoint balls.
The functional is otherwise unrestricted.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace UMTC

namespace BandLink

variable (L : BandLink)

abbrev BasePort := Fin (L.pieces.flatMap Piece.marks).length
abbrev Ball := Fin L.pieces.length

/-- One ball for each band neck and one for each local meridian. -/
abbrev Port := L.BasePort ⊕ (Σ j : L.Ball, (L.pieces.get j).Port)

def cable : L.Port → Cable L.Var
  | .inl i => .band ((L.pieces.flatMap Piece.marks).get i)
  | .inr ⟨j, i⟩ => (L.pieces.get j).cable i

variable (C : UMTC.Category) (ρ : L.Var → C.Label)

abbrev Slots := fun k : L.Port => (L.cable k).Op C ρ
abbrev Decorations := ∀ k : L.Port, (L.cable k).Decoration C ρ
abbrev Choices := ∀ k : L.Port, (L.cable k).Choice C

def insert (u : L.Decorations C ρ) : ∀ k, L.Slots C ρ k :=
  fun k => (L.cable k).insert C ρ (u k)

/-- Product of all closed graphs and all base circles after separation. -/
def separated (u : L.Decorations C ρ) : ℂ :=
  (∏ a, Model.qtrace (𝟙 (Model.simple C (ρ a)))) *
  ∏ j : L.Ball, (L.pieces.get j).separated C ρ (fun i => u (.inr ⟨j, i⟩))

end BandLink

/-- The colored tangle outside the meridian balls.
The sole gluing rule concerns disjoint diagrams with specified coupons. -/
structure LinkExterior (C : UMTC.Category) where
  form : ∀ (L : BandLink) (ρ : L.Var → C.Label), MultilinearMap (RingHom.id ℂ) (L.Slots C ρ) ℂ
  separate : ∀ L ρ u, form L ρ (L.insert C ρ u) = L.separated C ρ u

namespace LinkExterior

variable {C : UMTC.Category} (E : LinkExterior C)

/-- A zero-framed meridian is a closed double braiding. -/
def meridian (X : Model.Obj C) (s : C.Label) : X ⟶ X :=
  Model.partialTrace X (Model.simple C s)
    ((β_ X (Model.simple C s)).hom ≫ (β_ (Model.simple C s) X).hom)

/-- Fix all simple colors on the surgery components. -/
def colored (L : BandLink) (ρ : L.Var → C.Label) (s : L.Port → C.Label) : ℂ :=
  E.form L ρ (fun k => meridian ((L.cable k).obj C ρ) (s k))

/-- The normalized Kirby sum over the base components and the meridians. -/
def surgery (L : BandLink) : ℂ :=
  C.D⁻¹ * ∑ ρ : L.Var → C.Label, (∏ a, C.d (ρ a) / C.D) *
    ∑ s : L.Port → C.Label, (∏ k, C.d (s k) / C.D) * E.colored L ρ s

def raw : Surgery → ℂ
  | .braid b => Model.surgeryBraid C b
  | .bands L => E.surgery L

/-- Oriented partition function with the full color sum and signature correction. -/
def partition (σ : SurgerySignature) (P : Surgery) : ℂ :=
  (C.anomaly ^ σ.value P)⁻¹ * E.raw P

end LinkExterior

end UMTC
