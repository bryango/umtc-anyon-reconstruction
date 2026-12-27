module

public import UMTC.Slide.Boundary
public import UMTC.Slide.Names
public import UMTC.Wiring.Flat
public import UMTC.Compiler.Pure

/-!
# A handle slide on parenthesized braids

Double every strand of the component named by `none`. One positive
crossing at the band joins the new parallel to the component named
by `some a`. The port `sliding a X` records where to compensate for
the framing of that crossing.
-/

@[expose] public section

noncomputable section

open UMTC.Circuit
open UMTC.Wiring (flat)

namespace UMTC.Slide

variable {A B : Type} {X Y : Circuit.Tree A} (τ : A → Circuit.Tree B)

/-- Replace each strand by its cable along the whole braid. -/
def cable : {X Y : Circuit.Tree A} → Gate X Y → Gate (flat τ X) (flat τ Y)
  | _, _, .id X => .id (flat τ X)
  | _, _, .seq f g => .seq (cable f) (cable g)
  | _, _, .par f g => .par (cable f) (cable g)
  | _, _, .assoc X Y Z => .assoc (flat τ X) (flat τ Y) (flat τ Z)
  | _, _, .unassoc X Y Z => .unassoc (flat τ X) (flat τ Y) (flat τ Z)
  | _, _, .left X => .left (flat τ X)
  | _, _, .unleft X => .unleft (flat τ X)
  | _, _, .right X => .right (flat τ X)
  | _, _, .unright X => .unright (flat τ X)
  | _, _, .over X Y => .over (flat τ X) (flat τ Y)
  | _, _, .under X Y => .under (flat τ X) (flat τ Y)
  | _, _, .meridian X => .meridian (flat τ X)

theorem cable_pure {f : Gate X Y} (h : f.Pure) : (cable τ f).Pure := by
  induction f with
  | seq f g ih jh | par f g ih jh => exact ⟨ih h.1, jh h.2⟩
  | _ => exact h

/-- Add one marked parallel strand to the Kirby component. -/
def replacement (a : A) : Option A → Circuit.Tree (Option A)
  | none => .pair (.leaf (.some a)) (.leaf none)
  | some b => .leaf (.some b)

/-- Exchange the first strand with the new parallel. -/
def exchange (a : A) (X : Circuit.Tree (Option A)) :
    Gate (flat (replacement a) (boundary a X)) (flat (replacement a) (boundary a X)) :=
  let V : Circuit.Tree (Option A) := .leaf (.some a)
  let B : Circuit.Tree (Option A) := .leaf none
  .par (.seq (.unassoc V V B) (.seq (.par (.over V V) (.id B)) (.assoc V V B)))
    (.id (flat (replacement a) X))

/-- Add a parallel to every strand of the distinguished component, then exchange. -/
def slid (a : A) {X : Circuit.Tree (Option A)} (g : Gate (boundary a X) (boundary a X)) :
    Gate (flat (replacement a) (boundary a X)) (flat (replacement a) (boundary a X)) :=
  (cable (replacement a) g).seq (exchange a X)

theorem exchange_pure (a : A) (X : Circuit.Tree (Option A)) : (exchange a X).Pure :=
  ⟨⟨trivial, ⟨⟨trivial,trivial⟩,trivial⟩⟩,trivial⟩

theorem slid_pure (a : A) {X : Circuit.Tree (Option A)} {g : Gate (boundary a X) (boundary a X)}
    (h : g.Pure) : (slid a g).Pure :=
  ⟨cable_pure _ h, exchange_pure a X⟩

/-- The sliding strand at the band, after cabling. -/
def sliding (a : A) (X : Circuit.Tree (Option A)) :
    (flat (replacement a) (boundary a X)).Port :=
  .inl (.inl ())

end UMTC.Slide
