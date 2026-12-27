module

public import UMTC.Slide.Family
public import UMTC.Slide.Cycle
public import UMTC.Slide.Exchange

/-!
# The Kirby handle slide on braid diagrams

A component with any number of strands is distinguished by the name
`none`. Its color is summed with normalized Kirby weights. On all strands
of that component we cable a parallel copy of the strand at the band.
A single crossing joins the parallel to the original strand.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model UMTC.Circuit

namespace UMTC.Slide

variable {A : Type} {C : UMTC.Category}

/-- Close all strands, leaving an endomorphism slot on the first two. -/
def slot {V W : Obj C} (g : V ⊗ W ⟶ V ⊗ W) : (V ⟶ V) →ₗ[ℂ] ℂ where
  toFun f := evaluate g (f ▷ W)
  map_add' f h := by rw [MonoidalPreadditive.add_whiskerRight, map_add]
  map_smul' z f := by rw [MonoidalLinear.smul_whiskerRight, map_smul]; rfl

theorem slot_id {V W : Obj C} (g : V ⊗ W ⟶ V ⊗ W) : slot g (𝟙 _) = qtrace g := by
  change qtrace (g ≫ (𝟙 V) ▷ W) = _
  rw [id_whiskerRight, CategoryTheory.Category.comp_id]

variable (a : A) {X : Circuit.Tree (Option A)} (g : Gate (boundary a X) (boundary a X))

/-- All occurrences of the unmarked name belong to the cable at the band. -/
def OneCable : Prop :=
  ∀ p, (boundary a X).name p = none → Equiv.Perm.SameCycle g.perm (second a X) p

private theorem expand (h : OneCable a g) (ρ : A → C.Label) (i : C.Label) :
    let S := simple C ∘ ρ
    let V := simple C (ρ a)
    qtrace ((slid a g).eval (color S (simple C i))) =
      ∑ j, ∑ k, slot (V := V ⊗ simple C j) (W := X.obj (color S (simple C j)))
        (g.eval (color S (simple C j))) (compressed C (ρ a) i j k) := by
  intro S V
  rw [slid_eval]
  let B := V ⊗ simple C i
  let W := X.obj (color S B)
  let Q := cross V (simple C i)
  refine (trace_resolve (ρ a) i W (g.eval (color S B) ≫ Q ▷ W)).trans ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact change_cable S a g (splitMap C (ρ a) i j k) (split_partial C (ρ a) i j k) Q h

/-- The raw closure of the cabled diagram acquires precisely one twist. -/
theorem crossing_rule (h : OneCable a g) (ρ : A → C.Label) :
    (∑ i, C.d i / C.D * qtrace ((slid a g).eval (color (simple C ∘ ρ) (simple C i)))) =
    C.twist (ρ a) * ∑ j, C.d j / C.D * qtrace (g.eval (color (simple C ∘ ρ) (simple C j))) := by
  let S := simple C ∘ ρ
  let L := fun j => slot (V := S a ⊗ simple C j) (W := X.obj (color S (simple C j)))
    (g.eval (color S (simple C j)))
  have hw := weighted (ρ a) _ L (expand a g h ρ)
  refine hw.trans (congrArg (C.twist (ρ a) * ·) (Finset.sum_congr rfl fun j _ => ?_))
  exact congrArg (C.d j / C.D * ·) (slot_id (V := S a ⊗ simple C j)
    (W := X.obj (color S (simple C j))) _)

/-- The parallel Kirby handle slide, with the extra twist compensated. -/
theorem diagram_slide (h : OneCable a g) (ρ : A → C.Label) :
    (∑ j, C.d j / C.D * qtrace (g.eval (color (simple C ∘ ρ) (simple C j)))) =
    C.twist (ρ a) ^ (-1 : ℤ) *
      ∑ i, C.d i / C.D * qtrace ((slid a g).eval (color (simple C ∘ ρ) (simple C i))) :=
  compensate _ (crossing_rule a g h ρ)

end UMTC.Slide
