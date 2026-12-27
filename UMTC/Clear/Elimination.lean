module

public import UMTC.Clear.Components
public import UMTC.Clear.Monodromy

/-!
# Eliminating local Kirby meridians

Opening a meridian adds one strand fixed by the permutation. Its cycle
carries a fresh color, independent of the other components. Summing over
this color takes the weighted partial trace and recovers the original
local operator. Repetition gives a braid with ordinary crossings only.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Circuit UMTC.Model

namespace UMTC.Clear

variable {A : Type} {X Y : Circuit.Tree A}

/-- The double braiding on the fresh strand opens an individual meridian. -/
theorem meridian_step (X : Circuit.Tree A) (a : A) :
    Step (.meridian X) (.seq (.over X (.leaf a)) (.over (.leaf a) X)) := by
  constructor
  · rfl
  · ext (i | i) <;> rfl
  · intro C
    exact close_double (X.full C)

/-- Open one meridian at an arbitrary position in the expression. -/
theorem open_or_pure (a : A) (f : Gate X Y) :
    f.Pure ∨ ∃ u : Gate (X.pair (.leaf a)) (Y.pair (.leaf a)), Step f u := by
  induction f with
  | seq f g ihf ihg =>
    rcases ihf with hf | ⟨u, hu⟩
    · rcases ihg with hg | ⟨v, hv⟩
      · exact .inl ⟨hf, hg⟩
      · exact .inr ⟨_, hv.pre f⟩
    · exact .inr ⟨_, hu.post g⟩
  | par f g ihf ihg =>
    rcases ihf with hf | ⟨u, hu⟩
    · rcases ihg with hg | ⟨v, hv⟩
      · exact .inl ⟨hf, hg⟩
      · exact .inr ⟨_, hv.right f⟩
    · exact .inr ⟨_, hu.left g⟩
  | meridian X => exact .inr ⟨_, meridian_step X a⟩
  | _ => exact .inl trivial

/-- Nest the trace on the new cycle inside closure of the original strands. -/
theorem qtrace_close {C : UMTC.Category} {V : Obj C} (p : V ⟶ V)
    (f : V ⊗ generator C ⟶ V ⊗ generator C) :
    qtrace (p ≫ close f) =
      ∑ s : C.Label, C.d s / C.D *
        qtrace ((p ⊗ₘ central (generator C) (fun k => Tensor.delta k s)) ≫ f) := by
  let T := fun s : C.Label => partialTrace V (generator C)
    (V ◁ central (generator C) (fun k => Tensor.delta k s) ≫ f)
  change qtrace (p ≫ ∑ s : C.Label, (C.d s / C.D) • T s) = _
  have lin : qtrace (p ≫ ∑ s : C.Label, (C.d s / C.D) • T s) =
      ∑ s : C.Label, C.d s / C.D * qtrace (p ≫ T s) := by
    simp only [Preadditive.comp_sum, Linear.comp_smul, qtrace, entry_sum, entry_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [lin]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [tensorHom_def, CategoryTheory.Category.assoc, qtrace_partialTrace_comp]

/-- A single opening preserves the entire uncolored Kirby sum. -/
theorem Step.raw {a : A} {f : Gate X X} {u : Gate (X.pair (.leaf a)) (X.pair (.leaf a))}
    (h : Step f u) (C : UMTC.Category) : u.raw C = f.raw C := by
  rw [raw_extra C f a u h.perm, Gate.raw]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  exact (qtrace_close (X.color C (x ∘ f.cycle)) (u.eval (fun _ => generator C))).symm.trans
    (congrArg (fun g => qtrace (X.color C (x ∘ f.cycle) ≫ g)) (h.value C))

end UMTC.Clear

namespace UMTC.Circuit.Gate

/-- Opening every meridian adds precisely one component for each of them.
The equivalences of ports and cycles identify every original component. -/
theorem clear_with_cycles {A : Type} [Nonempty A] {X : Tree A} (t : Gate X X) :
    ∃ (Y : Tree A) (u : Gate Y Y), u.Pure ∧ Nonempty (Clear.Added t u) ∧
      ∀ C, u.raw C = t.raw C := by
  obtain ⟨a⟩ := ‹Nonempty A›
  induction htcount : Clear.count t using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    rcases Clear.open_or_pure a t with ht | ⟨v, hv⟩
    · exact ⟨X, t, ht, ⟨Clear.Added.same ht⟩, fun _ => rfl⟩
    · have hlt : Clear.count v < n := by have := hv.drop; omega
      obtain ⟨Y, u, hu, ⟨E⟩, h⟩ := ih _ hlt v rfl
      exact ⟨Y, u, hu, ⟨E.next hv⟩, fun C => (h C).trans (hv.raw C)⟩

/-- Any closed expression with local meridians has the same Kirby sum as
one braid expression involving only structural maps and crossings.
The braid is chosen independently of the modular category. -/
theorem clear {A : Type} [Nonempty A] {X : Tree A} (t : Gate X X) :
    ∃ (Y : Tree A) (u : Gate Y Y), u.Pure ∧ ∀ C, u.raw C = t.raw C := by
  obtain ⟨Y, u, hu, _, h⟩ := t.clear_with_cycles
  exact ⟨Y, u, hu, h⟩

end UMTC.Circuit.Gate
