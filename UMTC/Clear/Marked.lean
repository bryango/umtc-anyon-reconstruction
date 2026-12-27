module

public import UMTC.Clear.Elimination
public import UMTC.Circuit.Marked
import UMTC.Circuit.Naturality
import UMTC.Circuit.Cycles
import UMTC.Tensor.Unitary

/-!
# Opening meridians while retaining the named colors

Each original cycle keeps its marking. The new strand of an opened meridian
has an independent Kirby color. Closing that strand gives precisely the same
operator on the old strands for every assignment of the marked colors.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Model
open scoped Classical

namespace UMTC.Clear.Step

open UMTC.Circuit

variable {A : Type} {X : Circuit.Tree A} {a : A} {f : Gate X X}
  {u : Gate (X.pair (.leaf a)) (X.pair (.leaf a))}

/-- Transfer every old marking and leave the new meridian unmarked. -/
def extendMark (h : Step f u) (mark : f.Cycle → Option A) (c : u.Cycle) : Option A :=
  Sum.elim mark (fun _ => none) (extraCycle f.perm u.perm h.perm c)

/-- The color of the new meridian varies independently of all the old colors. -/
theorem marked (h : Step f u) (C : UMTC.Category) (mark : f.Cycle → Option A)
    (ρ : A → C.Label) : u.marked C (h.extendMark mark) ρ = f.marked C mark ρ := by
  let e : u.Cycle ≃ f.Cycle ⊕ Unit := extraCycle f.perm u.perm h.perm
  let E : ((f.Cycle → C.Label) × C.Label) ≃ (u.Cycle → C.Label) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique Unit C.Label).symm).trans
      ((Equiv.sumArrowEquivProdArrow f.Cycle Unit C.Label).symm.trans
        (Equiv.arrowCongr e.symm (Equiv.refl C.Label)))
  rw [Gate.marked, Gate.marked, ← E.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  erw [← h.value C, qtrace_close, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hw : (∏ c : u.Cycle, markWeight C ρ (h.extendMark mark c) (E (y,s) c)) =
      (∏ c, markWeight C ρ (mark c) (y c)) * (C.d s / C.D) := by
    change (∏ c : u.Cycle, markWeight C ρ (Sum.elim mark (fun _ => none) (e c))
      (Sum.elim y (fun _ : Unit => s) (e c))) = _
    rw [← e.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    simp only [e.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
    rfl
  have hx : E (y,s) ∘ u.cycle =
      (Sum.elim (y ∘ f.cycle) (fun _ : Unit => s) : X.Port ⊕ Unit → C.Label) := by
    funext i
    cases i <;> rfl
  rw [hw, hx, mul_assoc]
  rfl

end UMTC.Clear.Step

namespace UMTC.Circuit.Gate

variable {A : Type} {X : Tree A}

/-- Mark each cycle by the common name of its strands. -/
def named (g : Gate X X) : g.Cycle → Option A := fun c => some (X.name c.out)

theorem marked_named (g : Gate X X) (C : UMTC.Category) (ρ : A → C.Label) :
    g.marked C g.named ρ = qtrace (g.eval (fun a => simple C (ρ a))) := by
  let y : g.Cycle → C.Label := fun c => ρ (X.name c.out)
  have hweight (x : g.Cycle → C.Label) :
      (∏ c, markWeight C ρ (g.named c) (x c)) = Tensor.delta x y :=
    Tensor.prod_delta x y
  have hcolor : y ∘ g.cycle = ρ ∘ X.name := by
    funext i
    exact congrArg ρ (cycleOut g.perm X.name g.name_perm i)
  rw [marked]
  simp only [hweight, Tensor.delta, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hcolor]
  exact g.qtrace_color C ρ

/-- Open all meridians while keeping arbitrary original markings. -/
theorem clear_marks [Nonempty A] (g : Gate X X) (m : g.Cycle → Option A) :
    ∃ (Y : Tree A) (u : Gate Y Y) (mark : u.Cycle → Option A), u.Pure ∧
      ∀ (C : UMTC.Category) (ρ : A → C.Label), u.marked C mark ρ = g.marked C m ρ := by
  obtain ⟨a⟩ := ‹Nonempty A›
  induction hc : Clear.count g using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    rcases Clear.open_or_pure a g with hg | ⟨v, hv⟩
    · exact ⟨X, g, m, hg, fun _ _ => rfl⟩
    · have hlt : Clear.count v < n := by have := hv.drop; omega
      obtain ⟨Y, u, mark, hu, h⟩ := ih _ hlt v (hv.extendMark m) rfl
      exact ⟨Y, u, mark, hu, fun C ρ => (h C ρ).trans (hv.marked C m ρ)⟩

/-- A marked ordinary braid realizes the original trace for every assignment. -/
theorem clear_marked [Nonempty A] (g : Gate X X) :
    ∃ (Y : Tree A) (u : Gate Y Y) (mark : u.Cycle → Option A), u.Pure ∧
      ∀ (C : UMTC.Category) (ρ : A → C.Label),
        u.marked C mark ρ = qtrace (g.eval (fun a => simple C (ρ a))) := by
  obtain ⟨Y, u, mark, hu, h⟩ := g.clear_marks g.named
  exact ⟨Y, u, mark, hu, fun C ρ => (h C ρ).trans (g.marked_named C ρ)⟩

end UMTC.Circuit.Gate
