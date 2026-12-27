module

public import UMTC.Circuit.Raw
public import UMTC.Compiler.Pure
public import UMTC.Clear.Closure

/-!
# Opening a single Kirby meridian

A fresh strand starts and ends at the far right. A replacement for a gate
is required to close to the original gate, to fix this extra port, and to
reduce the number of local meridians by one.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Circuit UMTC.Model

namespace UMTC.Clear

variable {A : Type} {X Y Z W : Circuit.Tree A} {a : A}

/-- Number of local meridians in the expression. -/
def count : {X Y : Circuit.Tree A} → Gate X Y → ℕ
  | _, _, .par f g => count f + count g
  | _, _, .seq f g => count f + count g
  | _, _, .meridian _ => 1
  | _, _, _ => 0

/-- One local meridian is now an external strand. -/
structure Step (f : Gate X Y) (u : Gate (X.pair (.leaf a)) (Y.pair (.leaf a))) : Prop where
  drop : count u + 1 = count f
  perm : u.perm = Equiv.sumCongr f.perm (Equiv.refl Unit)
  value : ∀ C : UMTC.Category, close (u.eval (fun _ => generator C)) =
    f.eval (fun _ => generator C)

/-- Add a spectator on the left of the replacement. -/
def parRight (f : Gate X Y) (u : Gate (Z.pair (.leaf a)) (W.pair (.leaf a))) :
    Gate ((X.pair Z).pair (.leaf a)) ((Y.pair W).pair (.leaf a)) :=
  .seq (.assoc X Z (.leaf a)) (.seq (.par f u) (.unassoc Y W (.leaf a)))

/-- Swap the two original bundles before and after opening the left gate. -/
def parLeft (u : Gate (X.pair (.leaf a)) (Y.pair (.leaf a))) (g : Gate Z W) :
    Gate ((X.pair Z).pair (.leaf a)) ((Y.pair W).pair (.leaf a)) :=
  .seq (.par (.over X Z) (.id (.leaf a)))
    (.seq (parRight g u) (.par (.under W Y) (.id (.leaf a))))

namespace Step

variable {f : Gate X Y} {u : Gate (X.pair (.leaf a)) (Y.pair (.leaf a))}
    (h : Step f u)

include h

theorem post (g : Gate Y Z) :
    Step (.seq f g) (.seq u (.par g (.id (.leaf a)))) := by
  constructor
  · simp only [count]; have := h.drop; omega
  · rw [Gate.perm, h.perm]
    ext (i | i) <;> rfl
  · intro C
    simp only [Gate.eval, tensorHom_id]
    erw [close_post, h.value]

theorem pre (g : Gate Z X) :
    Step (.seq g f) (.seq (.par g (.id (.leaf a))) u) := by
  constructor
  · simp only [count]; have := h.drop; omega
  · rw [Gate.perm, h.perm]
    ext (i | i) <;> rfl
  · intro C
    simp only [Gate.eval, tensorHom_id]
    erw [close_pre, h.value]

theorem right (g : Gate Z W) : Step (.par g f) (parRight g u) := by
  constructor
  · simp only [parRight, count]; have := h.drop; omega
  · simp only [parRight, Gate.perm, h.perm]
    ext ((i | i) | i) <;> rfl
  · intro C
    simp only [parRight, Gate.eval]
    erw [close_par, h.value]

theorem left (g : Gate Z W) : Step (.par f g) (parLeft u g) := by
  have hr := h.right g
  constructor
  · simp only [parLeft, parRight, count]; have := h.drop; omega
  · unfold parLeft
    simp only [Gate.perm, hr.perm]
    ext ((i | i) | i) <;> rfl
  · intro C
    unfold parLeft
    simp only [Gate.eval]
    erw [close_pre, close_post, hr.value, Gate.eval,
      ← CategoryTheory.Category.assoc, ← BraidedCategory.braiding_naturality,
      CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.comp_id]

end Step

end UMTC.Clear
