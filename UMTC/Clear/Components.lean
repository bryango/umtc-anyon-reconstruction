module

public import UMTC.Clear.Step
public import UMTC.Clear.Cycles

/-!
# Strands and components after opening the meridians

The new permutation is the direct sum of the original permutation and
one fixed port for each local meridian. The corresponding identification
of cycles commutes with sending a port to its component.
-/

@[expose] public section

noncomputable section

open UMTC.Circuit

namespace UMTC.Clear

variable {A : Type} {X Y : Circuit.Tree A} {a : A}

theorem count_zero {f : Gate X Y} (h : f.Pure) : count f = 0 := by
  induction f with
  | seq f g ihf ihg | par f g ihf ihg =>
    rw [count, ihf h.1, ihg h.2]
  | meridian _ => exact False.elim h
  | _ => rfl

/-- The old components and the added circles, including their strand incidence. -/
structure Added (t : Gate X X) (u : Gate Y Y) where
  port : Y.Port ≃ X.Port ⊕ Fin (count t)
  cycle : u.Cycle ≃ t.Cycle ⊕ Fin (count t)
  perm : ∀ p, port (u.perm p) = Sum.map t.perm id (port p)
  component : ∀ p, cycle (u.cycle p) = Sum.map t.cycle id (port p)

namespace Added

variable {t : Gate X X} {v : Gate (X.pair (.leaf a)) (X.pair (.leaf a))}
  {u : Gate Y Y}

def same (h : t.Pure) : Added t t := by
  letI : IsEmpty (Fin (count t)) := (finCongr (count_zero h)).isEmpty
  exact
    { port := (Equiv.sumEmpty _ _).symm
      cycle := (Equiv.sumEmpty _ _).symm
      perm := fun _ => rfl
      component := fun _ => rfl }

def shift (h : Step t v) : Unit ⊕ Fin (count v) ≃ Fin (count t) :=
  (Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1)) (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr ((Nat.add_comm 1 _).trans h.drop)))

def more {I J : Type} (h : Step t v) (e : I ≃ J ⊕ Unit) :
    I ⊕ Fin (count v) ≃ J ⊕ Fin (count t) :=
  (Equiv.sumCongr e (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (shift h)))

def next (h : Step t v) (E : Added v u) : Added t u where
  port := E.port.trans (more h (Equiv.refl (X.Port ⊕ Unit)))
  cycle := E.cycle.trans (more h (extraCycle t.perm v.perm h.perm))
  perm p := by
    rw [Equiv.trans_apply, Equiv.trans_apply, E.perm]
    rcases E.port p with (i | i)
    · rw [Sum.map_inl, h.perm]
      change X.Port ⊕ Unit at i
      cases i <;> rfl
    · rfl
  component p := by
    rw [Equiv.trans_apply, Equiv.trans_apply, E.component]
    rcases E.port p with (i | i)
    · change X.Port ⊕ Unit at i
      cases i <;> rfl
    · rfl

end Added

end UMTC.Clear
