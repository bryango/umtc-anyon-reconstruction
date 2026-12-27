module

public import UMTC.Slide.Exchange
public import UMTC.Slide.ComponentsLift
import UMTC.Slide.ComponentsSwap

/-!
# Component names after a handle slide

Before the crossing, the sliding component and the added parallel have
different original names. The crossing joins these two cycles. All other
components retain their names and their connectivity.
-/

public section

open UMTC.Circuit
open UMTC.Wiring (flat)

namespace UMTC.Slide

variable {A : Type} (a : A) {X : Circuit.Tree (Option A)}

private abbrev start (X : Circuit.Tree (Option A)) :
    (flat (replacement a) (boundary a X)).Port :=
  .inl (.inl ())

private abbrev parallel (X : Circuit.Tree (Option A)) :
    (flat (replacement a) (boundary a X)).Port :=
  .inl (.inr (.inl ()))

private theorem exchange_other (p : (flat (replacement a) (boundary a X)).Port)
    (hx : p ≠ start a X) (hy : p ≠ parallel a X) : (exchange a X).perm p = p := by
  rcases p with ((p | (p | p)) | p)
  · exact (hx rfl).elim
  · exact (hy rfl).elim
  · rfl
  · rfl

private theorem exchange_merges (g : Gate (boundary a X) (boundary a X)) :
    Equiv.Perm.SameCycle (slid a g).perm (start a X) (parallel a X) ∧
      ∀ p q, Equiv.Perm.SameCycle (cable (replacement a) g).perm p q →
        Equiv.Perm.SameCycle (slid a g).perm p q := by
  apply merge_cycles
  · intro h
    exact Option.some_ne_none a (original_constant a g _ _ h)
  · intro p hp
    change (exchange a X).perm ((cable (replacement a) g).perm p) = _
    rw [hp]
    rfl
  · intro p hp
    change (exchange a X).perm ((cable (replacement a) g).perm p) = _
    rw [hp]
    rfl
  · exact fun _ hx hy => exchange_other a _ hx hy

/-- A bijective labeling of the components persists through the handle slide. -/
theorem slid_names (g : Gate (boundary a X) (boundary a X)) (h : Names g) :
    Names (slid a g) := by
  obtain ⟨merge,keep⟩ := exchange_merges a g
  refine ⟨replacement_surjective a h.1, ?_⟩
  intro p q he
  have connect := fun u v ho hn => keep u v (same_cable a g h u v ho hn)
  rcases original_alternative a p with hp | ⟨hp,hp'⟩ <;>
    rcases original_alternative a q with hq | ⟨hq,hq'⟩
  · exact connect p q (hp.trans (he.trans hq.symm)) he
  · have hn := he.trans hq'
    exact (connect p (start a X) (hp.trans hn) hn).trans
      (merge.trans (connect q (parallel a X) hq hq').symm)
  · have hn := he.symm.trans hp'
    exact (connect p (parallel a X) hp hp').trans
      (merge.symm.trans (connect q (start a X) (hq.trans hn) hn).symm)
  · exact connect p q (hp.trans hq.symm) he

end UMTC.Slide
