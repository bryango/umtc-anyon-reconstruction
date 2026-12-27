module

public import UMTC.Calculus.Projection
public import UMTC.Model.Linear
import UMTC.Calculus.Elementary
import UMTC.Calculus.Trace

/-!
# Two-strand vacuum probes

An upward pair of simple strands admits a vacuum channel precisely when
their labels are dual. Reversing the order exchanges the cup description
of its projector with the cap description.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Model

variable (C : UMTC.Category) (a b : C.Label)

/-- A Kirby meridian kills a pair of nondual simples. -/
theorem kirby_pair_zero (h : b ≠ C.duality.dual a) :
    kirbyMap (simple C a ⊗ simple C b) = 0 := by
  rw [kirbyMap_eq]
  apply hom_ext
  intro p q
  have hne : (simple C a ⊗ simple C b).grade p ≠ C.unit := by
    intro he
    have hp : 0 < C.mult (a,b,C.unit) :=
      Fintype.card_pos_iff.mpr ⟨p.i, Prod.ext p.left (Prod.ext p.right he)⟩
    rw [C.coherent.rigid, ite_eq_right h] at hp
    exact (lt_irrefl _ hp)
  simp only [entry_smul, vacuum, entry_central, ite_eq_right hne, ite_self, mul_zero, entry_zero]

/-- The surviving vacuum channel has quantum dimension one. -/
theorem qtrace_kirby_pair :
    qtrace (kirbyMap (simple C a ⊗ simple C b)) =
      if b = C.duality.dual a then C.D else 0 := by
  by_cases h : b = C.duality.dual a
  · subst b
    rw [ite_eq_left rfl, kirbyMap_eq]
    have hs {X : Obj C} (f : X ⟶ X) : qtrace (C.D • f) = C.D * qtrace f := by
      simp only [qtrace, entry_smul, Finset.mul_sum, mul_left_comm C.D]
    rw [hs]
    change C.D * qtrace (vacuum (two C a a)) = C.D
    rw [qtrace_vacuum_two, Tensor.delta, ite_eq_left rfl, mul_one]
  · rw [kirby_pair_zero C a b h, ite_eq_right h]
    simp [qtrace]

private theorem cap_vacuum (p : Pair (dual (simple C a)) (simple C a)) :
    (tensor (dual (simple C a)) (simple C a)).grade p = C.unit ↔
      p = capPoint (simple C a) p.y := by
  constructor
  · intro h
    have hs : Subsingleton {i : C.Index // C.channel i = (C.duality.dual a, a, C.unit)} :=
      Fintype.card_le_one_iff_subsingleton.mp (by
        change C.mult (C.duality.dual a, a, C.unit) ≤ 1
        rw [C.coherent.rigid, C.coherent.ribbon.dual_dual, ite_eq_left rfl])
    have he : C.channel (C.duality.cup (C.duality.dual a)) = (C.duality.dual a, a, C.unit) := by
      rw [C.coherent.cup, C.coherent.ribbon.dual_dual]
    exact Pair.ext (Subsingleton.elim (α := Unit) _ _) rfl
      (congrArg Subtype.val (hs.elim ⟨p.i, Prod.ext p.left (Prod.ext p.right h)⟩ ⟨_, he⟩))
  · intro h
    rw [Pair.grade, h, capPoint, C.coherent.cup]

/-- The vacuum projector on the dual followed by the original simple strand. -/
theorem kirby_pair_cap :
    kirbyMap (dual (simple C a) ⊗ simple C a) =
      (C.D / C.d a) • (cap (simple C a) ≫ dagger (cap (simple C a))) := by
  rw [kirbyMap_eq]
  apply hom_ext
  intro p q
  change entry (C.D • vacuum (tensor (dual (simple C a)) (simple C a))) p q = _
  rw [entry_smul, entry_smul, entry_comp, vacuum, entry_central, cap_vacuum]
  let : Unique (unitObj C).ι := inferInstanceAs (Unique Unit)
  erw [Fintype.sum_unique, entry_dagger, entry_cap, entry_cap]
  by_cases h : p = capPoint (simple C a) p.y
  · have he : p = q ↔ q = capPoint (simple C a) q.y := by
      have hy : p.y = q.y := Subsingleton.elim (α := Unit) _ _
      rw [← hy]
      exact ⟨fun e => e.symm.trans h, fun e => h.trans e.symm⟩
    rw [he, ite_eq_left h, ite_eq_left h]
    split
    · change C.D * 1 = C.D / C.d a * (capCoeff C a * star (capCoeff C a))
      rw [mul_one, mul_comm (capCoeff C a), capCoeff_norm, div_mul_cancel₀ _ (C.d_ne _)]
    · simp
  · simp [h]

end UMTC.Model
