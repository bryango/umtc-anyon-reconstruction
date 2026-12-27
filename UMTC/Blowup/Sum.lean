module

public import UMTC.Blowup.Basic
public import UMTC.Blowup.Gauss
import UMTC.Blowup.Trace

/-!
# Factorization of the Kirby sum

The color of a split unknot is independent of the other colors. Its
Kirby weight and quantum trace supply the two dimension factors in
the Gauss sum. The additional power of the total dimension normalizes it.
-/

public section

noncomputable section

namespace UMTC.Model

open Blowup
open scoped Classical

private theorem normalize (D s t : ℂ) (n : ℕ) :
    (D ^ (n + 1 + 1))⁻¹ * (s * t) = (D ^ (n + 1))⁻¹ * s * (t / D) := by
  rw [pow_succ _ (n+1), mul_inv, div_eq_mul_inv, mul_comm t D⁻¹, mul_mul_mul_comm]

/-- An arbitrary integer-framed unknot contributes its normalized Gauss sum. -/
theorem surgeryBraid_addUnknot (C : UMTC.Category) (b : FramedBraid) (p : ℤ) :
    surgeryBraid C (b.addUnknot p) = surgeryBraid C b * gauss C p := by
  let e : Crossing.Cycle (b.addUnknot p).word ≃ Crossing.Cycle b.word ⊕ Unit :=
    components b.word
  let E : ((Crossing.Cycle b.word → C.Label) × C.Label) ≃
      (Crossing.Cycle (b.addUnknot p).word → C.Label) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique Unit C.Label).symm).trans
      ((Equiv.sumArrowEquivProdArrow _ Unit C.Label).symm.trans
        (Equiv.arrowCongr e.symm (Equiv.refl C.Label)))
  unfold surgeryBraid gauss
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit, ← normalize]
  congr 1
  rw [← E.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
  have hw : (∏ c, C.d (E (y,s) c) * C.twist (E (y,s) c) ^ (b.addUnknot p).framing c) =
      (∏ c, C.d (y c) * C.twist (y c) ^ b.framing c) * (C.d s * C.twist s ^ p) := by
    change (∏ c, C.d (Sum.elim y (fun _ => s) (e c)) *
      C.twist (Sum.elim y (fun _ => s) (e c)) ^
        Sum.elim b.framing (fun _ => p) (e c)) = _
    rw [← e.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  let x := E (y,s) ∘ Crossing.cycle (b.addUnknot p).word
  have hi : Fin.init x = y ∘ Crossing.cycle b.word := by
    funext i
    change Sum.elim y (fun _ => s) (components b.word (Crossing.cycle _ i.castSucc)) = _
    rw [components_castSucc]
    rfl
  have hl : x (Fin.last b.strands) = s := by
    change Sum.elim y (fun _ => s) (components b.word (Crossing.cycle _ (Fin.last b.strands))) = _
    rw [components_last]
    rfl
  erw [hw, closedBraid_extend C b.word x, hi, hl, sq]
  ac_rfl

end UMTC.Model
