module

public import UMTC.Slide.Compile
public import UMTC.Slide.Names
import UMTC.Braid.Evaluation
import UMTC.Tensor.Unitary

/-!
# Recovering the ordinary Kirby sum

When every component except the distinguished one has its own name,
summing the marked closure with one Kirby weight per name recovers the
surgery evaluation. All twists remain attached to their original cycles.
-/

public section

noncomputable section

open CategoryTheory
open scoped Classical
open UMTC.Circuit UMTC.Model

namespace UMTC.Slide

variable {A : Type} [Fintype A]

private theorem weights_sum {I : Type} [Fintype I] (m : I ≃ Option A)
    (C : UMTC.Category) (x : I → C.Label) :
    (∑ ρ : A → C.Label, (∏ a, C.d (ρ a) / C.D) *
      (∏ k, markWeight C ρ (m k) (x k))) = ∏ k, C.d (x k) / C.D := by
  let y : A → C.Label := fun a => x (m.symm (some a))
  have hw (ρ : A → C.Label) : (∏ k, markWeight C ρ (m k) (x k)) =
      C.d (x (m.symm none)) / C.D * Tensor.delta y ρ := by
    rw [← m.symm.prod_comp, Fintype.prod_option]
    simp only [m.apply_symm_apply]
    exact congrArg (C.d (x (m.symm none)) / C.D * ·) (Tensor.prod_delta y ρ)
  rw [← m.symm.prod_comp (fun k => C.d (x k) / C.D), Fintype.prod_option]
  simp only [hw, Tensor.delta, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact mul_comm _ _

private theorem normalize (C : UMTC.Category) (b : FramedBraid) :
    C.toData.braidSum b = C.D⁻¹ * ∑ x : Crossing.Cycle b.word → C.Label,
      (∏ k, C.d (x k) / C.D) * (∏ k, C.twist (x k) ^ b.framing k) *
        closedBraid C b.word (x ∘ Crossing.cycle b.word) := by
  rw [← surgeryBraid_eq, surgeryBraid]
  simp only [Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, pow_succ, mul_inv_rev, div_eq_mul_inv, inv_pow]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- Sum the named simple colors independently, allowing arbitrary cycle framings. -/
theorem unmark (b : FramedBraid) (m : Crossing.Cycle b.word → Option A)
    (hm : Function.Bijective m) (C : UMTC.Category) :
    C.toData.braidSum b = C.D⁻¹ *
      ∑ ρ : A → C.Label, (∏ a, C.d (ρ a) / C.D) * b.marked C m ρ := by
  rw [normalize]
  refine congrArg (C.D⁻¹ * ·) ?_
  simp only [FramedBraid.marked, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := A → C.Label))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← weights_sum (Equiv.ofBijective m hm) C x, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [Equiv.ofBijective_apply, Finset.prod_mul_distrib, mul_assoc]

namespace Compiled

variable {Y : Circuit.Tree (Option A)} {g : Gate Y Y} (W : Compiled g)

omit [Fintype A] in
theorem mark_bijective (h : Names g) : Function.Bijective W.mark := by
  constructor
  · intro i j he
    apply W.cycles.symm.injective
    exact (Quotient.out_eq _).symm.trans
      ((Quotient.sound (h.2 _ _ he)).trans (Quotient.out_eq _))
  · intro a
    obtain ⟨p, hp⟩ := h.1 a
    exact ⟨_, (W.mark_apply p).trans hp⟩

/-- The marked and unmarked evaluations use the very same compiled braid. -/
theorem unmarked (h : Names g) (p : Y.Port) (t : ℤ) (C : UMTC.Category) :
    C.toData.braidSum (W.framed p t) = C.D⁻¹ *
      ∑ ρ : A → C.Label, (∏ a, C.d (ρ a) / C.D) * (W.framed p t).marked C W.mark ρ :=
  unmark (W.framed p t) W.mark (W.mark_bijective h) C

end Compiled

end UMTC.Slide
