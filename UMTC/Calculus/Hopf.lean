module

public import UMTC.Calculus.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# A meridian as a partial trace of the double braiding

Close the strand of color `s` and test the remaining endomorphism against
an arbitrary coupon. Resolving the tensor product into simples gives exactly
the Hopf eigenvalue on every summand of the cable.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {X Y : Obj C}

/-- Group a sum over tensor summands by the three labels of a fusion channel. -/
theorem sum_pair_outputs (X Y : Obj C) (f : X.ι → Y.ι → C.Label → ℂ) :
    (∑ p : Pair X Y, f p.x p.y ((tensor X Y).grade p)) =
      ∑ x, ∑ y, ∑ c, (C.mult (X.grade x, Y.grade y, c) : ℂ) * f x y c := by
  let B := fun x y c => {i : C.Index // C.channel i = (X.grade x, Y.grade y, c)}
  let e : Pair X Y ≃ Σ x, Σ y, Σ c, B x y c :=
    { toFun p := ⟨p.x, p.y, (C.channel p.i).2.2, ⟨p.i, by rw [← p.left, ← p.right]⟩⟩
      invFun q := ⟨q.1, q.2.1, q.2.2.2.val, congrArg Prod.fst q.2.2.2.property,
        congrArg (fun t => t.2.1) q.2.2.2.property⟩
      left_inv p := rfl
      right_inv := by
        rintro ⟨x,y,c,i,hi⟩
        have h : (C.channel i).2.2 = c := congrArg (·.2.2) hi
        subst c
        rfl }
  calc
    _ = ∑ q : Σ x, Σ y, Σ c, B x y c, f q.1 q.2.1 q.2.2.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl

/-- The monodromy acts by the twist of the output divided by both input twists. -/
theorem entry_double_braiding (p q : Pair X Y) :
    entry (braidMap X Y ≫ braidMap Y X) p q = if p = q then
      C.twist ((tensor X Y).grade p) / (C.twist (X.grade p.x) * C.twist (Y.grade p.y))
    else 0 := by
  rw [entry_comp]
  erw [braidMap_sum_left p (fun y x i => if y = q.y ∧ x = q.x then C.r i q.i else 0)]
  simp only [mul_ite, mul_zero, ← Finset.ite_sum_zero]
  have hne := mul_ne_zero (C.coherent.modular.twist_ne (C.channel p.i).1)
    (C.coherent.modular.twist_ne (C.channel p.i).2.1)
  rw [← p.left, ← p.right]
  by_cases he : p = q
  · subst q
    simp only [and_self, ite_true]
    rw [eq_div_iff hne, C.coherent.ribbon.balance]
    simp [Tensor.delta]
  rw [ite_eq_right he]
  split
  · rename_i hxy
    have hi : p.i ≠ q.i := fun hi => he (Pair.ext hxy.2 hxy.1 hi)
    apply mul_right_cancel₀ hne
    rw [C.coherent.ribbon.balance]
    simp [Tensor.delta, hi]
  · rfl

/-- The Hopf link with its second strand closed has value `d a * loop s a`. -/
theorem hopf_sum (s a : C.Label) :
    (∑ c, (C.mult (s, a, c) : ℂ) * C.d c *
      (C.twist c / (C.twist s * C.twist a))) = C.d a * C.loop s a := by
  simp only [← mul_div_assoc]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Data.loop, Data.S]
  have hs := C.coherent.modular.twist_ne s
  have ha := C.coherent.modular.twist_ne a
  have hd := C.d_ne a
  have hD := C.D_ne
  field_simp

/-- Closing one strand of the double braiding gives the meridian operator
on any cable, as tested against every endomorphism of that cable. -/
theorem encircle_trace (s : C.Label) {X : Obj C} (g : X ⟶ X) :
    qtrace (tensorMap (𝟙 (simple C s)) g ≫ braidMap (simple C s) X ≫
      braidMap X (simple C s)) = qtrace (g ≫ encircle X s) := by
  let k := fun (_ : (simple C s).ι) x c => C.d c *
    (entry g x x * (C.twist c / (C.twist s * C.twist (X.grade x))))
  calc
    _ = ∑ p : Pair (simple C s) X, k p.x p.y ((tensor (simple C s) X).grade p) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [entry_comp]
      simp only [entry_double_braiding, mul_ite, mul_zero, Fintype.sum_ite_eq',
        entry_tensorMap, entry_id, ite_true, one_mul]
      rfl
    _ = _ := by
      rw [sum_pair_outputs (simple C s) X k]
      change (∑ _ : Unit, ∑ x, ∑ c, (C.mult (s, X.grade x, c) : ℂ) * k () x c) = _
      rw [Fintype.sum_unique]
      unfold qtrace encircle
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [entry_comp]
      simp only [entry_central, mul_ite, mul_zero, Fintype.sum_ite_eq']
      rw [mul_left_comm, ← hopf_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by unfold k; ac_rfl

/-- Quantum trace against all test morphisms separates morphisms.
A single matrix unit isolates each coefficient, with a nonzero dimension factor. -/
theorem qtrace_ext {f g : X ⟶ Y}
    (h : ∀ k : Y ⟶ X, qtrace (k ≫ f) = qtrace (k ≫ g)) : f = g := by
  apply hom_ext
  intro x y
  by_cases hxy : X.grade x = Y.grade y
  · let k : Y ⟶ X := mkHom (fun u v => if u = y ∧ v = x then 1 else 0)
      (fun u v hu => by
        split at hu
        · rename_i he
          rw [he.1, he.2, hxy]
        · contradiction)
    have test (l : X ⟶ Y) : qtrace (k ≫ l) = C.d (Y.grade y) * entry l x y := by
      simp only [qtrace, entry_comp, k, entry_mkHom, ite_and, ite_mul, zero_mul,
        one_mul, ← Finset.ite_sum_zero, Fintype.sum_ite_eq', mul_ite, mul_zero]
    have he := h k
    rw [test, test] at he
    exact mul_left_cancel₀ (C.d_ne _) he
  · rw [entry_eq_zero f hxy, entry_eq_zero g hxy]

/-- The categorical partial trace identity uniquely determines a simple meridian. -/
theorem encircle_unique (s : C.Label) {f : X ⟶ X}
    (h : ∀ g : X ⟶ X, qtrace (tensorMap (𝟙 (simple C s)) g ≫
      braidMap (simple C s) X ≫ braidMap X (simple C s)) = qtrace (g ≫ f)) :
    f = encircle X s :=
  qtrace_ext (fun g => (h g).symm.trans (encircle_trace s g))

end UMTC.Model
