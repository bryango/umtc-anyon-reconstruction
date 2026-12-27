module

public import UMTC.Circuit.Raw

/-!
# An extra cycle for a meridian

A strand which returns to its own endpoint contributes one independent
color and one factor of the normalized Kirby weight.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC.Clear

abbrev Cycle {ι : Type} (σ : Equiv.Perm ι) := Quotient (Equiv.Perm.SameCycle.setoid σ)

variable {ι L : Type} [Fintype ι] (σ : Equiv.Perm ι) (φ : Equiv.Perm (ι ⊕ Unit))

theorem invariant_of_successor {J M : Type} [Finite J] (π : Equiv.Perm J)
    (a : J → M) (ha : ∀ j, a j = a (π j)) :
    ∀ i j, π.SameCycle i j → a i = a j := by
  intro i j he
  obtain ⟨k, rfl⟩ := he.exists_nat_pow_eq
  clear he
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ← ha, ih]

/-- The quotient of the extended permutation has one distinguished extra class. -/
def extraCycle (h : φ = Equiv.sumCongr σ (Equiv.refl Unit)) :
    Cycle φ ≃ Cycle σ ⊕ Unit where
  toFun := Quotient.lift (Sum.map (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) id)
    (invariant_of_successor φ _ (by
      rintro (i|u)
      · rw [h]
        exact congrArg Sum.inl (Quotient.sound Equiv.Perm.SameCycle.rfl.apply_right)
      · rw [h]; rfl))
  invFun := Sum.elim
    (Quotient.lift (fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid φ) (.inl i))
      (invariant_of_successor σ _ (by
        intro i
        apply Quotient.sound
        change φ.SameCycle (.inl i) (.inl (σ i))
        rw [h]
        exact Equiv.Perm.SameCycle.rfl.apply_right)))
    (fun u => Quotient.mk _ (.inr u))
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ i => cases i <;> rfl
  right_inv y := by
    rcases y with x|u
    · exact Quotient.inductionOn x fun _ => rfl
    · rfl

private def colorEquiv {I J : Type} (e : I ≃ J ⊕ Unit) (L : Type) :
    ((J → L) × L) ≃ (I → L) where
  toFun p i := Sum.elim p.1 (fun _ => p.2) (e i)
  invFun x := (fun j => x (e.symm (.inl j)), x (e.symm (.inr ())))
  left_inv p := by simp
  right_inv x := by
    funext i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    cases j <;> simp

/-- Isolate the sum over the new meridian color. -/
theorem sum_cycles [Fintype L] [Fintype (Cycle σ)] [Fintype (Cycle φ)] (h : φ = Equiv.sumCongr σ (Equiv.refl Unit))
    (w : L → ℂ) (f : (ι ⊕ Unit → L) → ℂ) :
    (∑ x : Cycle φ → L, (∏ c, w (x c)) * f (fun i => x (Quotient.mk _ i))) =
      ∑ y : Cycle σ → L, (∏ c, w (y c)) *
        ∑ s : L, w s * f (Sum.elim (fun i => y (Quotient.mk _ i)) (fun _ => s)) := by
  let e := extraCycle σ φ h
  rw [← (colorEquiv e L).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hw : (∏ c : Cycle φ, w (colorEquiv e L (y,s) c)) = (∏ c, w (y c)) * w s := by
    rw [← e.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    simp [colorEquiv]
  have hx : (fun i => colorEquiv e L (y,s) (Quotient.mk _ i)) =
      Sum.elim (fun i => y (Quotient.mk _ i)) (fun _ : Unit => s) := by
    funext i
    cases i <;> rfl
  rw [hw, hx, mul_assoc]

open Circuit CategoryTheory MonoidalCategory

/-- The raw sum with a single additional strand separated from the original colors. -/
theorem raw_extra {A : Type} {X : Circuit.Tree A} (C : UMTC.Category) (g : Gate X X)
    (a : A) (v : Gate (X.pair (.leaf a)) (X.pair (.leaf a)))
    (h : v.perm = Equiv.sumCongr g.perm (Equiv.refl Unit)) :
    v.raw C = ∑ y : g.Cycle → C.Label, (∏ c, C.d (y c) / C.D) *
      ∑ s : C.Label, C.d s / C.D *
        Model.qtrace ((X.color C (y ∘ g.cycle) ⊗ₘ
          Model.central (Model.generator C) (fun k => Tensor.delta k s)) ≫
          v.eval (fun _ => Model.generator C)) := by
  let : Fintype (Cycle g.perm) := inferInstanceAs (Fintype g.Cycle)
  let : Fintype (Cycle (ι := X.Port ⊕ Unit) v.perm) := inferInstanceAs (Fintype v.Cycle)
  exact sum_cycles (ι := X.Port) g.perm v.perm h (fun i => C.d i / C.D)
    (fun t => Model.qtrace ((X.pair (.leaf a)).color C t ≫
      v.eval (fun _ => Model.generator C)))

end UMTC.Clear
