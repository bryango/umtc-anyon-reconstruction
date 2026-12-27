module

public import UMTC.Circuit.Raw

/-!
# Cycle colors for parallel braids

The components of two parallel closures form a disjoint union.
Their Kirby weights multiply and their colors are independent.
For the identity permutation a component is a single strand.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC.Circuit

/-- Components of a closed braid, including fixed points. -/
abbrev Cycle {ι : Type} (σ : Equiv.Perm ι) := Quotient (Equiv.Perm.SameCycle.setoid σ)

variable {ι κ L : Type} [Fintype ι] [Fintype κ]

/-- An assignment invariant under one step is constant on each cycle. -/
theorem cycleInvariant (σ : Equiv.Perm ι) (x : ι → L) (hx : ∀ i, x (σ i) = x i) :
    ∀ i j, σ.SameCycle i j → x i = x j := by
  intro i j he
  obtain ⟨k, rfl⟩ := he.exists_nat_pow_eq
  clear he
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hx, ih]

theorem cycleOut (σ : Equiv.Perm ι) (x : ι → L) (hx : ∀ i, x (σ i) = x i) (i : ι) :
    x (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i).out = x i :=
  cycleInvariant σ x hx _ _ (Quotient.exact (Quotient.out_eq
    (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i)))

section Parallel

variable (σ : Equiv.Perm ι) (τ : Equiv.Perm κ) (φ : Equiv.Perm (ι ⊕ κ))

/-- The cycle set of a block sum splits as the sum of the cycle sets. -/
def cycleSum (h : φ = Equiv.sumCongr σ τ) : Cycle φ ≃ Cycle σ ⊕ Cycle τ where
  toFun := Quotient.lift (Sum.map (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
      (Quotient.mk (Equiv.Perm.SameCycle.setoid τ)))
    (cycleInvariant φ _ (by
      rintro (i|j) <;> rw [h]
      · exact congrArg Sum.inl (Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left)
      · exact congrArg Sum.inr (Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left)))
  invFun := Sum.elim
    (Quotient.lift (fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid φ) (.inl i))
      (cycleInvariant σ _ (by
        intro i
        apply Quotient.sound
        change φ.SameCycle (.inl (σ i)) (.inl i)
        rw [h]
        exact (Equiv.Perm.SameCycle.refl (Equiv.sumCongr σ τ) (.inl i)).apply_left)))
    (Quotient.lift (fun j => Quotient.mk (Equiv.Perm.SameCycle.setoid φ) (.inr j))
      (cycleInvariant τ _ (by
        intro j
        apply Quotient.sound
        change φ.SameCycle (.inr (τ j)) (.inr j)
        rw [h]
        exact (Equiv.Perm.SameCycle.refl (Equiv.sumCongr σ τ) (.inr j)).apply_left)))
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ i => cases i <;> rfl
  right_inv y := by
    rcases y with x|z
    · exact Quotient.inductionOn x fun _ => rfl
    · exact Quotient.inductionOn z fun _ => rfl

private def colorPairs {I J K : Type} (e : I ≃ J ⊕ K) (L : Type) :
    ((J → L) × (K → L)) ≃ (I → L) where
  toFun p i := Sum.elim p.1 p.2 (e i)
  invFun x := (fun j => x (e.symm (.inl j)), fun k => x (e.symm (.inr k)))
  left_inv p := by simp
  right_inv x := by
    funext i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    cases j <;> simp

variable [Fintype (Cycle σ)] [Fintype (Cycle τ)] [Fintype (Cycle φ)]

/-- Sum the two families of colors independently after closing a parallel braid. -/
theorem sumCycles [Fintype L] (h : φ = Equiv.sumCongr σ τ)
    (w : L → ℂ) (f : (ι ⊕ κ → L) → ℂ) :
    (∑ x : Cycle φ → L, (∏ c, w (x c)) * f (fun i => x (Quotient.mk _ i))) =
      ∑ y : Cycle σ → L, (∏ c, w (y c)) *
        ∑ z : Cycle τ → L, (∏ c, w (z c)) *
          f (Sum.elim (fun i => y (Quotient.mk _ i)) (fun j => z (Quotient.mk _ j))) := by
  let e := cycleSum σ τ φ h
  rw [← (colorPairs e L).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hw : (∏ c : Cycle φ, w (colorPairs e L (y,z) c)) =
      (∏ c, w (y c)) * ∏ c, w (z c) := by
    rw [← e.symm.prod_comp, Fintype.prod_sum_type]
    simp [colorPairs]
  have hx : (fun i => colorPairs e L (y,z) (Quotient.mk _ i)) =
      Sum.elim (fun i => y (Quotient.mk _ i)) (fun j => z (Quotient.mk _ j)) := by
    funext i
    cases i <;> rfl
  rw [hw, hx, mul_assoc]

/-- For a fixed consistent strand coloring the component weights multiply. -/
theorem prodCycles (h : φ = Equiv.sumCongr σ τ)
    (w : L → ℂ) (x : ι ⊕ κ → L) (hx : ∀ i, x (φ i) = x i) :
    (∏ c : Cycle φ, w (x c.out)) =
      (∏ c : Cycle σ, w (x (.inl c.out))) * ∏ c : Cycle τ, w (x (.inr c.out)) := by
  let e := cycleSum σ τ φ h
  rw [← e.symm.prod_comp, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_)
    (Finset.prod_congr rfl fun c _ => ?_)
  · have hc : e.symm (.inl c) = Quotient.mk _ (.inl c.out) := by
      apply e.symm_apply_eq.mpr
      exact congrArg Sum.inl (Quotient.out_eq c).symm
    rw [hc, cycleOut φ x hx]
  · have hc : e.symm (.inr c) = Quotient.mk _ (.inr c.out) := by
      apply e.symm_apply_eq.mpr
      exact congrArg Sum.inr (Quotient.out_eq c).symm
    rw [hc, cycleOut φ x hx]

end Parallel

section Identity

variable (φ : Equiv.Perm ι)

/-- With identity permutation the strand and component indices agree. -/
def cycleRefl (h : φ = Equiv.refl ι) : Cycle φ ≃ ι where
  toFun := Quotient.lift id (cycleInvariant φ id (by intro i; rw [h]; rfl))
  invFun := Quotient.mk _
  left_inv c := Quotient.inductionOn c fun _ => rfl
  right_inv _ := rfl

variable [Fintype (Cycle φ)]

theorem sumCycles_refl [Fintype L] (h : φ = Equiv.refl ι)
    (w : L → ℂ) (f : (ι → L) → ℂ) :
    (∑ x : Cycle φ → L, (∏ c, w (x c)) * f (fun i => x (Quotient.mk _ i))) =
      ∑ x : ι → L, (∏ i, w (x i)) * f x := by
  let e := cycleRefl φ h
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl L)) _ _ fun y => ?_
  exact congrArg (· * f (fun i => y (Quotient.mk _ i))) (e.symm.prod_comp (fun c => w (y c))).symm

theorem prodCycles_refl (h : φ = Equiv.refl ι) (w : L → ℂ) (x : ι → L) :
    (∏ c : Cycle φ, w (x c.out)) = ∏ i, w (x i) := by
  rw [← (cycleRefl φ h).symm.prod_comp]
  exact Finset.prod_congr rfl fun i _ =>
    congrArg w (cycleOut φ x (by intro j; rw [h]; rfl) i)

end Identity

end UMTC.Circuit
