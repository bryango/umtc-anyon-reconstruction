module

public import UMTC.Detection.LinkStatement

/-!
# Positive weights for observations with dual labels

A strand marked by the second copy of a name carries the dual color.
The two colors have the same quantum dimension, so the coefficient of
the link value depends only on the dimensions of the original colors
and the total quantum dimension.
-/

@[expose] public section

noncomputable section

namespace UMTC.MarkedLink

variable {A : Type} [Fintype A] (L : MarkedLink (A ⊕ A))

/-- The factors from the duality probes, the named components and
the tests on the individual strands, in that order. -/
def observationScale (C : UMTC.Category) (ρ : A → C.Label) : ℝ :=
  (∏ a : A, C.total * C.dim (ρ a) ^ 2) *
    (∏ k : L.link.Component, (L.mark k).elim 1 fun a =>
      C.dim (ρ (Sum.elim id id a)) / C.total) *
    (∏ i : Fin L.braid.strands, (L.mark (Crossing.cycle L.braid.word i)).elim 1 fun a =>
      (C.total / C.dim (ρ (Sum.elim id id a))) ^ 2)

theorem observationScale_pos (C : UMTC.Category) (ρ : A → C.Label) :
    0 < L.observationScale C ρ := by
  refine mul_pos (mul_pos (Finset.prod_pos fun a _ =>
    mul_pos C.total_pos (pow_pos (C.dim_pos (ρ a)) 2)) (Finset.prod_pos ?_)) (Finset.prod_pos ?_)
  · intro k _
    cases L.mark k with
    | none => exact one_pos
    | some a => exact div_pos (C.dim_pos _) C.total_pos
  · intro i _
    cases L.mark (Crossing.cycle L.braid.word i) with
    | none => exact one_pos
    | some a => exact pow_pos (div_pos C.total_pos (C.dim_pos _)) 2

theorem observationScale_eq {C B : UMTC.Category} {ρ : A → C.Label} {σ : A → B.Label}
    (hD : C.D = B.D) (hd : ∀ a, C.d (ρ a) = B.d (σ a)) :
    L.observationScale C ρ = L.observationScale B σ := by
  have ht : C.total = B.total := Complex.ofReal_injective hD
  have hm (a : A) : C.dim (ρ a) = B.dim (σ a) := Complex.ofReal_injective (hd a)
  simp only [observationScale, ht, hm]

/-- Extract the full positive coefficient from the observation with
a color and its dual assigned to the two copies of each name. -/
theorem observe_dual (C : UMTC.Category) (ρ : A → C.Label) :
    (∏ a : A, C.D * C.d (ρ a) ^ 2) * L.observe C (Sum.elim ρ (C.duality.dual ∘ ρ)) =
      (L.observationScale C ρ : ℂ) * L.value C (Sum.elim ρ (C.duality.dual ∘ ρ)) := by
  have hd (a : A ⊕ A) :
      C.d (Sum.elim ρ (C.duality.dual ∘ ρ) a) = (C.dim (ρ (Sum.elim id id a)) : ℂ) := by
    cases a with
    | inl => rfl
    | inr a => exact C.coherent.ribbon.dual_dim (ρ a)
  have hn (m : Option (A ⊕ A)) :
      namedWeight C (Sum.elim ρ (C.duality.dual ∘ ρ)) m =
        ((m.elim 1 fun a => C.dim (ρ (Sum.elim id id a)) / C.total : ℝ) : ℂ) := by
    cases m <;> simp [namedWeight, hd, Data.D]
  have ht (m : Option (A ⊕ A)) :
      testWeight C (Sum.elim ρ (C.duality.dual ∘ ρ)) m =
        ((m.elim 1 fun a => (C.total / C.dim (ρ (Sum.elim id id a))) ^ 2 : ℝ) : ℂ) := by
    cases m <;> simp [testWeight, hd, Data.D]
  simp only [observe, cycleFactor, strandFactor, hn, ht, observationScale, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_prod, Data.d, Data.D, mul_assoc]

end UMTC.MarkedLink
