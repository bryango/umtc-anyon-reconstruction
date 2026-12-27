module

public import UMTC.RT.Moments
public import UMTC.RT.MarkedWeight

/-!
# Weighted observations in a unitary modular category

The weights of the duality probes are positive real numbers. On the
assignments pairing each name with its dual, the scaled observation
is the marked link value times its dimension factor.
-/

public section

namespace UMTC.MarkedLink

variable {A : Type} [Fintype A]

theorem scaled_observation (L : MarkedLink (A ⊕ A)) (C : UnitaryModularCategory)
    (ρ : A → C.Label) :
    (∏ a : A, C.presentation.system.D * C.presentation.system.d (ρ a) ^ 2) *
        C.observation L (Sum.elim ρ (C.presentation.system.duality.dual ∘ ρ)) =
      (L.observationScale C.presentation.system ρ : ℂ) *
        L.value C.presentation.system (Sum.elim ρ (C.presentation.system.duality.dual ∘ ρ)) := by
  rw [C.observation_eq]
  exact L.observe_dual C.presentation.system ρ

/-- Once the duality constraints are imposed, each name contributes
the total quantum dimension times the square of its dimension. -/
theorem positive_dual_weight (C : UnitaryModularCategory) :
    ∃ w : (A → C.Label) → ℝ, (∀ x, 0 < w x) ∧
      ∀ x, (w x : ℂ) = (∏ a : A,
        C.presentation.system.D * C.presentation.system.d (x a) ^ 2) := by
  let B := C.presentation.system
  refine ⟨fun x => ∏ a : A, B.total * B.dim (x a) ^ 2, fun x =>
    Finset.prod_pos fun a _ => mul_pos B.total_pos (pow_pos (B.dim_pos (x a)) 2), fun x => ?_⟩
  simp only [B, Data.D, Data.d, Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_pow]

end UMTC.MarkedLink
