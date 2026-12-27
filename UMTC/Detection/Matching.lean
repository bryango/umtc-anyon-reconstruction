module

public import UMTC.Detection.Pair
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Matching observables and recovering colors

The duality relation is visible before the colors have been identified.
Its nonzero pattern forces injectivity. The nonzero entries recover the
positive dimensions, after which we can remove all cycle and probe weights.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC.Circuit.Test

/-- One assignment reproduces every normalized observable. -/
structure Matching (C B : UMTC.Category) (ρ : C.Label → B.Label) : Prop where
  total : C.D = B.D
  observe : ∀ t : Test C.Label, t.observe C id = t.observe B ρ

namespace Matching

variable {C B : UMTC.Category} {ρ : C.Label → B.Label} (h : Matching C B ρ)

private theorem signal_ne (C : UMTC.Category) (a : C.Label) :
    C.D * (C.D / C.d a) ^ 2 ≠ 0 :=
  mul_ne_zero C.D_ne (pow_ne_zero _ (div_ne_zero C.D_ne (C.d_ne _)))

include h

/-- Preservation and reflection of dual pairs. -/
theorem dual_iff (a b : C.Label) :
    ρ b = B.duality.dual (ρ a) ↔ b = C.duality.dual a := by
  have hm := h.observe (dualTest a b)
  rw [observe_dualTest, observe_dualTest, id_eq, id_eq] at hm
  constructor
  · intro hb
    by_contra hc
    rw [ite_eq_right hc, ite_eq_left hb] at hm
    exact signal_ne B _ hm.symm
  · intro hc
    by_contra hb
    rw [ite_eq_left hc, ite_eq_right hb] at hm
    exact signal_ne C _ hm

theorem dual (a : C.Label) : ρ (C.duality.dual a) = B.duality.dual (ρ a) :=
  (h.dual_iff _ _).mpr rfl

theorem injective : Function.Injective ρ := by
  intro a b hab
  have ha := (h.dual_iff (C.duality.dual b) a).mp
    (hab.trans ((h.dual_iff _ _).mpr (C.coherent.ribbon.dual_dual b).symm))
  exact ha.trans (C.coherent.ribbon.dual_dual b)

theorem dim (a : C.Label) : C.dim a = B.dim (ρ a) := by
  have hm := h.observe (dualTest a (C.duality.dual a))
  rw [observe_dualTest, observe_dualTest, id_eq, id_eq, ite_eq_left rfl,
    ite_eq_left (h.dual a), h.total] at hm
  have he := mul_left_cancel₀ B.D_ne hm
  rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ (C.d_ne _))
    (pow_ne_zero _ (B.d_ne _))] at he
  have hs : C.d a ^ 2 = B.d (ρ a) ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero _ B.D_ne) he.symm
  apply (sq_eq_sq₀ (C.dim_pos a).le (B.dim_pos (ρ a)).le).mp
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_pow, Data.d] using hs

theorem d (a : C.Label) : C.d a = B.d (ρ a) :=
  congrArg Complex.ofReal (h.dim a)

theorem value (t : Test C.Label) : t.value C id = t.value B ρ := by
  have hm := h.observe t
  have hc : t.cycleWeight B ρ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => div_ne_zero (B.d_ne _) B.D_ne
  have hp : t.probeWeight B ρ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (div_ne_zero B.D_ne (B.d_ne _))
  have hc' : t.cycleWeight C id = t.cycleWeight B ρ := by
    simp only [cycleWeight, id_eq, h.d, h.total]
  have hp' : t.probeWeight C id = t.probeWeight B ρ := by
    simp only [probeWeight, id_eq, h.d, h.total]
  rw [Test.observe, Test.observe, hc', hp'] at hm
  exact mul_left_cancel₀ hp (mul_left_cancel₀ hc hm)

end Matching

end UMTC.Circuit.Test
