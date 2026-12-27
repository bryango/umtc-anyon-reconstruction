module

public import UMTC.Calculus.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A trace criterion for unitarity

An isomorphism and the adjoint of its inverse have a fixed inner product.
If both squared lengths equal this inner product, their difference vanishes.
-/

public section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {X Y : Obj C}

theorem qtrace_sub (f g : X ⟶ X) :
    qtrace (f - g) = qtrace f - qtrace g := by
  have h (x : X.ι) : entry (f - g) x x = entry f x x - entry g x x := rfl
  simp only [qtrace, h, mul_sub, Finset.sum_sub_distrib]

/-- The trace pairing is positive definite because all simple dimensions are positive. -/
theorem qtrace_dagger_eq_zero (f : X ⟶ Y) (h : qtrace (f ≫ dagger f) = 0) : f = 0 := by
  have hs : ∑ x, C.dim (X.grade x) * ∑ y, Complex.normSq (entry f x y) = 0 := by
    apply Complex.ofReal_injective
    simpa only [qtrace, entry_comp, entry_dagger, Complex.star_def, Complex.mul_conj, Data.d,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] using h
  have nn (x : X.ι) (y : Y.ι) (_ : y ∈ Finset.univ) :
      0 ≤ Complex.normSq (entry f x y) := Complex.normSq_nonneg _
  apply hom_ext
  intro x y
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => mul_nonneg (C.dim_pos (X.grade u)).le (Finset.sum_nonneg (nn u)))).mp
      hs x (Finset.mem_univ x)
  have hz := (mul_eq_zero.mp hx).resolve_left (C.dim_pos _).ne'
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (nn x)).mp hz y (Finset.mem_univ y))

/-- A simultaneous norm test for the two arrows of an isomorphism. -/
theorem trace_unitary_of_norms (e : X ≅ Y)
    (h₁ : qtrace (e.hom ≫ dagger e.hom) = qtrace (𝟙 X))
    (h₂ : qtrace (dagger e.inv ≫ e.inv) = qtrace (𝟙 X)) :
    TauCeti.IsUnitary e.hom := by
  have he : e.hom = dagger e.inv := by
    apply sub_eq_zero.mp
    apply qtrace_dagger_eq_zero
    rw [dagger_sub, dagger_dagger, Preadditive.sub_comp, Preadditive.comp_sub,
      Preadditive.comp_sub, ← dagger_comp, e.hom_inv_id, dagger_id,
      qtrace_sub, qtrace_sub, qtrace_sub, h₁, h₂, sub_self]
  rw [isUnitary_iff]
  have hd : dagger e.hom = e.inv := by rw [he, dagger_dagger]
  rw [hd]
  exact ⟨e.hom_inv_id, e.inv_hom_id⟩

end UMTC.Model
