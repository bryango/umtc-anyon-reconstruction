module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Interpolation on a finite set of samples

For each sample outside the chosen fiber, one affine factor vanishes
at that sample and is one on the fiber. The product uses strictly fewer
factors than the number of samples, even with infinitely many observables.
-/

public section

namespace UMTC

open scoped Classical

variable {X T : Type} [Fintype X] (f : X → T → ℂ)

private theorem affine_product_span {I : Type} (t : I → T) (c d : I → ℂ)
    (s : Finset I) (l : List T) (h : s.card + l.length < Fintype.card X) :
    (fun y : X => (l.map (f y)).prod * ∏ i ∈ s, (f y (t i) - c i) * d i) ∈
      Submodule.span ℂ (Set.range (fun l : {l : List T // l.length < Fintype.card X} =>
        fun y : X => (l.val.map (f y)).prod)) := by
  induction s using Finset.induction_on generalizing l with
  | empty =>
    rw [Finset.card_empty, zero_add] at h
    simp only [Finset.prod_empty, mul_one]
    exact Submodule.subset_span ⟨⟨l, h⟩, rfl⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at h
    let m (l : List T) (y : X) := (l.map (f y)).prod * ∏ j ∈ s, (f y (t j) - c j) * d j
    have he : (fun y : X => (l.map (f y)).prod *
        ∏ j ∈ insert i s, (f y (t j) - c j) * d j) =
        d i • (m (t i :: l) - c i • m l) := by
      funext y
      simp only [m, Finset.prod_insert hi, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        List.map_cons, List.prod_cons]
      ring
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (ih (t i :: l) (by rw [List.length_cons]; omega)) (Submodule.smul_mem _ _ (ih l (by omega))))

/-- The indicator of any observation fiber lies in the span of monomials
of degree strictly less than the number of samples. -/
theorem fiber_indicator_span (x : X) :
    (fun y : X => if f y = f x then (1 : ℂ) else 0) ∈
      Submodule.span ℂ (Set.range (fun l : {l : List T // l.length < Fintype.card X} =>
        fun y : X => (l.val.map (f y)).prod)) := by
  let I := {y : X // f y ≠ f x}
  have diff (y : I) : ∃ t, f x t ≠ f y.val t := Function.ne_iff.mp y.property.symm
  let t (y : I) := (diff y).choose
  let c (y : I) := f y.val (t y)
  let d (y : I) := (f x (t y) - c y)⁻¹
  have bound : Fintype.card I < Fintype.card X :=
    Fintype.card_subtype_lt (p := fun y => f y ≠ f x) (x := x) (fun h => h rfl)
  have eval (y : X) :
      (∏ i : I, (f y (t i) - c i) * d i) = if f y = f x then 1 else 0 := by
    split
    · rename_i h
      rw [h]
      exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (sub_ne_zero.mpr (diff i).choose_spec)
    · rename_i h
      let i : I := ⟨y, h⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [c, i])
  have h := affine_product_span f t c d Finset.univ [] (by simpa using bound)
  simpa only [List.map_nil, List.prod_nil, one_mul, eval] using h

end UMTC
