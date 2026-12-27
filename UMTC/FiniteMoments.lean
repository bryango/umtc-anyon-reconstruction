module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Card
import UMTC.Interpolation.Indicator
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum

/-!
# Finite moment separation

Interpolate on the disjoint union of the two sample spaces. The indicator
of each observation fiber is a linear combination of monomials of degree
strictly less than the total number of samples.
-/

public section

namespace UMTC

open scoped Classical

variable {A B T : Type} [Fintype A] [Fintype B]
  (p : A → ℝ) (q : B → ℝ) (f : A → T → ℂ) (g : B → T → ℂ)

/-- Moments of degree below the combined sample count determine every fiber mass. -/
theorem finite_moment_fiber_of_length
    (mom : ∀ l : List T, l.length < Fintype.card A + Fintype.card B →
      (∑ a, (p a : ℂ) * (l.map (f a)).prod) = ∑ b, (q b : ℂ) * (l.map (g b)).prod)
    (x : T → ℂ) :
    (∑ a with f a = x, p a) = ∑ b with g b = x, q b := by
  let F := Sum.elim f g
  let v (l : {l : List T // l.length < Fintype.card (A ⊕ B)}) (y : A ⊕ B) :=
    (l.val.map (F y)).prod
  have compare (w : A ⊕ B → ℂ) (hw : w ∈ Submodule.span ℂ (Set.range v)) :
      (∑ a, (p a : ℂ) * w (.inl a)) = ∑ b, (q b : ℂ) * w (.inr b) := by
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨l, rfl⟩ := h
      exact mom l.val (by simpa only [Fintype.card_sum] using l.property)
    | zero => simp
    | add u w _ _ hu hw =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu, hw]
    | smul c w _ hw =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hw]
  have hind : (fun y => if F y = x then (1 : ℂ) else 0) ∈
      Submodule.span ℂ (Set.range v) := by
    by_cases hx : x ∈ Set.range F
    · obtain ⟨z, rfl⟩ := hx
      exact fiber_indicator_span F z
    · have hzero : (fun y => if F y = x then (1 : ℂ) else 0) = 0 :=
        funext fun y => ite_eq_right (fun h => hx ⟨y, h⟩)
      rw [hzero]
      exact Submodule.zero_mem _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_filter, Finset.sum_filter]
  have hmul (w : ℂ) (z : T → ℂ) :
      w * (if z = x then 1 else 0) = if z = x then w else 0 := by
    split <;> simp
  refine Eq.trans ?_ ((compare _ hind).trans ?_)
  · exact Finset.sum_congr rfl fun a _ => (hmul (p a) (f a)).symm
  · exact Finset.sum_congr rfl fun b _ => hmul (q b) (g b)

/-- The mixed moments determine the mass of every fiber. -/
theorem finite_moment_fiber
    (mom : ∀ l : List T, (∑ a, (p a : ℂ) * (l.map (f a)).prod) =
      ∑ b, (q b : ℂ) * (l.map (g b)).prod) (x : T → ℂ) :
    (∑ a with f a = x, p a) = ∑ b with g b = x, q b :=
  finite_moment_fiber_of_length p q f g (fun l _ => mom l) x

/-- A bounded list length suffices to match all observables at the same sample. -/
theorem finite_moment_match_of_length (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ a, 0 < p a) (hq : ∀ b, 0 < q b)
    (f : A → T → ℂ) (g : B → T → ℂ)
    (mom : ∀ l : List T, l.length < Fintype.card A + Fintype.card B →
      (∑ a, (p a : ℂ) * (l.map (f a)).prod) = ∑ b, (q b : ℂ) * (l.map (g b)).prod)
    (a : A) :
    ∃ b : B, ∀ t, f a t = g b t := by
  have h : 0 < ∑ i with f i = f a, p i :=
    Finset.sum_pos (fun i _ => hp i) ⟨a, by simp⟩
  rw [finite_moment_fiber_of_length p q f g mom] at h
  obtain ⟨b, hb, _⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => (hq i).le)).mp h
  exact ⟨b, congrFun (Finset.mem_filter.mp hb).2.symm⟩

/-- Equality of mixed moments gives a single matching sample for all observables. -/
theorem finite_moment_match (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ a, 0 < p a) (hq : ∀ b, 0 < q b)
    (f : A → T → ℂ) (g : B → T → ℂ)
    (mom : ∀ l : List T, (∑ a, (p a : ℂ) * (l.map (f a)).prod) =
      ∑ b, (q b : ℂ) * (l.map (g b)).prod) (a : A) :
    ∃ b : B, ∀ t, f a t = g b t :=
  finite_moment_match_of_length p q hp hq f g (fun l _ => mom l) a

end UMTC
