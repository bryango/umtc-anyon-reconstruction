module

public import UMTC.Probe.Iterate
public import UMTC.Circuit.Naturality
public import UMTC.Surgery.Moments

/-!
# Selecting one coloring of a closed braid

For a fixed assignment to the probes all incompatible strand colors vanish.
A compatible coloring is unique, since every cycle contains an input port.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical
open UMTC.Model

namespace UMTC.Circuit.Test

variable {A : Type} [Fintype A] (t : Test A) (C : UMTC.Category)

/-- Simultaneous tests at a fixed assignment of colors to names. -/
def select (ρ : A → C.Label) (x : t.tree.Port → C.Label) : ℂ :=
  ∏ a, t.tree.probeWeight C a (ρ a) x

theorem filters_eq (x : t.tree.Port → C.Label) :
    t.tree.filters C Finset.univ x =
      ∑ ρ : A → C.Label, (C.weight ρ : ℂ) * t.select C ρ x := by
  rw [Tree.filters, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.prod_mul_distrib, select, Data.weight, Complex.ofReal_prod]
  refine congrArg (· * _) (Finset.prod_congr rfl fun a _ => ?_)
  simp only [sq, Data.d, Data.D, Complex.ofReal_mul, Complex.ofReal_div, div_mul_eq_mul_div]

theorem select_eq (ρ : A → C.Label) (x : t.tree.Port → C.Label) :
    t.select C ρ x =
      if ρ ∘ t.tree.name = x then t.probeWeight C ρ else 0 := by
  unfold select Tree.probeWeight
  rw [Finset.prod_comm]
  have localize (p : t.tree.Port) :
      (∏ a, if t.tree.name p = a then
        (if ρ a = x p then (C.D / C.d (ρ a)) ^ 2 else 0) else 1) =
      if ρ (t.tree.name p) = x p then (C.D / C.d (ρ (t.tree.name p))) ^ 2 else 0 := by
    rw [Finset.prod_ite_eq, ite_eq_left (Finset.mem_univ _)]
  simp_rw [localize]
  split
  · rename_i h
    subst x
    simp [probeWeight]
  · rename_i h
    obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)

theorem functional_select (ρ : A → C.Label) :
    t.gate.functional C (t.select C ρ) = t.observe C ρ := by
  let z : t.gate.Cycle → C.Label := fun c => ρ (t.tree.name c.out)
  have hz : z ∘ t.gate.cycle = ρ ∘ t.tree.name := by
    funext p
    exact congrArg ρ (cycleOut t.gate.perm t.tree.name t.gate.name_perm p)
  rw [Gate.functional, Fintype.sum_eq_single z]
  · rw [hz, t.select_eq, ite_eq_left rfl, Gate.qtrace_color]
    rfl
  · intro y hy
    have h : ρ ∘ t.tree.name ≠ y ∘ t.gate.cycle := by
      intro he
      apply hy
      funext c
      have hh := congrFun he.symm c.out
      change y (Quotient.mk _ c.out) = _ at hh
      rw [Quotient.out_eq] at hh
      exact hh
    rw [t.select_eq, ite_eq_right h, zero_mul, mul_zero]

theorem functional_filters :
    t.gate.functional C (t.tree.filters C Finset.univ) =
      ∑ ρ : A → C.Label, (C.weight ρ : ℂ) * t.observe C ρ := by
  simp_rw [← t.functional_select C]
  rw [Gate.functional_sum]
  exact congrArg (t.gate.functional C) (funext <| t.filters_eq C)

end UMTC.Circuit.Test
