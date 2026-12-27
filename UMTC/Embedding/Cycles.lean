module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Reading the cycles of a finite permutation

The successor of an oriented edge specifies the next edge on its component.
Each component has a cyclic numbering, including a one-edge component
when the successor fixes that edge.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding

open Function Equiv.Perm

variable {ι : Type}

/-- An enumeration of all components and their edges in the direction of travel. -/
structure CycleIndex (σ : Equiv.Perm ι) where
  Component : Type
  [finite : Fintype Component]
  length : Component → ℕ
  positive : ∀ c, 0 < length c
  edge : (Σ c, Fin (length c)) ≃ ι
  next : ∀ c (i : Fin (length c)), σ (edge ⟨c, i⟩) =
    edge ⟨c, ⟨(i.val + 1) % length c, Nat.mod_lt _ (positive c)⟩⟩

attribute [instance] CycleIndex.finite

namespace Cycles

variable (σ : Equiv.Perm ι)

/-- Components of the directed graph of the successor permutation. -/
abbrev Component := Quotient (SameCycle.setoid σ)

def length (c : Component σ) : ℕ := minimalPeriod σ c.out

theorem positive [Fintype ι] (c : Component σ) : 0 < length σ c := by
  have h : IsPeriodicPt σ (orderOf σ) c.out := by
    change σ^[orderOf σ] c.out = c.out
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  exact h.minimalPeriod_pos (orderOf_pos σ)

def atEdge (p : Σ c, Fin (length σ c)) : ι := σ^[p.2.val] p.1.out

theorem component_atEdge (p : Σ c, Fin (length σ c)) :
    Quotient.mk (SameCycle.setoid σ) (atEdge σ p) = p.1 := by
  refine Eq.trans (b := Quotient.mk (SameCycle.setoid σ) p.1.out) ?_ (Quotient.out_eq _)
  apply Quotient.sound
  change σ.SameCycle (σ^[p.2.val] p.1.out) p.1.out
  rw [← Equiv.Perm.coe_pow]
  exact SameCycle.rfl.pow_left

theorem atEdge_injective : Injective (atEdge σ) := by
  rintro ⟨c, i⟩ ⟨d, j⟩ h
  have hcd : c = d := (component_atEdge σ ⟨c, i⟩).symm.trans <|
    (congrArg (Quotient.mk (SameCycle.setoid σ)) h).trans (component_atEdge σ ⟨d, j⟩)
  subst d
  have hij : i = j := Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
    (f := σ) (x := c.out) i.isLt j.isLt).mp h)
  rw [hij]

theorem atEdge_surjective [Fintype ι] : Surjective (atEdge σ) := by
  intro x
  let c : Component σ := Quotient.mk (SameCycle.setoid σ) x
  have h : σ.SameCycle c.out x := Quotient.exact (Quotient.out_eq c)
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  refine ⟨⟨c, ⟨k % length σ c, Nat.mod_lt _ (positive σ c)⟩⟩, ?_⟩
  change σ^[k % minimalPeriod σ c.out] c.out = x
  rw [iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
  exact hk

end Cycles

open Cycles

/-- Number each cycle starting at a chosen representative. -/
def cycleIndex [Fintype ι] (σ : Equiv.Perm ι) : CycleIndex σ where
  Component := Component σ
  finite := Fintype.ofFinite _
  length := length σ
  positive := positive σ
  edge := Equiv.ofBijective _ ⟨atEdge_injective σ, atEdge_surjective σ⟩
  next c i := by
    change σ (σ^[i.val] c.out) = σ^[(i.val + 1) % minimalPeriod σ c.out] c.out
    rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']

namespace CycleIndex

variable {σ : Equiv.Perm ι} (I : CycleIndex σ)

/-- The component containing a given edge. -/
def component (x : ι) : I.Component := (I.edge.symm x).1

@[simp] theorem component_edge (c : I.Component) (i : Fin (I.length c)) :
    I.component (I.edge ⟨c, i⟩) = c := by
  simp [component]

@[simp] theorem component_next (x : ι) : I.component (σ x) = I.component x := by
  obtain ⟨⟨c, i⟩, rfl⟩ := I.edge.surjective x
  rw [I.next, component_edge, component_edge]

def first (c : I.Component) : ι := I.edge ⟨c, ⟨0, I.positive c⟩⟩

theorem edge_eq_pow (c : I.Component) (i : Fin (I.length c)) :
    I.edge ⟨c, i⟩ = (σ ^ i.val) (I.first c) := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    change I.edge _ = (σ ^ (i + 1)) _
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih (Nat.lt_of_succ_lt hi), I.next]
    exact congrArg (fun j => I.edge ⟨c, j⟩) (Fin.ext (Nat.mod_eq_of_lt hi).symm)

theorem sameCycle_first (x : ι) : σ.SameCycle (I.first (I.component x)) x := by
  obtain ⟨⟨c, i⟩, rfl⟩ := I.edge.surjective x
  rw [component_edge, edge_eq_pow]
  exact SameCycle.rfl.pow_right

/-- The indexing has exactly one component for each orbit, independently
of the chosen first edges. -/
theorem component_eq_iff [Fintype ι] (x y : ι) :
    I.component x = I.component y ↔ σ.SameCycle x y := by
  constructor
  · intro h
    exact (I.sameCycle_first x).symm.trans (h.symm ▸ I.sameCycle_first y)
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, component_next, ih]

/-- Identification of any cyclic enumeration with the permutation orbits. -/
def componentEquiv [Fintype ι] : I.Component ≃ Cycles.Component σ where
  toFun c := Quotient.mk _ (I.first c)
  invFun := Quotient.lift I.component fun _ _ => (I.component_eq_iff _ _).mpr
  left_inv c := I.component_edge c _
  right_inv c := Quotient.inductionOn c fun x => Quotient.sound (I.sameCycle_first x)

end CycleIndex

@[simp] theorem cycleIndex_component [Fintype ι] (σ : Equiv.Perm ι) (x : ι) :
    (cycleIndex σ).component x = Quotient.mk (SameCycle.setoid σ) x := by
  obtain ⟨⟨c, i⟩, rfl⟩ := (cycleIndex σ).edge.surjective x
  rw [CycleIndex.component_edge]
  exact (component_atEdge σ ⟨c, i⟩).symm

end UMTC.Embedding
