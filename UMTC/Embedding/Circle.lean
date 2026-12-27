module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import UMTC.Embedding.Braid
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Closing a path to an oriented circle

We use the additive circle of period one, oriented by increasing time.
The quotient of the unit interval identifies precisely the two endpoints.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding

abbrev Loop := AddCircle (1 : ℝ)

def wrap (t : Time) : Loop := t.val

theorem wrap_continuous : Continuous wrap :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtypeVal

theorem wrap_surjective : Function.Surjective wrap := by
  intro x
  have hx : x ∈ ((↑) : ℝ → Loop) '' Set.Icc (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Icc_eq]
    trivial
  rw [zero_add] at hx
  obtain ⟨t, ht, h⟩ := hx
  exact ⟨⟨t, ht⟩, h⟩

theorem wrap_isQuotientMap : Topology.IsQuotientMap wrap :=
  .of_surjective_continuous wrap_surjective wrap_continuous

theorem wrap_zero_one : wrap 0 = wrap 1 :=
  (AddCircle.coe_period (1 : ℝ)).symm

theorem wrap_injective_before_end {x y : Time} (hx : x ≠ 1) (hy : y ≠ 1)
    (h : wrap x = wrap y) : x = y := by
  have mem (t : Time) (ht : t ≠ 1) : t.val ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact ⟨t.property.1, lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))⟩
  exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (mem x hx) (mem y hy)).mp h)

theorem wrap_eq_iff (x y : Time) :
    wrap x = wrap y ↔ x = y ∨ x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 1
    · subst x
      by_cases hy : y = 1
      · exact Or.inl hy.symm
      · exact Or.inr (.inr ⟨rfl, wrap_injective_before_end hy zero_ne_one
          (wrap_zero_one.trans h).symm⟩)
    · by_cases hy : y = 1
      · subst y
        exact Or.inr (.inl ⟨wrap_injective_before_end hx zero_ne_one
          (h.trans wrap_zero_one.symm), rfl⟩)
      · exact Or.inl (wrap_injective_before_end hx hy h)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact wrap_zero_one
    · exact wrap_zero_one.symm

def loopHomeomorphCircle : Loop ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

theorem loopHomeomorphCircle_wrap (t : Time) :
    loopHomeomorphCircle (wrap t) = Circle.exp (2 * Real.pi * t.val) := by
  rw [loopHomeomorphCircle, AddCircle.homeomorphCircle_apply, wrap,
    AddCircle.toCircle_apply_mk, div_one]

variable {X : Type*} [TopologicalSpace X] (f : Time → X) (hc : Continuous f) (hf : f 0 = f 1)

def wrapMap : C(Time, Loop) := ⟨wrap, wrap_continuous⟩

theorem wrapMap_quotient : Topology.IsQuotientMap wrapMap := wrap_isQuotientMap

omit [TopologicalSpace X] in
include hf in
theorem factors_wrap : Function.FactorsThrough f wrap := by
  intro x y h
  rcases (wrap_eq_iff x y).mp h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact hf
  · exact hf.symm

/-- Descend a closed path along the endpoint identification. -/
def close : Loop → X :=
  wrapMap_quotient.lift ⟨f, hc⟩ (factors_wrap f hf)

theorem close_continuous : Continuous (close f hc hf) :=
  (wrapMap_quotient.lift ⟨f, hc⟩ (factors_wrap f hf)).continuous

@[simp] theorem close_wrap (t : Time) : close f hc hf (wrap t) = f t :=
  DFunLike.congr_fun (wrapMap_quotient.lift_comp ⟨f, hc⟩ (factors_wrap f hf)) t

theorem close_range : Set.range (close f hc hf) = Set.range f := by
  rw [← wrap_surjective.range_comp (close f hc hf)]
  simp only [Function.comp_def, close_wrap]

theorem close_embedding [T2Space X] (h : ∀ x y, f x = f y → wrap x = wrap y) :
    Topology.IsClosedEmbedding (close f hc hf) := by
  refine (close_continuous f hc hf).isClosedEmbedding ?_
  intro x y hxy
  obtain ⟨s, rfl⟩ := wrap_surjective x
  obtain ⟨t, rfl⟩ := wrap_surjective y
  rw [close_wrap, close_wrap] at hxy
  exact h s t hxy

end UMTC.Embedding
