module

public import UMTC.Foundation.FusionSplittings
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Fusion bases from orthogonal sums

Choose a decomposition of each product of two simple objects.
The disjoint union of these finite families gives all trivalent vertices,
including one chosen inverse unitor on each unit channel.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Semisimple.Sums

variable {A : Semisimple} (E : A.Sums)

/-- The disjoint union of the splitting bases, indexed first by the pair of inputs. -/
abbrev Vertex := Σ t : A.Label × A.Label, (E.pair t.1 t.2).ι

def ch (i : E.Vertex) : Channel A.Label :=
  (i.1.1, i.1.2, (E.pair i.1.1 i.1.2).grade i.2)

/-- A splitting from the decomposition with the indicated input labels. -/
def vertex (a b c : A.Label) (i : E.Vertex) : A.S c ⟶ A.S a ⊗ A.S b :=
  if h : i.1 = (a,b) then
    (E.pair a b).atLabel c (cast (congrArg (fun t => (E.pair t.1 t.2).ι) h) i.2)
  else 0

theorem vertex_same (a b c : A.Label) (i : (E.pair a b).ι) :
    E.vertex a b c ⟨(a,b),i⟩ = (E.pair a b).atLabel c i := by
  simp [vertex]

theorem vertex_other {a b : A.Label} (c : A.Label) {i : E.Vertex} (h : i.1 ≠ (a,b)) :
    E.vertex a b c i = 0 := dite_eq_right h

theorem vertex_support {a b c : A.Label} {i : E.Vertex} (h : E.vertex a b c i ≠ 0) :
    E.ch i = (a,b,c) := by
  have hi : i.1 = (a,b) := by_contra fun h' => h (E.vertex_other _ h')
  rcases i with ⟨t,i⟩
  change t = (a,b) at hi
  subst t
  rw [E.vertex_same] at h
  exact Prod.ext rfl (Prod.ext rfl ((E.pair a b).support h))

theorem vertex_inner (a b c : A.Label) (i j : E.Vertex) :
    E.vertex a b c i ≫ dagger (E.vertex a b c j) =
      (if E.ch i = (a,b,c) then Tensor.delta i j else 0) • 𝟙 _ := by
  by_cases hi : i.1 = (a,b)
  · by_cases hj : j.1 = (a,b)
    · rcases i with ⟨t,i⟩
      rcases j with ⟨s,j⟩
      change t = (a,b) at hi
      change s = (a,b) at hj
      subst t s
      rw [E.vertex_same, E.vertex_same, Splittings.inner]
      simp [ch, Tensor.delta]
    · have hn : i ≠ j := by rintro rfl; exact hj hi
      rw [E.vertex_other c hj, dagger_zero, Limits.comp_zero, Tensor.delta, ite_eq_right hn,
        ite_self, zero_smul]
  · have hn : E.ch i ≠ (a,b,c) := fun h => hi
      (congrArg (fun t : Channel A.Label => (t.1, t.2.1)) h)
    rw [E.vertex_other c hi, Limits.zero_comp, ite_eq_right hn, zero_smul]

theorem vertex_full (a b : A.Label) :
    (∑ i : E.Vertex, dagger (E.vertex a b (E.ch i).2.2 i) ≫ E.vertex a b (E.ch i).2.2 i) =
      𝟙 _ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single (a,b)]
  · simp only [ch, vertex_same, Splittings.at_grade, Splittings.full]
  · intro t ht
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [E.vertex_other _ (i := ⟨t,i⟩) ht, Limits.comp_zero]

/-- Extend the chosen orthogonal sums by the fusion bases of the simple products. -/
def fusionBasis : (A.raw E.Vertex E.ch).Basis :=
  let l := fun a => (E.pair_left a).choose
  let r := fun a => (E.pair_right a).choose
  {
    schur := E.schur
    disjoint := E.disjoint
    incl := @E.incl
    isometry := @E.isometry
    orthogonal := @E.orthogonal
    resolution := @E.resolution
    singleton := E.singleton
    onto := E.onto
    ε := E.ε
    ε_unitary := E.ε_unitary
    v := E.vertex
    support := E.vertex_support
    vv := E.vertex_inner
    full := E.vertex_full
    left := fun a => ⟨(A.unit,a), l a⟩
    right := fun a => ⟨(a,A.unit), r a⟩
    left_ch := fun a => Prod.ext rfl (Prod.ext rfl (E.pair_left a).choose_spec.1)
    right_ch := fun a => Prod.ext rfl (Prod.ext rfl (E.pair_right a).choose_spec.1)
    left_v := fun a => (E.vertex_same A.unit a a (l a)).trans (E.pair_left a).choose_spec.2
    right_v := fun a => (E.vertex_same a A.unit a (r a)).trans (E.pair_right a).choose_spec.2
  }

include E in
/-- Every orthogonal presentation of a semisimple category admits fusion bases. -/
theorem fusionBases :
    ∃ (I : Type) (_ : Fintype I) (ch : I → Channel A.Label), Nonempty (A.raw I ch).Basis :=
  ⟨E.Vertex, inferInstance, E.ch, ⟨E.fusionBasis⟩⟩

end UMTC.Foundation.Semisimple.Sums
