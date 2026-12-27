module

public import UMTC.Presentation.Equivalence
import UMTC.Braid.Invariance
import UMTC.Presentation.Transport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.FinCases

/-!
# The unit isomorphism

A tensorator intertwining the associators has one phase on all left and
right unit channels. Evaluate the triangle first with the right object
equal to the unit, and then with the left object equal to the unit.
Only one summand of each change of basis survives in these triangles.
-/

public section

namespace UMTC.RibbonEquiv

open scoped Classical

variable {C B : Data} (E : RibbonEquiv C B)

private def Single (i : B.Index) (j : C.Index) : Prop :=
  ∀ k, E.entry i k ≠ 0 → k = j

private theorem single_of_mult {i : B.Index} {j : C.Index}
    (h : B.channel i = Channel.map E.label (C.channel j))
    (m : C.mult (C.channel j) = 1) : E.Single i j := by
  have hn : Function.Injective (Channel.map E.label) :=
    (E.label.prodCongr (E.label.prodCongr E.label)).injective
  intro k hk
  have he := E.respects (E.basis.symm i) k hk
  rw [E.basis.apply_symm_apply, h] at he
  have hs : Subsingleton {x // C.channel x = C.channel j} :=
    Fintype.card_le_one_iff_subsingleton.mp m.le
  exact congrArg Subtype.val (hs.elim ⟨k, (hn he).symm⟩ ⟨j, rfl⟩)

private theorem single_norm {i : B.Index} {j : C.Index} (h : E.Single i j) :
    E.entry i j * star (E.entry i j) = 1 := by
  have hu := E.unitary.1 (E.basis.symm i) (E.basis.symm i)
  rw [Fintype.sum_eq_single j] at hu
  · simpa only [entry, Tensor.delta, ite_true] using hu
  · intro k hk
    have he : E.entry i k = 0 := by_contra fun hn => hk (h k hn)
    exact mul_eq_zero_of_left he _

private theorem pair_zero {i k : B.Index} {j l : C.Index}
    (h₁ : E.Single i j) (h₂ : E.Single k l)
    (z : Fin 2 → C.Index) (hz : z ≠ ![j, l]) :
    (∏ a : Fin 2, E.U (![E.basis.symm i, E.basis.symm k] a) (z a)) = 0 := by
  rw [Fin.prod_univ_two]
  by_contra h
  obtain ⟨h₀, h₁'⟩ := mul_ne_zero_iff.mp h
  exact hz (funext (Fin.forall_fin_two.mpr ⟨h₁ _ h₀, h₂ _ h₁'⟩))

private theorem pair_basis (i k : B.Index) :
    E.basis ∘ ![E.basis.symm i, E.basis.symm k] = ![i, k] := by
  funext a
  fin_cases a <;> simp

private theorem triangle_entry {a b c : C.Index} {i j k : B.Index}
    (ha : E.Single i a) (hb : E.Single j b) (hc : E.Single k c)
    (h : C.f a b c b = 1) (h' : B.f i j k j = 1) :
    E.entry i a = E.entry k c := by
  have hm := E.assocOp_matches
  unfold Kernel.Matches at hm
  have ht := congrFun (congrFun hm ![E.basis.symm i, E.basis.symm j])
    ![E.basis.symm k, E.basis.symm j]
  change Tensor.move E.U C.assocOp _ _ =
    B.assocOp (E.basis ∘ ![E.basis.symm i, E.basis.symm j])
      (E.basis ∘ ![E.basis.symm k, E.basis.symm j]) at ht
  rw [E.pair_basis, E.pair_basis] at ht
  unfold Data.f at h h'
  rw [h', Tensor.move, Fintype.sum_eq_single ![a,b]] at ht
  · rw [Fintype.sum_eq_single ![c,b]] at ht
    · rw [h, one_mul, Fin.prod_univ_two, Fin.prod_univ_two] at ht
      change (E.entry i a * E.entry j b) * (star (E.entry k c) * star (E.entry j b)) = 1 at ht
      have he : E.entry i a * star (E.entry k c) = 1 := by
        calc
          _ = E.entry i a * star (E.entry k c) * (E.entry j b * star (E.entry j b)) := by
            rw [E.single_norm hb, mul_one]
          _ = _ := by rw [← ht]; ac_rfl
      calc
        _ = E.entry i a * (E.entry k c * star (E.entry k c)) := by rw [E.single_norm hc, mul_one]
        _ = E.entry k c * (E.entry i a * star (E.entry k c)) := by ac_rfl
        _ = _ := by rw [he, mul_one]
    · intro z hz
      rw [← star_prod, E.pair_zero hc hb z hz, star_zero, mul_zero]
  · intro z hz
    simp [E.pair_zero ha hb z hz]

variable {u : C.Duality} {v : B.Duality} (h : C.Coherence u) (h' : B.Coherence v)

include h h'

private theorem single_left (a : C.Label) : E.Single (v.left (E.label a)) (u.left a) := by
  apply E.single_of_mult
  · rw [h'.left, h.left]
    simp [Channel.map, E.unit]
  · rw [h.left, h.modular.left_unit, ite_eq_left rfl]

private theorem single_right (a : C.Label) : E.Single (v.right (E.label a)) (u.right a) := by
  apply E.single_of_mult
  · rw [h'.right, h.right]
    simp [Channel.map, E.unit]
  · rw [h.right, h.right_unit, ite_eq_left rfl]

theorem preserves_dual (a : C.Label) : E.label (u.dual a) = v.dual (E.label a) := by
  have hm := E.mult (a, u.dual a, C.unit)
  simp only [Channel.map, E.unit, h.rigid, h'.rigid, ite_true] at hm
  by_contra hn
  simp [hn] at hm

theorem unit_phase :
    ∃ z : ℂ, z * star z = 1 ∧
      (∀ a, E.entry (v.left (E.label a)) (u.left a) = z) ∧
      ∀ a, E.entry (v.right (E.label a)) (u.right a) = z := by
  have rightPhase (a : C.Label) :
      E.entry (v.right (E.label a)) (u.right a) =
        E.entry (v.left (E.label C.unit)) (u.left C.unit) := by
    apply E.triangle_entry (E.single_right h h' a) (E.single_right h h' a)
      (E.single_left h h' C.unit)
    · rw [h.triangle a C.unit _ _ (by rw [h.right]) (by rw [h.right])]
      simp [Tensor.delta]
    · rw [E.unit, h'.triangle _ _ _ _ (by rw [h'.right]) (by rw [h'.right])]
      simp [Tensor.delta]
  have leftPhase (b : C.Label) :
      E.entry (v.right (E.label C.unit)) (u.right C.unit) =
        E.entry (v.left (E.label b)) (u.left b) := by
    apply E.triangle_entry (E.single_right h h' C.unit) (E.single_left h h' b)
      (E.single_left h h' b)
    · rw [h.triangle C.unit b _ _ (by rw [h.left]) (by rw [h.left])]
      simp [Tensor.delta]
    · rw [E.unit, h'.triangle _ _ _ _ (by rw [h'.left]) (by rw [h'.left])]
      simp [Tensor.delta]
  exact ⟨_, E.single_norm (E.single_left h h' C.unit),
    fun b => (leftPhase b).symm.trans (rightPhase C.unit), rightPhase⟩

end UMTC.RibbonEquiv

namespace UMTC.Category

theorem equivalence_of_gauge {C B : Category} (E : RibbonEquiv C.toData B.toData) :
    Nonempty (C.Equivalence B) := by
  obtain ⟨z, hz, hl, hr⟩ := E.unit_phase C.coherent B.coherent
  exact ⟨⟨E, E.preserves_dual C.coherent B.coherent, z, hz, hl, hr⟩⟩

end UMTC.Category
