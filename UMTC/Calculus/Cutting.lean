module

public import UMTC.Calculus.Exterior
public import UMTC.Calculus.Projection
public import UMTC.Calculus.RibbonTrace
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Simultaneous insertion of the vacuum projectors

Expand all meridian colors in the exterior functional, and only then use
the two- and three-strand identities. Multilinearity is the only property
of the exterior used before the local coupons separate the balls.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace UMTC

open Model

theorem Cable.expand {A : Type} (C : UMTC.Category) (ρ : A → C.Label) (k : Cable A) :
    kirbyMap (k.obj C ρ) =
      k.factor C ρ • ∑ i : k.Choice C, k.insert C ρ (k.decorate C ρ i) := by
  have unit_sum {α : Type} [AddCommMonoid α] (x : α) : (∑ _ : Unit, x) = x :=
    Fintype.sum_unique _
  cases k with
  | band a =>
    rw [factor, C.tube_eq C.coherent.modular]
    exact (kirby_pair C (ρ a)).trans
      (congrArg ((C.D / C.d (ρ a)) • ·) (unit_sum _).symm)
  | tube t =>
    obtain ⟨a,b,c⟩ := t
    rw [factor, C.tube_eq C.coherent.modular]
    exact kirby_triple C (ρ a) (ρ b) (ρ c)
  | one a | pair a b | triple a b c =>
    exact (kirbyMap_eq _).trans (congrArg (C.D • ·) (unit_sum _).symm)

namespace BandLink

variable (L : BandLink) (C : UMTC.Category) (ρ : L.Var → C.Label)

def decorate (v : L.Choices C) : L.Decorations C ρ :=
  fun k => (L.cable k).decorate C ρ (v k)

/-- Band necks carry no free basis index. The remaining choices are
independent choices of fusion vertices inside the individual balls. -/
def distribute :
    L.Choices C ≃ (∀ j : L.Ball, (L.pieces.get j).Choices C) where
  toFun v j k := v (.inr ⟨j, k⟩)
  invFun v
    | .inl _ => ()
    | .inr ⟨j, i⟩ => v j i
  left_inv v := by
    funext k
    rcases k with i | ⟨j,i⟩
    · exact Subsingleton.elim (α := Unit) _ _
    · rfl
  right_inv _ := rfl

end BandLink

namespace LinkExterior

variable {C : UMTC.Category} (E : LinkExterior C) (L : BandLink) (ρ : L.Var → C.Label)

theorem meridians :
    (∑ s : L.Port → C.Label, (∏ k, C.d (s k) / C.D) * E.colored L ρ s) =
    E.form L ρ (fun k => kirbyMap ((L.cable k).obj C ρ)) := by
  let g := fun (k : L.Port) (s : C.Label) =>
    (C.d s / C.D) • encircle ((L.cable k).obj C ρ) s
  change _ = E.form L ρ (fun k => ∑ s, g k s)
  rw [(E.form L ρ).map_sum g]
  refine Finset.sum_congr rfl fun s _ => ?_
  simpa only [g, colored, meridian, encircle_eq_partialTrace,
    RingHom.id_apply, smul_eq_mul] using
    ((E.form L ρ).map_smul_univ (fun k => C.d (s k) / C.D)
      (fun k => encircle ((L.cable k).obj C ρ) (s k))).symm

theorem cut :
    E.form L ρ (fun k => kirbyMap ((L.cable k).obj C ρ)) =
      (∏ k, (L.cable k).factor C ρ) *
        ∑ v : L.Choices C, L.separated C ρ (L.decorate C ρ v) := by
  let g := fun (k : L.Port) (i : (L.cable k).Choice C) =>
    (L.cable k).insert C ρ ((L.cable k).decorate C ρ i)
  simp_rw [Cable.expand C ρ]
  rw [(E.form L ρ).map_smul_univ (fun k => (L.cable k).factor C ρ)
    (fun k => ∑ i, g k i), (E.form L ρ).map_sum g]
  simp only [RingHom.id_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun v _ => E.separate L ρ (L.decorate C ρ v)

end LinkExterior

end UMTC
