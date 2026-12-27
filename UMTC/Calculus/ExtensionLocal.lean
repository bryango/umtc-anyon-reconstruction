module

public import UMTC.Calculus.Exterior
public import UMTC.Calculus.Projection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Coordinate functionals for separated tubes

A bent splitting has squared norm d, so its rank-one operator has squared
Hilbert–Schmidt norm d². The corresponding normalized matrix element
extracts its coefficient. On ordinary trace cables we use the quantum trace.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC

namespace Model

variable {C : UMTC.Category} {X : Obj C}

/-- Quantum trace as a linear functional on endomorphisms. -/
def traceFunctional (X : Obj C) : (X ⟶ X) →ₗ[ℂ] ℂ where
  toFun := qtrace
  map_add' f g := by
    simp only [qtrace, entry_add, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [qtrace, entry_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- Matrix element against a bent vertex divided by the square of its Gram factor. -/
def vertexFunctional (c : C.Label) (w : unitObj C ⟶ X) : (X ⟶ X) →ₗ[ℂ] ℂ where
  toFun f := entry (w ≫ f ≫ dagger w) () () / C.d c ^ 2
  map_add' f g := by
    rw [Preadditive.add_comp, Preadditive.comp_add]
    erw [entry_add, add_div]
  map_smul' r f := by
    rw [Linear.smul_comp, Linear.comp_smul]
    erw [entry_smul, mul_div_assoc, RingHom.id_apply, smul_eq_mul]

private theorem vertexFunctional_rankOne (c : C.Label) (v w : unitObj C ⟶ X)
    (z : ℂ) (h : v ≫ dagger w = z • 𝟙 (unitObj C)) :
    vertexFunctional c v (rankOne w) = z * star z / C.d c ^ 2 := by
  have hd : w ≫ dagger v = star z • 𝟙 (unitObj C) := by
    simpa only [dagger_comp, dagger_dagger, dagger_smul, dagger_id] using congrArg dagger h
  change entry (v ≫ (dagger w ≫ w) ≫ dagger v) () () / C.d c ^ 2 = _
  rw [Category.assoc, ← Category.assoc v, h, hd, Linear.smul_comp, Category.id_comp]
  have aux (x : (unitObj C).ι) :
      entry (z • star z • 𝟙 (unitObj C)) x x = z * star z := by
    rw [entry_smul, entry_smul, entry_id, ite_eq_left rfl, mul_one]
  rw [aux ()]

theorem vertexFunctional_cup (C : UMTC.Category) (a : C.Label) :
    vertexFunctional a (cup (simple C a)) (rankOne (cup (simple C a))) = 1 := by
  have hs : star (C.d a) = C.d a := by simp [Data.d, Complex.star_def]
  rw [vertexFunctional_rankOne _ _ _ _ (cup_gram C a), hs, ← sq,
    div_self (pow_ne_zero _ (C.d_ne _))]

theorem vertexFunctional_bent {a b c : C.Label} {i : C.Index}
    (hi : C.channel i = (a,b,c)) (j : C.Index) :
    vertexFunctional c (bent C a b c i) (rankOne (bent C a b c j)) =
      Tensor.delta i j := by
  have hs : star (C.d c) = C.d c := by simp [Data.d, Complex.star_def]
  rw [vertexFunctional_rankOne _ _ _ _ (bent_gram hi j), Tensor.delta]
  split
  · rw [mul_one, hs, ← sq, div_self (pow_ne_zero _ (C.d_ne _))]
  · rw [mul_zero, zero_mul, zero_div]

end Model

namespace Cable

open Model

variable {A : Type} (C : UMTC.Category) (ρ : A → C.Label)

/-- The index of a decoration, forgetting the endomorphism on a trace cable. -/
def index : (k : Cable A) → k.Decoration C ρ → k.Choice C
  | .tube _, i => i
  | .band _, _ | .one _, _ | .pair .., _ | .triple .., _ => ()

/-- Extract a local matrix coefficient on a connecting tube, or close a trace cable. -/
def functional : (k : Cable A) → k.Choice C → k.Op C ρ →ₗ[ℂ] ℂ
  | .band a, _ => vertexFunctional (ρ a) (cup (simple C (ρ a)))
  | .tube (a,b,c), i =>
      if C.channel i = (ρ a, ρ b, ρ c) then
        vertexFunctional (ρ c) (bent C (ρ a) (ρ b) (ρ c) i)
      else 0
  | .one a, _ => traceFunctional (simple C (ρ a))
  | .pair a b, _ => traceFunctional (two C (ρ a) (ρ b))
  | .triple a b c, _ => traceFunctional (three C (ρ a) (ρ b) (ρ c))

theorem functional_band (a : A) (u : (band a).Decoration C ρ) :
    (band a).functional C ρ ((band a).index C ρ u) ((band a).insert C ρ u) = 1 :=
  vertexFunctional_cup C (ρ a)

theorem functional_tube (t : Channel A) (i j : C.Index) :
    (tube t).functional C ρ i ((tube t).insert C ρ j) =
      if C.channel i = Channel.map ρ t then Tensor.delta i j else 0 := by
  obtain ⟨a,b,c⟩ := t
  change (if C.channel i = (ρ a, ρ b, ρ c) then
      vertexFunctional (ρ c) (bent C (ρ a) (ρ b) (ρ c) i) else 0)
      (rankOne (bent C (ρ a) (ρ b) (ρ c) j)) =
    if C.channel i = (ρ a, ρ b, ρ c) then Tensor.delta i j else 0
  split
  · exact vertexFunctional_bent (by assumption) j
  · rfl

theorem functional_off (k : Cable A) (i : k.Choice C) (u : k.Decoration C ρ)
    (h : i ≠ k.index C ρ u) :
    k.functional C ρ i (k.insert C ρ u) = 0 := by
  cases k with
  | tube t =>
    rw [functional_tube C ρ t i u]
    split
    · exact ite_eq_right (show (i : C.Index) ≠ (u : C.Index) from h)
    · rfl
  | _ => exact (h (Subsingleton.elim (α := Unit) _ _)).elim

end Cable
end UMTC
