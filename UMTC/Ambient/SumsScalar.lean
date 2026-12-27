module

public import UMTC.Ambient.SumsBasic
import Mathlib.Algebra.Module.BigOperators

/-!
# Scalars on simple summands

A complex number acts on each copy of a fixed simple object.
Entries between distinct simple objects vanish.
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Ambient.Sums

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [DaggerCategory A] (R : Sums C A)

@[simp] theorem scalar_self (a : C.Label) (z : ℂ) :
    R.scalar a a z = z • 𝟙 (R.S a) := by
  simp [scalar]

@[simp] theorem scalar_zero (a b : C.Label) :
    R.scalar a b 0 = 0 := by
  by_cases h : a = b <;> simp [scalar, h]

theorem scalar_add (a b : C.Label) (z w : ℂ) :
    R.scalar a b (z + w) = R.scalar a b z + R.scalar a b w := by
  by_cases h : a = b <;> simp [scalar, h, add_smul]

theorem scalar_smul (a b : C.Label) (r z : ℂ) :
    R.scalar a b (r * z) = r • R.scalar a b z := by
  by_cases h : a = b <;> simp [scalar, h, mul_smul]

theorem scalar_sum (a b : C.Label) {I : Type} [Fintype I] (f : I → ℂ) :
    R.scalar a b (∑ i, f i) = ∑ i, R.scalar a b (f i) := by
  by_cases h : a = b <;> simp [scalar, h, Finset.sum_smul]

theorem scalar_mul (a b c : C.Label) (z w : ℂ)
    (hz : z ≠ 0 → a = b) (hw : w ≠ 0 → b = c) :
    R.scalar a c (z * w) = R.scalar a b z ≫ R.scalar b c w := by
  by_cases h : z = 0
  · simp [h]
  by_cases k : w = 0
  · simp [k]
  obtain rfl := hz h
  obtain rfl := hw k
  rw [R.scalar_self, R.scalar_self, R.scalar_self, Linear.smul_comp, CategoryTheory.Category.id_comp, mul_smul]

theorem scalar_star [DaggerPreadditive A] [DaggerLinear ℂ A] (a b : C.Label) (z : ℂ) :
    R.scalar b a (star z) = dagger (R.scalar a b z) := by
  by_cases h : a = b
  · subst b; simp
  · simp [scalar, h, Ne.symm h]

end UMTC.Ambient.Sums
