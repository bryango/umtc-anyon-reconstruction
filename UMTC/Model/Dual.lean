module

public import UMTC.Model.Monoidal
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Conjugate objects and the standard cup

A dual sum has the same summands with the labels dualized.
The cup at a simple object has squared norm equal to its quantum dimension.
The phase of the cap is fixed by the vacuum entry of the associator.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical MonoidalCategory

namespace UMTC.Model

variable {C : UMTC.Category}

abbrev dual (X : Obj C) : Obj C := ⟨X.ι, X.finite, C.duality.dual ∘ X.grade⟩

@[simp] theorem dual_grade (X : Obj C) (x : X.ι) :
    (dual X).grade x = C.duality.dual (X.grade x) := rfl

theorem dual_dual (X : Obj C) : dual (dual X) = X := by
  have h : C.duality.dual ∘ (C.duality.dual ∘ X.grade) = X.grade :=
    funext fun i => C.coherent.ribbon.dual_dual _
  unfold dual
  rw [h]

def rootDim (C : UMTC.Category) (a : C.Label) : ℂ := Real.sqrt (C.dim a)

theorem rootDim_ne (C : UMTC.Category) (a : C.Label) : rootDim C a ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (C.dim_pos a)).ne'

theorem rootDim_sq (C : UMTC.Category) (a : C.Label) : rootDim C a ^ 2 = C.d a := by
  rw [rootDim, ← Complex.ofReal_pow, Real.sq_sqrt (C.dim_pos a).le, Data.d]

def overlap (C : UMTC.Category) (a : C.Label) : ℂ :=
  C.f (C.duality.cup a) (C.duality.left a)
    (C.duality.cup (C.duality.dual a)) (C.duality.right a)

theorem overlap_ne (C : UMTC.Category) (a : C.Label) : overlap C a ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul (ne_zero_of_eq_one (C.coherent.snake a)))

def capCoeff (C : UMTC.Category) (a : C.Label) : ℂ :=
  (rootDim C a * overlap C a)⁻¹

theorem snake_coeff (C : UMTC.Category) (a : C.Label) :
    rootDim C a * overlap C a * capCoeff C a = 1 :=
  mul_inv_cancel₀ (mul_ne_zero (rootDim_ne C a) (overlap_ne C a))

def cupPoint (X : Obj C) (x : X.ι) : Pair X (dual X) :=
  ⟨x, x, C.duality.cup (X.grade x), by rw [C.coherent.cup],
    by rw [C.coherent.cup]; rfl⟩

def capPoint (X : Obj C) (x : X.ι) : Pair (dual X) X :=
  ⟨x, x, C.duality.cup (C.duality.dual (X.grade x)), by rw [C.coherent.cup]; rfl,
    by rw [C.coherent.cup]; exact C.coherent.ribbon.dual_dual _⟩

def cup (X : Obj C) : unitObj C ⟶ tensor X (dual X) :=
  mkHom (fun _ (p : Pair X (dual X)) =>
    if p = cupPoint X p.x then rootDim C (X.grade p.x) else 0)
    (fun _ p h => by
      split at h
      · rename_i hp
        rw [Pair.grade, hp, cupPoint, C.coherent.cup]; rfl
      · contradiction)

def cap (X : Obj C) : tensor (dual X) X ⟶ unitObj C :=
  mkHom (fun (p : Pair (dual X) X) _ =>
    if p = capPoint X p.y then capCoeff C (X.grade p.y) else 0)
    (fun p _ h => by
      split at h
      · rename_i hp
        rw [Pair.grade, hp, capPoint, C.coherent.cup]; rfl
      · contradiction)

@[simp] theorem entry_cup (X : Obj C) (u : (unitObj C).ι) (p : Pair X (dual X)) :
    entry (cup X) u p = if p = cupPoint X p.x then rootDim C (X.grade p.x) else 0 := rfl

@[simp] theorem entry_cap (X : Obj C) (p : Pair (dual X) X) (u : (unitObj C).ι) :
    entry (cap X) p u = if p = capPoint X p.y then capCoeff C (X.grade p.y) else 0 := rfl

@[simp] theorem entry_cupPoint (X : Obj C) (u : (unitObj C).ι) (x : X.ι) :
    entry (cup X) u (cupPoint X x) = rootDim C (X.grade x) := by
  simp [cupPoint]

@[simp] theorem entry_capPoint (X : Obj C) (x : X.ι) (u : (unitObj C).ι) :
    entry (cap X) (capPoint X x) u = capCoeff C (X.grade x) := by
  simp [capPoint]

end UMTC.Model
