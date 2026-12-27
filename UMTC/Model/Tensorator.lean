module

public import UMTC.Model.Tensor
public import UMTC.Model.Relabel
public import UMTC.Presentation.Blocks
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The tensorator on finite orthogonal sums

On every pair of external summands the structural map is the change of
fusion basis. Its rows are indexed by the splittings in the target category.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C B : UMTC.Category} (E : C.Equivalence B) {X Y X' Y' : Obj C}

/-- The structural map from the tensor product of the images to the image
of the tensor product. -/
def tensorator (X Y : Obj C) :
    tensor ((relabel E).obj X) ((relabel E).obj Y) ⟶ (relabel E).obj (tensor X Y) :=
  mkHom (fun (p : Pair ((relabel E).obj X) ((relabel E).obj Y)) (q : Pair X Y) =>
      if p.x = q.x ∧ p.y = q.y then E.toRibbonEquiv.entry p.i q.i else 0)
    (fun p q h => by
      split at h
      · exact congrArg (fun t => t.2.2) (E.toRibbonEquiv.entry_respects h)
      · exact (h rfl).elim)

@[simp] theorem entry_tensorator (X Y : Obj C)
    (p : Pair ((relabel E).obj X) ((relabel E).obj Y)) (q : Pair X Y) :
    entry (tensorator E X Y) p q =
      if p.x = q.x ∧ p.y = q.y then E.toRibbonEquiv.entry p.i q.i else 0 := rfl

private theorem sum_pin {A D I : Type} [Fintype A] [Fintype D] [Fintype I]
    (a : A) (d : D) (f : I → ℂ) (g : A → D → I → ℂ) :
    (∑ x, ∑ y, ∑ i, (if a = x ∧ d = y then f i else 0) * g x y i) =
      ∑ i, f i * g a d i := by
  simp only [ite_and, ite_mul, zero_mul, ← Finset.ite_sum_zero, Fintype.sum_ite_eq]

private theorem sum_pin' {A D I : Type} [Fintype A] [Fintype D] [Fintype I]
    (a : A) (d : D) (f : I → ℂ) (g : A → D → I → ℂ) :
    (∑ x, ∑ y, ∑ i, g x y i * (if x = a ∧ y = d then f i else 0)) =
      ∑ i, g a d i * f i := by
  simp only [ite_and, mul_ite, mul_zero, ← Finset.ite_sum_zero, Fintype.sum_ite_eq']

/-- Evaluating a sum against a row fixes the two external summands. -/
theorem tensorator_row (p : Pair ((relabel E).obj X) ((relabel E).obj Y))
    (g : X.ι → Y.ι → C.Index → ℂ) :
    (∑ q : Pair X Y, entry (tensorator E X Y) p q * g q.x q.y q.i) =
      ∑ i, E.toRibbonEquiv.entry p.i i * g p.x p.y i := by
  let k := fun (x : X.ι) (y : Y.ι) (i : C.Index) =>
    (if p.x = x ∧ p.y = y then E.toRibbonEquiv.entry p.i i else 0) * g x y i
  change (∑ q : Pair X Y, k q.x q.y q.i) = _
  rw [pair_sum k]
  · exact sum_pin (A := X.ι) (D := Y.ι) p.x p.y (E.toRibbonEquiv.entry p.i) g
  · intro x y i hi
    have h := left_ne_zero_of_mul hi
    change (if p.x = x ∧ p.y = y then E.toRibbonEquiv.entry p.i i else 0) ≠ 0 at h
    split at h
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      have h' := E.toRibbonEquiv.entry_respects h
      exact ⟨E.label.injective ((congrArg Prod.fst h').symm.trans p.left),
        E.label.injective ((congrArg (fun t => t.2.1) h').symm.trans p.right)⟩
    · contradiction

/-- Evaluating a sum against a column fixes the two external summands. -/
theorem tensorator_col (q : Pair X Y)
    (g : X.ι → Y.ι → B.Index → ℂ) :
    (∑ p : Pair ((relabel E).obj X) ((relabel E).obj Y),
      g p.x p.y p.i * entry (tensorator E X Y) p q) =
      ∑ i, g q.x q.y i * E.toRibbonEquiv.entry i q.i := by
  let k := fun (x : X.ι) (y : Y.ι) (i : B.Index) =>
    g x y i * (if x = q.x ∧ y = q.y then E.toRibbonEquiv.entry i q.i else 0)
  change (∑ p : Pair ((relabel E).obj X) ((relabel E).obj Y), k p.x p.y p.i) = _
  rw [pair_sum (X := (relabel E).obj X) (Y := (relabel E).obj Y) k]
  · exact sum_pin' q.x q.y (fun i => E.toRibbonEquiv.entry i q.i) g
  · intro x y i hi
    have h := right_ne_zero_of_mul hi
    change (if x = q.x ∧ y = q.y then E.toRibbonEquiv.entry i q.i else 0) ≠ 0 at h
    split at h
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      rw [E.toRibbonEquiv.entry_respects h]
      exact ⟨congrArg E.label q.left, congrArg E.label q.right⟩
    · contradiction

/-- The tensorator is the orthogonal direct sum of the unitary changes of basis. -/
theorem tensorator_unitary (X Y : Obj C) : IsUnitary (tensorator E X Y) := by
  rw [isUnitary_iff]
  constructor
  · apply hom_ext
    intro p q
    rw [entry_comp, entry_id]
    apply (tensorator_row E p (fun x y i =>
      star (if q.x = x ∧ q.y = y then E.toRibbonEquiv.entry q.i i else 0))).trans
    by_cases h : q.x = p.x ∧ q.y = p.y
    · have he : p.i = q.i ↔ p = q :=
        ⟨fun hi => Pair.ext h.1.symm h.2.symm hi, fun h' => congrArg Pair.i h'⟩
      simp only [h, and_self, ite_true, RibbonEquiv.entry, E.unitary.1, Tensor.delta,
        E.basis.symm.injective.eq_iff, he]
    · have hn : p ≠ q := fun e => h (by rw [e]; exact ⟨rfl, rfl⟩)
      simp only [h, hn, ite_false, star_zero, mul_zero, Finset.sum_const_zero]
  · apply hom_ext
    intro p q
    rw [entry_comp, entry_id]
    change (∑ u : Pair ((relabel E).obj X) ((relabel E).obj Y),
      _ * _) = if (p : Pair X Y) = q then 1 else 0
    apply (tensorator_col E q (fun x y i =>
      star (if x = p.x ∧ y = p.y then E.toRibbonEquiv.entry i p.i else 0))).trans
    by_cases h : q.x = p.x ∧ q.y = p.y
    · have he : q.i = p.i ↔ p = q :=
        ⟨fun hi => Pair.ext h.1.symm h.2.symm hi.symm, fun h' => congrArg Pair.i h'.symm⟩
      rw [← E.basis.sum_comp]
      simp only [h, and_self, ite_true, RibbonEquiv.entry, Equiv.symm_apply_apply,
        mul_comm (star _) _, E.unitary.2, Tensor.delta, he]
    · have hn : p ≠ q := fun e => h (by rw [e]; exact ⟨rfl, rfl⟩)
      simp only [h, hn, ite_false, star_zero, zero_mul, Finset.sum_const_zero]

/-- A pair of morphisms acts on the external summands and commutes
with the change of fusion basis. -/
theorem tensorator_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap ((relabel E).map f) ((relabel E).map g) ≫ tensorator E X' Y' =
      tensorator E X Y ≫ (relabel E).map (tensorMap f g) := by
  apply hom_ext
  intro p q
  rw [entry_comp, entry_comp]
  refine (tensorator_col E (X := X') (Y := Y') q (fun x y i =>
    if p.i = i then entry f p.x x * entry g p.y y else 0)).trans ?_
  refine Eq.trans ?_ (tensorator_row E p (fun x y i =>
    if i = q.i then entry f x q.x * entry g y q.y else 0)).symm
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq,
    Fintype.sum_ite_eq', mul_comm (E.toRibbonEquiv.entry _ _) _]

end UMTC.Model
