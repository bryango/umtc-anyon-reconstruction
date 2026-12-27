module

public import UMTC.Model.Tensor
public import UMTC.Presentation.Reciprocity

/-!
# Summation over fusion paths

Extending a kernel by zero off its allowed channels lets us sum over
all labels and all vertex indices independently.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {X Y Z : Obj C}

theorem left_sum (g : X.ι → Y.ι → Z.ι → C.Index → C.Index → ℂ)
    (h : ∀ x y z i j, g x y z i j ≠ 0 →
      (C.channel i).1 = X.grade x ∧ (C.channel i).2.1 = Y.grade y ∧
      (C.channel j).1 = (C.channel i).2.2 ∧ (C.channel j).2.1 = Z.grade z) :
    (∑ p : Pair (tensor X Y) Z, g p.x.x p.x.y p.y p.x.i p.i) =
      ∑ x, ∑ y, ∑ z, ∑ i, ∑ j, g x y z i j := by
  let e := fun p : Pair (tensor X Y) Z => (p.x.x, p.x.y, p.y, p.x.i, p.i)
  have hinj : Function.Injective e := by
    intro p q he
    simp only [e, Prod.mk.injEq] at he
    exact Pair.ext (Pair.ext he.1 he.2.1 he.2.2.2.1) he.2.2.1 he.2.2.2.2
  simp_rw [← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective e hinj
    (fun p => g p.x.x p.x.y p.y p.x.i p.i) (fun q => g q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    ?_ (fun _ => rfl)
  rintro ⟨x, y, z, i, j⟩ hout
  by_contra he
  obtain ⟨hl, hr, h1, h2⟩ := h x y z i j he
  exact hout ⟨⟨⟨x, y, i, hl, hr⟩, z, j, h1, h2⟩, rfl⟩

theorem right_sum (g : X.ι → Y.ι → Z.ι → C.Index → C.Index → ℂ)
    (h : ∀ x y z i j, g x y z i j ≠ 0 →
      (C.channel i).1 = Y.grade y ∧ (C.channel i).2.1 = Z.grade z ∧
      (C.channel j).1 = X.grade x ∧ (C.channel j).2.1 = (C.channel i).2.2) :
    (∑ p : Pair X (tensor Y Z), g p.x p.y.x p.y.y p.y.i p.i) =
      ∑ x, ∑ y, ∑ z, ∑ i, ∑ j, g x y z i j := by
  let e := fun p : Pair X (tensor Y Z) => (p.x, p.y.x, p.y.y, p.y.i, p.i)
  have hinj : Function.Injective e := by
    intro p q he
    simp only [e, Prod.mk.injEq] at he
    exact Pair.ext he.1 (Pair.ext he.2.1 he.2.2.1 he.2.2.2.1) he.2.2.2.2
  simp_rw [← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective e hinj
    (fun p => g p.x p.y.x p.y.y p.y.i p.i) (fun q => g q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    ?_ (fun _ => rfl)
  rintro ⟨x, y, z, i, j⟩ hout
  by_contra he
  obtain ⟨hl, hr, h1, h2⟩ := h x y z i j he
  exact hout ⟨⟨x, ⟨y, z, i, hl, hr⟩, j, h1, h2⟩, rfl⟩

theorem f_labels {i j k l : C.Index} (h : C.f i j k l ≠ 0) :
    (C.channel i).1 = (C.channel l).1 ∧
    (C.channel i).2.1 = (C.channel k).1 ∧
    (C.channel j).2.1 = (C.channel k).2.1 ∧
    (C.channel j).1 = (C.channel i).2.2 ∧
    (C.channel l).2.1 = (C.channel k).2.2 ∧
    (C.channel j).2.2 = (C.channel l).2.2 := by
  obtain ⟨a,b,c,d,e,f,hi,hj,hk,hl⟩ := C.f_support h
  simp [hi,hj,hk,hl]

end UMTC.Model
