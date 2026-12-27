module

public import UMTC.Foundation.Local
public import UMTC.Foundation.LawEntries
public import UMTC.Ambient.Unitary

/-!
# The two tree bases of the realized triple product

The comparison for a tensor product of sums is determined on a pair
of summands by its comparison for simple strands. Applying this twice
identifies the two trees of splittings with the respective sum inclusions.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

private def localPair {K : UMTC.Category} {X Y : Model.Obj K} (p : Pair X Y) :
    Pair (simple K (X.grade p.x)) (simple K (Y.grade p.y)) :=
  ⟨(), (), p.i, p.left, p.right⟩

private theorem local_incl {K : UMTC.Category} {X Y : Model.Obj K} (p : Pair X Y) :
    Model.incl (tensor (simple K (X.grade p.x)) (simple K (Y.grade p.y))) (localPair p) ≫
      (Model.incl X p.x ⊗ₘ Model.incl Y p.y) = Model.incl (tensor X Y) p := by
  apply Model.hom_ext
  intro i q
  change entry (_ ≫ tensorMap (Model.incl X p.x) (Model.incl Y p.y)) i q = _
  simp only [entry_comp, entry_incl, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq,
    entry_tensorMap]
  change (if p.i = q.i then if p.x = q.x then if p.y = q.y then (1 : ℂ) else 0 else 0
    else 0) = if p = q then 1 else 0
  simp only [← ite_and, Pair.ext_iff, and_comm, and_assoc]

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)
  (f : B.fusion.FM) (r : B.fusion.RM) (h : (M.data f r).Coherence (M.duality f r))

local notation "C" => M.system f r h
local notation "P" => M.bases f r h

theorem v_J (X Y : Model.Obj C) (p : Pair X Y) :
    B.v (X.grade p.x) (Y.grade p.y) (A.c p.i) p.i ≫
      (B.incl X.grade p.x ⊗ₘ B.incl Y.grade p.y) ≫ (P).frame.J X Y =
      B.incl (tensor X Y).grade p := by
  let a := X.grade p.x
  let b := Y.grade p.y
  have hs : (B.incl X.grade p.x ⊗ₘ B.incl Y.grade p.y) = (P).frame.source X Y p.x p.y := by
    rw [Ambient.Frame.source, M.frame_incl, M.frame_incl]
    rfl
  erw [hs, Ambient.Frame.source_J, ← CategoryTheory.Category.assoc]
  have hv := M.v_mu f r h a b (localPair p)
  erw [hv, ← M.frame_incl f r h (tensor (simple C a) (simple C b)), Ambient.Frame.target,
    ← Functor.map_comp, local_incl]
  exact M.frame_incl f r h (tensor X Y) p

private theorem incl_single (a : A.Label) (i : (simple C a).ι) :
    B.incl (simple C a).grade i = 𝟙 (A.S a) := by
  rw [Subsingleton.elim i ()]
  exact B.singleton a

variable (a b c : A.Label)

local notation "X" => simple C a
local notation "Y" => simple C b
local notation "Z" => simple C c

theorem ls_compare (p : Pair (tensor X Y) Z) :
    B.ls a b c (A.c p.i) (A.c p.x.i) p.x.i p.i ≫
      (P).μ a b ▷ A.S c ≫ (P).frame.J (tensor X Y) Z =
      B.incl (tensor (tensor X Y) Z).grade p := by
  have hv := M.v_J f r h (tensor X Y) Z p
  erw [incl_single, tensorHom_id] at hv
  erw [ls, CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc
    (B.v a b (A.c p.x.i) p.x.i ▷ A.S c), ← comp_whiskerRight, M.v_mu f r h a b p.x]
  exact hv

theorem rs_compare (q : Pair X (tensor Y Z)) :
    B.rs a b c (A.c q.i) (A.c q.y.i) q.y.i q.i ≫
      A.S a ◁ (P).μ b c ≫ (P).frame.J X (tensor Y Z) =
      B.incl (tensor X (tensor Y Z)).grade q := by
  have hv := M.v_J f r h X (tensor Y Z) q
  erw [incl_single, id_tensorHom] at hv
  erw [rs, CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc
    (A.S a ◁ B.v b c (A.c q.y.i) q.y.i), ← whiskerLeft_comp, M.v_mu f r h b c q.y]
  exact hv

end UMTC.Foundation.Raw.Basis.Duality.Modular
