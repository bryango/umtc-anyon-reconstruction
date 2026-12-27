module

public import UMTC.Foundation.Bases
public import UMTC.Calculus.Definitions
import UMTC.Foundation.LawEntries

/-!
# Realizing the unit constraints and twist

The tensor comparison takes each chosen splitting to a coordinate
inclusion. In particular the vacuum splittings give the inverse unitors.
The twist is the scalar action on a simple object.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

private theorem split_as_incl {K : UMTC.Category} {a b : K.Label}
    (p : Pair (simple K a) (simple K b)) :
    splitMap K a b (K.channel p.i).2.2 p.i = Model.incl (Model.tensor (simple K a) (simple K b)) p := by
  apply hom_ext
  intro x q
  rw [entry_splitMap, entry_incl]
  have he : q.i = p.i ↔ p = q := by
    constructor
    · intro h
      exact Pair.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) h.symm
    · rintro rfl
      rfl
  simp only [and_true, he]

private theorem split_left (K : UMTC.Category) (a : K.Label) :
    splitMap K K.unit a a (K.duality.left a) ≫ leftMap (simple K a) = 𝟙 _ := by
  apply simple_ext
  rw [entry_comp, ← (leftEquiv (simple K a)).symm.sum_comp, Fintype.sum_unique]
  erw [entry_splitMap,
    ite_eq_left ⟨rfl, congrArg (fun t => t.2.2) (K.coherent.left a)⟩, one_mul]
  rfl

private theorem split_right (K : UMTC.Category) (a : K.Label) :
    splitMap K a K.unit a (K.duality.right a) ≫ rightMap (simple K a) = 𝟙 _ := by
  apply simple_ext
  rw [entry_comp, ← (rightEquiv (simple K a)).symm.sum_comp, Fintype.sum_unique]
  erw [entry_splitMap,
    ite_eq_left ⟨rfl, congrArg (fun t => t.2.2) (K.coherent.right a)⟩, one_mul]
  rfl

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)
  (f : B.fusion.FM) (r : B.fusion.RM) (h : (M.data f r).Coherence (M.duality f r))

local notation "C" => M.system f r h
local notation "P" => M.bases f r h

/-- Splittings with valid labels are carried to the corresponding summand inclusions. -/
@[reassoc] theorem v_mu_split {a b c : A.Label} {i : A.Index} (hi : A.ch i = (a,b,c)) :
    B.v a b c i ≫ (P).μ a b = (P).frame.F.map (splitMap C a b c i) := by
  have hc : A.c i = c := congrArg (fun t => t.2.2) hi
  subst c
  let X := Model.tensor (simple C a) (simple C b)
  let p : Pair (simple C a) (simple C b) :=
    ⟨(), (), i, congrArg Prod.fst hi, congrArg (fun t => t.2.1) hi⟩
  change B.v a b (A.c p.i) p.i ≫ (P).μ a b = (P).frame.F.map (splitMap C a b ((C).channel p.i).2.2 p.i)
  erw [M.v_mu f r h a b p, split_as_incl]
  exact (M.frame_incl f r h X p).symm

theorem law_left (a : A.Label) :
    (P).frame.ε ▷ (P).frame.F.obj (simple C a) ≫ (P).frame.μ (C).unit a ≫
      (P).frame.F.map (λ_ (simple C a)).hom = (λ_ ((P).frame.F.obj (simple C a))).hom := by
  change B.ε ▷ A.S a ≫ (P).μ A.unit a ≫ (P).frame.F.map (leftMap (simple C a)) = (λ_ (A.S a)).hom
  erw [← cancel_epi (λ_ (A.S a)).inv, ← Category.assoc, ← B.left_v,
    M.v_mu_split_assoc f r h (B.left_ch a), ← (P).frame.F.map_comp, split_left,
    (P).frame.F.map_id, Iso.inv_hom_id]
  rfl

theorem law_right (a : A.Label) :
    (P).frame.F.obj (simple C a) ◁ (P).frame.ε ≫ (P).frame.μ a (C).unit ≫
      (P).frame.F.map (ρ_ (simple C a)).hom = (ρ_ ((P).frame.F.obj (simple C a))).hom := by
  change A.S a ◁ B.ε ≫ (P).μ a A.unit ≫ (P).frame.F.map (rightMap (simple C a)) = (ρ_ (A.S a)).hom
  erw [← cancel_epi (ρ_ (A.S a)).inv, ← Category.assoc, ← B.right_v,
    M.v_mu_split_assoc f r h (B.right_ch a), ← (P).frame.F.map_comp, split_right,
    (P).frame.F.map_id, Iso.inv_hom_id]
  rfl

theorem law_twist (a : A.Label) :
    (P).frame.F.map (twistMap (simple C a)) =
      BalancedCategory.twist.hom.app ((P).frame.F.obj (simple C a)) := by
  have ht : twistMap (simple C a) = M.twist a • 𝟙 (simple C a) := by
    apply simple_ext
    rw [entry_twistMap, entry_smul, entry_id, ite_eq_left rfl, ite_eq_left rfl, mul_one]
    rfl
  rw [ht, (P).frame.F.map_smul, (P).frame.F.map_id]
  exact (M.twist_hom a).symm

end UMTC.Foundation.Raw.Basis.Duality.Modular
