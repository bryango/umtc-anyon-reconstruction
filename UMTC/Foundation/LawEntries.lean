module

public import UMTC.Foundation.Bases
public import UMTC.Ambient.Sums

/-!
# Recognizing diagrams by their simple matrix entries

Let two unitary comparisons identify the chosen splittings with ordinary
sum inclusions. An arrow intertwines these comparisons precisely when its
matrix entries, computed with the splittings, have the specified values.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)
  (f : B.fusion.FM) (r : B.fusion.RM) (h : (M.data f r).Coherence (M.duality f r))

local notation "C" => M.system f r h

private theorem scalar_entry {Z T : A.Carrier} {a b : A.Label}
    (n : Z ⟶ T) (l : A.S a ⟶ Z) (w : ∀ d : A.Label, A.S d ⟶ T)
    (z : ℂ) (e : a = b) (he : l ≫ n ≫ dagger (w a) = z • 𝟙 (A.S a)) :
    (M.sums f r h).scalar a b z = l ≫ n ≫ dagger (w b) := by
  subst b
  rw [he]
  exact (M.sums f r h).scalar_self a z

/-- Test a diagram on all pairs of simple summands with the same output label. -/
theorem law_of_entries {X Y : Model.Obj C} {Z T : A.Carrier}
    (u : Z ⟶ A.T X.ι X.grade) (v : T ⟶ A.T Y.ι Y.grade)
    (m : X ⟶ Y) (n : Z ⟶ T) (hu : IsUnitary u) (hv : IsUnitary v)
    (L : X.ι → ∀ d : A.Label, A.S d ⟶ Z) (R : Y.ι → ∀ d : A.Label, A.S d ⟶ T)
    (hl : ∀ p, L p (X.grade p) ≫ u = B.incl X.grade p)
    (hr : ∀ q, R q (Y.grade q) ≫ v = B.incl Y.grade q)
    (he : ∀ p q, X.grade p = Y.grade q →
      L p (X.grade p) ≫ n ≫ dagger (R q (X.grade p)) = entry m p q • 𝟙 (A.S (X.grade p))) :
    u ≫ (M.bases f r h).frame.F.map m = n ≫ v := by
  have hm : (M.sums f r h).map m = dagger u ≫ n ≫ v := by
    apply (M.sums f r h).ext
    intro p q
    by_cases e : X.grade p = Y.grade q
    · rw [(M.sums f r h).extract]
      change (M.sums f r h).scalar (X.grade p) (Y.grade q) (entry m p q) =
        B.incl X.grade p ≫ (dagger u ≫ n ≫ v) ≫ dagger (B.incl Y.grade q)
      rw [← hl p, ← hr q, dagger_comp, CategoryTheory.Category.assoc,
        CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
        hu.hom_dagger_id_assoc, hv.hom_dagger_id_assoc]
      exact M.scalar_entry f r h n _ (R q) _ e (he p q e)
    · exact (B.disjoint e _).trans (B.disjoint e _).symm
  change u ≫ (M.sums f r h).map m = n ≫ v
  rw [hm, hu.hom_dagger_id_assoc]

/-- The additive realization sends a coordinate inclusion to the given one. -/
theorem frame_incl (X : Model.Obj C) (p : X.ι) :
    (M.bases f r h).frame.F.map (Model.incl X p) = B.incl X.grade p := by
  have e := (M.sums f r h).map_incl X p
  change B.incl (fun _ : Unit => X.grade p) () ≫
    (M.bases f r h).frame.F.map (Model.incl X p) = B.incl X.grade p at e
  erw [B.singleton, CategoryTheory.Category.id_comp] at e
  exact e

end UMTC.Foundation.Raw.Basis.Duality.Modular
