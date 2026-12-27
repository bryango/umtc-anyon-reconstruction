module

public import UMTC.Extraction.Definitions
public import UMTC.Model.Summands
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The functor on simple labels and their orthogonal sums

A linear dagger equivalence sends a simple to a single summand.
Its action on the inclusions of summands therefore supplies an orthonormal
basis of each image object. In these bases the functor acts on labels alone.
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C B : UMTC.Category} {X Y : Obj C}

namespace RibbonEquivalence

variable (E : RibbonEquivalence C B)

private theorem simple_nonempty (a : C.Label) : Nonempty (E.F.obj (simple C a)).ι := by
  by_contra! he
  have hm : E.F.map (𝟙 (simple C a)) = E.F.map (0 : simple C a ⟶ simple C a) := by
    apply hom_ext
    exact fun i => isEmptyElim i
  have hu := congrArg (fun f : simple C a ⟶ simple C a => entry f default default) (E.F.map_injective hm)
  simp at hu

private theorem simple_scalar_image {a : C.Label}
    (f : E.F.obj (simple C a) ⟶ E.F.obj (simple C a)) :
    ∃ z : ℂ, f = z • 𝟙 (E.F.obj (simple C a)) := by
  obtain ⟨g, rfl⟩ := E.F.map_surjective f
  refine ⟨entry g default default, ?_⟩
  exact (congrArg E.F.map (simple_scalar g)).trans (by rw [E.F.map_smul, E.F.map_id])

private theorem simple_subsingleton (a : C.Label) : Subsingleton (E.F.obj (simple C a)).ι := by
  constructor
  intro i j
  by_contra h
  let p := dagger (incl (E.F.obj (simple C a)) i) ≫ incl (E.F.obj (simple C a)) i
  obtain ⟨z, hz⟩ := E.simple_scalar_image p
  have hx := congrArg (fun f => entry f i i) hz
  have hy := congrArg (fun f => entry f j j) hz
  simp [p, entry_comp, entry_incl, h] at hx hy
  exact one_ne_zero (hx.trans hy.symm)

/-- The unique summand of the image of a simple. -/
private def point (a : C.Label) : (E.F.obj (simple C a)).ι :=
  Classical.choice (E.simple_nonempty a)

private def grade (a : C.Label) : B.Label :=
  (E.F.obj (simple C a)).grade (E.point a)

private theorem image_entry {a b : C.Label} (f : simple C a ⟶ simple C b) :
    entry (E.F.map f) (E.point a) (E.point b) = entry f default default := by
  by_cases h : a = b
  · subst b
    have he := congrArg E.F.map (simple_scalar f)
    rw [he, E.F.map_smul, E.F.map_id]
    simp
  · simp [simple_zero h f]

private theorem grade_injective : Function.Injective E.grade := by
  intro a b hab
  let f : E.F.obj (simple C a) ⟶ E.F.obj (simple C b) :=
    mkHom (fun _ _ => 1) (fun i j _ => by
      rw [(E.simple_subsingleton a).elim i (E.point a),
        (E.simple_subsingleton b).elim j (E.point b)]
      exact hab)
  obtain ⟨g, hg⟩ := E.F.map_surjective f
  have hv := E.image_entry g
  rw [hg] at hv
  refine support (f := g) (x := default) (y := default) ?_
  rw [← hv]
  exact one_ne_zero

/-- Matrix coefficients of the images of the coordinate inclusions. -/
private def row (X : Obj C) (x : X.ι) (u : (E.F.obj X).ι) : ℂ :=
  entry (E.F.map (incl X x)) (E.point (X.grade x)) u

private theorem row_grade (x : X.ι) (u : (E.F.obj X).ι) (h : E.row X x u ≠ 0) :
    E.grade (X.grade x) = (E.F.obj X).grade u :=
  support (f := E.F.map (incl X x)) (x := E.point (X.grade x)) (y := u) h

private theorem row_complete (X : Obj C) (u v : (E.F.obj X).ι) :
    (∑ x : X.ι, star (E.row X x u) * E.row X x v) = entry (𝟙 (E.F.obj X)) u v := by
  have h := congrArg E.F.map (resolution X)
  rw [E.F.map_id, E.F.map_sum] at h
  rw [← h, entry_univ_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  let t := X.grade x
  let _ : Unique (E.F.obj (simple C t)).ι := ⟨⟨E.point t⟩,
    fun i => (E.simple_subsingleton t).elim i _⟩
  rw [E.F.map_comp, E.F.map_dagger, entry_comp, Fintype.sum_unique, entry_dagger]
  rfl

private theorem grade_surjective : Function.Surjective E.grade := by
  intro b
  let X := E.F.objPreimage (simple B b)
  let e : E.F.obj X ≅ simple B b := E.F.objObjPreimageIso (simple B b)
  have ht : entry (e.inv ≫ e.hom) default default ≠ 0 := by rw [e.inv_hom_id]; simp
  rw [entry_comp] at ht
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have h : (∑ x : X.ι, star (E.row X x u) * E.row X x u) ≠ 0 := by
    rw [E.row_complete, entry_id, ite_eq_left rfl]
    exact one_ne_zero
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨X.grade x, (E.row_grade x u (right_ne_zero_of_mul hx)).trans
    (support (right_ne_zero_of_mul hu))⟩

private def labelEquiv : C.Label ≃ B.Label :=
  Equiv.ofBijective E.grade ⟨E.grade_injective, E.grade_surjective⟩

private def basis (X : Obj C) : (regrade E.labelEquiv).obj X ⟶ E.F.obj X :=
  mkHom (E.row X) E.row_grade

private theorem basis_conjugate (f : X ⟶ Y) :
    E.basis X ≫ E.F.map f ≫ dagger (E.basis Y) = (regrade E.labelEquiv).map f := by
  apply hom_ext
  intro x y
  have h := E.image_entry (incl X x ≫ f ≫ dagger (incl Y y))
  rw [E.F.map_comp, E.F.map_comp, E.F.map_dagger, extract_entry f x y] at h
  simp only [entry_comp, entry_dagger] at h
  simp only [entry_comp, entry_dagger]
  exact h

private theorem basis_unitary (X : Obj C) : IsUnitary (E.basis X) := by
  rw [isUnitary_iff]
  constructor
  · simpa using E.basis_conjugate (𝟙 X)
  · apply hom_ext
    intro u v
    simp only [entry_comp, entry_dagger]
    exact E.row_complete X u v

private theorem basis_naturality (f : X ⟶ Y) :
    (regrade E.labelEquiv).map f ≫ E.basis Y = E.basis X ≫ E.F.map f := by
  rw [← E.basis_conjugate, CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
    ((isUnitary_iff _).mp (E.basis_unitary Y)).2, CategoryTheory.Category.comp_id]

/-- The equivalence acts on sums by relabeling, up to a unitary natural isomorphism. -/
def alignment : Alignment E where
  label := E.labelEquiv
  η := NatIso.ofComponents (fun X => unitaryIso (E.basis_unitary X)) (fun f => E.basis_naturality f)
  unitary := E.basis_unitary

end RibbonEquivalence

end UMTC.Model
