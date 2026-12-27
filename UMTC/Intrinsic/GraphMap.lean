module

public import UMTC.Intrinsic.Graph
public import UMTC.Intrinsic.Comparison
import UMTC.Intrinsic.TraceMap

/-!
# Transport of closed graphs

Inserting the comparison maps along either fusion tree takes it to the image
of the corresponding coordinate tree. The two comparison maps cancel at the
adjoint vertex after moving past the braiding or associator.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open CategoryTheory.Functor.LaxMonoidal
open UMTC.Model

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

private theorem leftSplit_map (a b c d e : C.system.Label) (i j : C.system.Index) :
    C.leftSplit a b c d e i j ≫
      (C.bases.μ a b ▷ C.strand c ≫
        μ C.realization.F (simple C.system a ⊗ simple C.system b) (simple C.system c)) =
      C.realization.F.map (Model.leftSplit C.system a b c d e i j) := by
  erw [leftSplit, CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc
      (C.splitting a b e i ▷ C.strand c), ← comp_whiskerRight, C.splitting_μ,
    μ_natural_left, C.μ_simple, C.splitting_μ_assoc, ← Functor.map_comp]
  rfl

private theorem rightSplit_map (a b c d f : C.system.Label) (i j : C.system.Index) :
    C.rightSplit a b c d f i j ≫
      (C.strand a ◁ C.bases.μ b c ≫
        μ C.realization.F (simple C.system a) (simple C.system b ⊗ simple C.system c)) =
      C.realization.F.map (Model.rightSplit C.system a b c d f i j) := by
  erw [rightSplit, CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc
      (C.strand a ◁ C.splitting b c f i), ← whiskerLeft_comp, C.splitting_μ,
    μ_natural_right C.realization.F (simple C.system a) (splitMap C.system b c f i),
    C.μ_simple, C.splitting_μ_assoc, ← Functor.map_comp]
  rfl

private theorem closed_map {X Y Z : Model.Obj C.system} {Y' Z' : C.Carrier}
    {l : X ⟶ Y} {r : X ⟶ Z} {g : Y ⟶ Z}
    {l' : C.realization.F.obj X ⟶ Y'} {r' : C.realization.F.obj X ⟶ Z'} {g' : Y' ⟶ Z'}
    {u : Y' ⟶ C.realization.F.obj Y} {v : Z' ⟶ C.realization.F.obj Z}
    (hl : l' ≫ u = C.realization.F.map l)
    (hr : r' ≫ v = C.realization.F.map r) (hv : IsUnitary v)
    (hg : u ≫ C.realization.F.map g = g' ≫ v) :
    C.qtrace (l' ≫ g' ≫ dagger r') = Model.qtrace (l ≫ g ≫ dagger r) := by
  rw [← C.qtrace_map, Functor.map_comp, Functor.map_comp, Functor.map_dagger,
    ← hl, ← hr, dagger_comp, CategoryTheory.Category.assoc,
    ← CategoryTheory.Category.assoc u, hg, CategoryTheory.Category.assoc,
    hv.hom_dagger_id_assoc]

theorem graphValue_eq (t : Block C.system.Label) :
    C.graphValue t = Model.graphValue C.system t := by
  funext i j
  cases t with
  | metric a b c =>
    erw [graphValue, Model.graphValue, ← C.qtrace_map, Functor.map_comp, Functor.map_dagger,
      ← C.splitting_μ, ← C.splitting_μ, dagger_comp (C.splitting a b c (j (0 : Fin 1)))
        (C.bases.μ a b), CategoryTheory.Category.assoc (C.splitting a b c (i (0 : Fin 1)))
        (C.bases.μ a b),
      (C.bases.μ_unitary a b).hom_dagger_id_assoc]
    rfl
  | braid a b c =>
    exact C.closed_map (C.splitting_μ a b c (i (0 : Fin 1)))
      (C.splitting_μ b a c (j (0 : Fin 1))) (C.bases.μ_unitary b a) (C.laws.braid a b)
  | assoc a b c d e f =>
    refine C.closed_map (C.leftSplit_map a b c d e (i (0 : Fin 2)) (i (1 : Fin 2)))
      (C.rightSplit_map a b c d f (j (0 : Fin 2)) (j (1 : Fin 2))) ?_ ?_
    · exact ((C.bases.μ_unitary b c).whiskerLeft (C.strand a)).comp
        (C.bases.frame.J_unitary (simple C.system a) (simple C.system b ⊗ simple C.system c))
    · erw [CategoryTheory.Category.assoc]
      exact C.laws.assoc a b c

/-- Evaluation in the given ribbon category agrees with evaluation in fusion coordinates. -/
theorem graphAt_eq {A : Type} (ρ : A → C.system.Label) :
    C.graphAt ρ = Model.graphAt C.system ρ := by
  funext t
  cases t <;> simp only [graphAt, Model.graphAt, graphValue_eq] <;> rfl

end UMTC.PresentedCategory
