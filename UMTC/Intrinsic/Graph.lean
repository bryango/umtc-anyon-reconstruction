module

public import UMTC.Intrinsic.Bases
public import UMTC.Intrinsic.Trace
public import UMTC.Calculus.Cable

/-!
# Closed graphs of fusion vertices

Compose the given splittings with the braiding or associator of the category.
The ribbon trace closes the output strand of each graph.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

/-- A splitting into the left-associated product via the intermediate charge e. -/
def leftSplit (a b c d e : C.system.Label) (i j : C.system.Index) :
    C.strand d ⟶ (C.strand a ⊗ C.strand b) ⊗ C.strand c :=
  C.splitting e c d j ≫ C.splitting a b e i ▷ C.strand c

/-- A splitting into the right-associated product via the intermediate charge f. -/
def rightSplit (a b c d f : C.system.Label) (i j : C.system.Index) :
    C.strand d ⟶ C.strand a ⊗ (C.strand b ⊗ C.strand c) :=
  C.splitting a f d j ≫ C.strand a ◁ C.splitting b c f i

/-- The metric, braiding and associator graphs with their output strands closed. -/
def graphValue : (t : Block C.system.Label) → Tensor C.system.Index t.arity t.arity
  | .metric a b c, i, j =>
    C.qtrace (C.splitting a b c (i (0 : Fin 1)) ≫
      dagger (C.splitting a b c (j (0 : Fin 1))))
  | .braid a b c, i, j =>
    C.qtrace (C.splitting a b c (i (0 : Fin 1)) ≫
      (β_ (C.strand a) (C.strand b)).hom ≫ dagger (C.splitting b a c (j (0 : Fin 1))))
  | .assoc a b c d e f, i, j =>
    C.qtrace (C.leftSplit a b c d e (i (0 : Fin 2)) (i (1 : Fin 2)) ≫
      (α_ (C.strand a) (C.strand b) (C.strand c)).hom ≫
      dagger (C.rightSplit a b c d f (j (0 : Fin 2)) (j (1 : Fin 2))))

/-- Values of the closed graphs under one common assignment of the marked colors. -/
def graphAt {A : Type} (ρ : A → C.system.Label) : (Block.sig A).Family C.system.Index
  | .metric a b c => C.graphValue (.metric (ρ a) (ρ b) (ρ c))
  | .braid a b c => C.graphValue (.braid (ρ a) (ρ b) (ρ c))
  | .assoc a b c d e f => C.graphValue (.assoc (ρ a) (ρ b) (ρ c) (ρ d) (ρ e) (ρ f))

end UMTC.PresentedCategory
