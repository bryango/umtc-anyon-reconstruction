module

public import UMTC.Intrinsic.Bases
public import UMTC.Calculus.Cable

/-!
# Separated coupons in the given category

Use the chosen simple representative of a dual strand. The standard cup
is the vacuum splitting multiplied by the square root of the quantum dimension.
The tensorator expresses a cable in the chosen orthogonal sum coordinates.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

/-- The vacuum vector in the product of a simple and its dual. -/
def cup (a : C.system.Label) : 𝟙_ C.Carrier ⟶
    C.strand a ⊗ C.strand (C.system.duality.dual a) :=
  Model.rootDim C.system a • (C.bases.ε ≫
    C.splitting a (C.system.duality.dual a) C.system.unit (C.system.duality.cup a))

/-- The two ends of the cut band in the orthogonal sum basis. -/
def bandCup (a : C.system.Label) : 𝟙_ C.Carrier ⟶ C.bases.T (Model.two C.system a a) :=
  C.cup a ≫ C.bases.μ a (C.system.duality.dual a)

/-- Bend the input of a splitting to obtain a vacuum vector on the triple cable. -/
def bent (a b c : C.system.Label) (i : C.system.Index) :
    𝟙_ C.Carrier ⟶ C.bases.T (Model.three C.system a b c) :=
  let X := Model.simple C.system a
  let Y := Model.simple C.system b
  let Z := Model.dual (Model.simple C.system c)
  C.cup c ≫ C.splitting a b c i ▷ C.bases.T Z ≫
    C.bases.μ a b ▷ C.bases.T Z ≫ C.bases.frame.J (X ⊗ Y) Z

/-- Insert separated ends into a band or tube and arbitrary coupons into the trace cables. -/
def insert {A : Type} (ρ : A → C.system.Label) (k : Cable A) :
    k.Decoration C.system ρ → (C.bases.T (k.obj C.system ρ) ⟶ C.bases.T (k.obj C.system ρ)) :=
  match k with
  | .band a => fun _ => dagger (C.bandCup (ρ a)) ≫ C.bandCup (ρ a)
  | .tube (a,b,c) => fun i => dagger (C.bent (ρ a) (ρ b) (ρ c) i) ≫ C.bent (ρ a) (ρ b) (ρ c) i
  | .one _ => fun f => C.bases.toSums.functor.map f
  | .pair .. => fun f => C.bases.toSums.functor.map f
  | .triple .. => fun f => C.bases.toSums.functor.map f

end UMTC.PresentedCategory
