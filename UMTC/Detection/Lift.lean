module

public import UMTC.Detection.Named
public import UMTC.Detection.Swap

/-!
# Lifting an Artin word to a named tensor word

Use the same name on each strand throughout its length. The adjacent
crossing interchanges its two names while the other strands are spectators.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model

namespace UMTC.Detection

variable {A : Type} {n : ℕ}

/-- The two named words encode the same linear operator on the full comb. -/
def Lift (x y : Fin n → A) (F : ∀ C : UMTC.Category, Model.comb C n ⟶ Model.comb C n) : Prop :=
  ∃ g : Gate (named x) (named y), ∀ C : UMTC.Category,
    g.eval (fun _ => generator C) ≫ (iso C y).hom = (iso C x).hom ≫ F C

namespace Lift

variable {x y z : Fin n → A} {F G : ∀ C : UMTC.Category, Model.comb C n ⟶ Model.comb C n}

theorem refl (x : Fin n → A) : Lift x x (fun _ => 𝟙 _) := by
  refine ⟨.id _, fun C => ?_⟩
  rw [Gate.eval, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]

theorem trans (hf : Lift x y F) (hg : Lift y z G) :
    Lift x z (fun C => F C ≫ G C) := by
  obtain ⟨f,ef⟩ := hf
  obtain ⟨g,eg⟩ := hg
  refine ⟨f.seq g, fun C => ?_⟩
  rw [Gate.eval, CategoryTheory.Category.assoc, eg, ← CategoryTheory.Category.assoc, ef,
    CategoryTheory.Category.assoc]

theorem extend_right {u v : Fin (n+1) → A}
    (hf : Lift (Fin.init u) (Fin.init v) F) (he : v (Fin.last n) = u (Fin.last n)) :
    Lift u v (fun C => F C ▷ generator C) := by
  obtain ⟨f,ef⟩ := hf
  change ∃ g : Gate ((named (Fin.init u)).pair (.leaf (u (Fin.last n))))
      ((named (Fin.init v)).pair (.leaf (v (Fin.last n)))), ∀ C : UMTC.Category,
    g.eval (fun _ => generator C) ≫ (iso C (Fin.init v)).hom ▷ generator C =
      (iso C (Fin.init u)).hom ▷ generator C ≫ F C ▷ generator C
  rw [he]
  refine ⟨f.par (.id _), fun C => ?_⟩
  erw [Gate.eval, Gate.eval, tensorHom_id, ← comp_whiskerRight, ef, comp_whiskerRight]
  rfl

private def cross (X : Circuit.Tree A) (a b : A) (neg : Bool) :
    Gate ((X.pair (.leaf a)).pair (.leaf b)) ((X.pair (.leaf b)).pair (.leaf a)) :=
  let exchange := if neg then Gate.under (.leaf a) (.leaf b) else Gate.over (.leaf a) (.leaf b)
  (Gate.assoc X _ _).seq (((Gate.id X).par exchange).seq (.unassoc X _ _))

private theorem signed (X : Circuit.Tree A) (a b : A) (neg : Bool) (C : UMTC.Category) :
    (cross X a b neg).eval (fun _ => generator C) = signedBraid (X.full C) neg := by
  cases neg
  · rfl
  · let Y := X.full C
    let G := generator C
    change (α_ Y G G).hom ≫ Y ◁ (β_ G G).inv ≫ (α_ Y G G).inv =
      dagger ((α_ Y G G).hom ≫ Y ◁ (β_ G G).hom ≫ (α_ Y G G).inv)
    rw [dagger_comp, dagger_comp, dagger_associator_inv, dagger_associator_hom,
      dagger_whiskerLeft, CategoryTheory.Category.assoc]
    rfl

private theorem signed_naturality {C : UMTC.Category} {U V : Obj C}
    (f : U ⟶ V) (neg : Bool) :
    signedBraid U neg ≫ f ▷ generator C ▷ generator C =
      f ▷ generator C ▷ generator C ≫ signedBraid V neg := by
  let B := generator C
  have hh (v : B ⊗ B ⟶ B ⊗ B) :
      ((α_ U B B).hom ≫ U ◁ v ≫ (α_ U B B).inv) ≫ f ▷ B ▷ B =
        f ▷ B ▷ B ≫ (α_ V B B).hom ≫ V ◁ v ≫ (α_ V B B).inv := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
      ← associator_inv_naturality_left, whisker_exchange_assoc, ← associator_naturality_left_assoc]
  cases neg
  · exact hh (β_ B B).hom
  · change dagger ((α_ U B B).hom ≫ U ◁ (β_ B B).hom ≫ (α_ U B B).inv) ≫ f ▷ B ▷ B =
      f ▷ B ▷ B ≫ dagger ((α_ V B B).hom ≫ V ◁ (β_ B B).hom ≫ (α_ V B B).inv)
    simp only [dagger_comp, dagger_associator_inv, dagger_associator_hom,
      dagger_whiskerLeft, CategoryTheory.Category.assoc]
    have h := hh (β_ B B).inv
    simp only [CategoryTheory.Category.assoc] at h
    exact h

theorem last_pair (u v : Fin (n+2) → A) (neg : Bool)
    (hp : Fin.init (Fin.init v) = Fin.init (Fin.init u))
    (ha : Fin.init v (Fin.last n) = u (Fin.last (n+1)))
    (hb : v (Fin.last (n+1)) = Fin.init u (Fin.last n)) :
    Lift u v (fun C => signedBraid (Model.comb C n) neg) := by
  change ∃ g : Gate (((named (Fin.init (Fin.init u))).pair (.leaf (Fin.init u (Fin.last n)))).pair
      (.leaf (u (Fin.last (n+1))))) (((named (Fin.init (Fin.init v))).pair
      (.leaf (Fin.init v (Fin.last n)))).pair (.leaf (v (Fin.last (n+1))))),
      ∀ C : UMTC.Category,
        g.eval (fun _ => generator C) ≫ (iso C (Fin.init (Fin.init v))).hom ▷ generator C ▷
          generator C = (iso C (Fin.init (Fin.init u))).hom ▷ generator C ▷ generator C ≫
          signedBraid (Model.comb C n) neg
  rw [hp, ha, hb]
  refine ⟨cross _ _ _ neg, fun C => ?_⟩
  erw [signed]
  exact signed_naturality _ _

/-- Reading a crossing backwards determines its input names. -/
theorem crossing (g : Crossing n) (x : Fin n → A) :
    Lift (x ∘ g.swap) x (fun C => artin C g) := by
  rcases g with ⟨l,r,rfl,neg⟩
  induction r with
  | zero =>
    exact last_pair (x ∘ (last l neg).swap) x neg (init_init_last neg x).symm
      (last_last neg x).symm (init_last_last neg x).symm
  | succ r ih =>
    let g : Crossing (l+2+r) := ⟨l,r,rfl,neg⟩
    change Lift (x ∘ (extend g).swap) x (fun C => artin C g ▷ generator C)
    apply extend_right _ (last_extend g x).symm
    rw [init_extend]
    exact ih (Fin.init x)

theorem word (w : List (Crossing n)) (x : Fin n → A) :
    Lift (x ∘ Crossing.permutation w) x (fun C => braidMapWord C w) := by
  induction w with
  | nil => exact refl x
  | cons g w ih => exact (crossing g (x ∘ Crossing.permutation w)).trans ih

/-- Naming all strands of one cycle alike makes the tensor word close. -/
theorem closed (w : List (Crossing n)) (x : Crossing.Cycle w → A) :
    Lift (x ∘ Crossing.cycle w) (x ∘ Crossing.cycle w) (fun C => braidMapWord C w) := by
  have h := word w (x ∘ Crossing.cycle w)
  have he : (x ∘ Crossing.cycle w) ∘ Crossing.permutation w = x ∘ Crossing.cycle w := by
    funext i
    exact congrArg x (Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left)
  rw [he] at h
  exact h

end Lift

end UMTC.Detection
