module

public import UMTC.Foundation.Simple

/-!
# Fusion coefficients on simple strands

Restrict a splitting of the generator to its source summand.
Naturality carries the inclusions of the tensor factors through the
associator or the braiding. Their adjoints then cancel the inclusions,
leaving the coefficient as a scalar endomorphism of the output simple.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti

namespace UMTC.Foundation.Raw.Basis

variable {A : Raw} (B : A.Basis)

/-- A splitting into the left-associated triple via the intermediate label e. -/
def ls (a b c d e : A.Label) (i j : A.Index) :
    A.S d ⟶ (A.S a ⊗ A.S b) ⊗ A.S c :=
  B.v e c d j ≫ B.v a b e i ▷ A.S c

/-- A splitting into the right-associated triple via the intermediate label g. -/
def rs (a b c d g : A.Label) (k l : A.Index) :
    A.S d ⟶ A.S a ⊗ (A.S b ⊗ A.S c) :=
  B.v a g d l ≫ A.S a ◁ B.v b c g k

private def vertex (i : A.Index) (t : Channel A.Label) : A.G ⟶ A.G ⊗ A.G :=
  dagger (B.j t.2.2) ≫ B.v t.1 t.2.1 t.2.2 i ≫ (B.j t.1 ⊗ₘ B.j t.2.1)

@[reassoc] theorem jV_of_ch {a b c : A.Label} {i : A.Index} (hi : A.ch i = (a,b,c)) :
    B.j c ≫ B.V i = B.v a b c i ≫ (B.j a ⊗ₘ B.j b) := by
  change B.j c ≫ B.vertex i (A.ch i) = _
  rw [hi, vertex, B.jj_assoc]

theorem jL_of_ch {a b c d e : A.Label} {i j : A.Index}
    (hi : A.ch i = (a,b,e)) (hj : A.ch j = (e,c,d)) :
    B.j d ≫ B.fusion.L i j = B.ls a b c d e i j ≫ ((B.j a ⊗ₘ B.j b) ⊗ₘ B.j c) := by
  change B.j d ≫ B.V j ≫ B.V i ▷ A.G = _
  rw [B.jV_of_ch_assoc hj, tensorHom_comp_whiskerRight, B.jV_of_ch hi, ls,
    CategoryTheory.Category.assoc, whiskerRight_comp_tensorHom]

theorem jR_of_ch {a b c d g : A.Label} {k l : A.Index}
    (hk : A.ch k = (b,c,g)) (hl : A.ch l = (a,g,d)) :
    B.j d ≫ B.fusion.R k l = B.rs a b c d g k l ≫ (B.j a ⊗ₘ (B.j b ⊗ₘ B.j c)) := by
  change B.j d ≫ B.V l ≫ A.G ◁ B.V k = _
  rw [B.jV_of_ch_assoc hl, tensorHom_comp_whiskerLeft, B.jV_of_ch hk, rs,
    CategoryTheory.Category.assoc, whiskerLeft_comp_tensorHom]

private theorem compress {X Y X' Y' : A.Carrier} {d : A.Label} {z : ℂ}
    {u : A.G ⟶ X} {v : A.G ⟶ Y} {m : X ⟶ Y}
    {u' : A.S d ⟶ X'} {v' : A.S d ⟶ Y'} {m' : X' ⟶ Y'} {x : X' ⟶ X} {y : Y' ⟶ Y}
    (he : u ≫ m ≫ dagger v = z • B.P d) (hu : B.j d ≫ u = u' ≫ x)
    (hv : B.j d ≫ v = v' ≫ y) (hm : x ≫ m = m' ≫ y) (hy : y ≫ dagger y = 𝟙 _) :
    u' ≫ m' ≫ dagger v' = z • 𝟙 (A.S d) := by
  have hvd := congrArg dagger hv
  rw [dagger_comp, dagger_comp] at hvd
  have h := congrArg (fun w => B.j d ≫ w ≫ dagger (B.j d)) he
  rw [CategoryTheory.Category.assoc u, CategoryTheory.Category.assoc m, hvd,
    ← CategoryTheory.Category.assoc, hu, CategoryTheory.Category.assoc,
    ← CategoryTheory.Category.assoc x, hm, CategoryTheory.Category.assoc m',
    ← CategoryTheory.Category.assoc y, hy, CategoryTheory.Category.id_comp,
    Linear.smul_comp, Linear.comp_smul, P, CategoryTheory.Category.assoc,
    B.jj, CategoryTheory.Category.comp_id, B.jj] at h
  exact h

theorem localF {f : B.fusion.FM} (hf : B.fusion.FEntries f)
    (a b c d e g : A.Label) (i j k l : A.Index)
    (hi : A.ch i = (a,b,e)) (hj : A.ch j = (e,c,d))
    (hk : A.ch k = (b,c,g)) (hl : A.ch l = (a,g,d)) :
    B.ls a b c d e i j ≫ (α_ (A.S a) (A.S b) (A.S c)).hom ≫ dagger (B.rs a b c d g k l) =
      f i j k l • 𝟙 (A.S d) := by
  have he : B.fusion.L i j ≫ (α_ A.G A.G A.G).hom ≫ dagger (B.fusion.R k l) =
      f i j k l • B.P (A.c j) := hf i j k l
  rw [show A.c j = d from congrArg (fun t => t.2.2) hj] at he
  refine B.compress he (B.jL_of_ch hi hj) (B.jR_of_ch hk hl)
    (associator_naturality (B.j a) (B.j b) (B.j c)) ?_
  have hy : (B.j a ⊗ₘ (B.j b ⊗ₘ B.j c)) ≫ dagger (B.j a ⊗ₘ (B.j b ⊗ₘ B.j c)) = 𝟙 _ := by
    simp only [dagger_tensorHom, tensorHom_comp_tensorHom, B.jj, id_tensorHom_id]
  exact hy

theorem localR {r : B.fusion.RM} (hr : B.fusion.REntries r)
    (a b c : A.Label) (i j : A.Index) (hi : A.ch i = (a,b,c)) (hj : A.ch j = (b,a,c)) :
    B.v a b c i ≫ (β_ (A.S a) (A.S b)).hom ≫ dagger (B.v b a c j) = r i j • 𝟙 (A.S c) := by
  have he : B.V i ≫ (β_ A.G A.G).hom ≫ dagger (B.V j) = r i j • B.P (A.c i) := hr i j
  rw [show A.c i = c from congrArg (fun t => t.2.2) hi] at he
  refine B.compress he (B.jV_of_ch hi) (B.jV_of_ch hj)
    (braiding_naturality (B.j a) (B.j b)) ?_
  simp only [dagger_tensorHom, tensorHom_comp_tensorHom, B.jj, id_tensorHom_id]

theorem localR_diag {r : B.fusion.RM} (hr : B.fusion.REntries r)
    (a : A.Label) (i : A.Index) (hi : A.a i = a) (hi' : A.b i = a) :
    B.v a a (A.c i) i ≫ (β_ (A.S a) (A.S a)).hom ≫ dagger (B.v a a (A.c i) i) =
      r i i • 𝟙 (A.S (A.c i)) := by
  have h : A.ch i = (a, a, A.c i) := Prod.ext hi (Prod.ext hi' rfl)
  exact B.localR hr a a (A.c i) i i h h

end UMTC.Foundation.Raw.Basis
