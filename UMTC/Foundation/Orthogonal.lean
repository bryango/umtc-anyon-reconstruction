module

public import UMTC.Foundation.Simple

/-!
# The fusion operators of the generator

An isometric simple splitting extends by zero to the other summands.
The resulting partial isometries have mutually orthogonal images,
and their images exhaust the tensor square of the generator.
-/

public section

open CategoryTheory MonoidalCategory MonoidalPreadditive TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis

variable {A : Raw} (B : A.Basis)

theorem PV (a : A.Label) (i : A.Index) :
    B.P a ≫ B.V i = Tensor.delta a (A.c i) • B.V i := by
  rw [V, ← CategoryTheory.Category.assoc, B.Pj, Linear.smul_comp]

theorem VP₁ (i : A.Index) (a : A.Label) :
    B.V i ≫ B.P a ▷ A.G = Tensor.delta (A.a i) a • B.V i := by
  simp only [V, CategoryTheory.Category.assoc, tensorHom_comp_whiskerRight, B.jP]
  by_cases he : A.a i = a <;> simp [Tensor.delta, he]

theorem VP₂ (i : A.Index) (a : A.Label) :
    B.V i ≫ A.G ◁ B.P a = Tensor.delta (A.b i) a • B.V i := by
  simp only [V, CategoryTheory.Category.assoc, tensorHom_comp_whiskerLeft, B.jP]
  by_cases he : A.b i = a <;> simp [Tensor.delta, he]

theorem V_eq {i : A.Index} {a b c : A.Label} (he : A.ch i = (a,b,c)) :
    B.V i = dagger (B.j c) ≫ B.v a b c i ≫ (B.j a ⊗ₘ B.j b) := by
  obtain ⟨rfl, rfl, rfl⟩ :
      A.a i = a ∧ A.b i = b ∧ A.c i = c := by
    simp [Raw.a, Raw.b, Raw.c, he]
  rfl

private theorem VV_zero {i j : A.Index} (hne : A.ch i ≠ A.ch j) :
    B.V i ≫ dagger (B.V j) = 0 := by
  by_cases ha : A.a i = A.a j
  · by_cases hb : A.b i = A.b j
    · have hc : A.c i ≠ A.c j := fun h => hne (Prod.ext ha (Prod.ext hb h))
      let f := B.v (A.a i) (A.b i) (A.c i) i ≫ (B.j (A.a i) ⊗ₘ B.j (A.b i))
      let g := B.v (A.a j) (A.b j) (A.c j) j ≫ (B.j (A.a j) ⊗ₘ B.j (A.b j))
      change (dagger (B.j _) ≫ f) ≫ dagger (dagger (B.j _) ≫ g) = 0
      rw [dagger_comp, CategoryTheory.Category.assoc,
        ← CategoryTheory.Category.assoc f, B.disjoint hc (f ≫ dagger g)]
      simp
    · simp only [V, dagger_comp, dagger_tensorHom, CategoryTheory.Category.assoc,
        ← CategoryTheory.Category.assoc (B.j _ ⊗ₘ B.j _) (dagger (B.j _) ⊗ₘ dagger (B.j _)),
        tensorHom_comp_tensorHom, B.jj_ne hb, tensor_zero, Limits.zero_comp, Limits.comp_zero]
  · simp only [V, dagger_comp, dagger_tensorHom, CategoryTheory.Category.assoc,
      ← CategoryTheory.Category.assoc (B.j _ ⊗ₘ B.j _) (dagger (B.j _) ⊗ₘ dagger (B.j _)),
      tensorHom_comp_tensorHom, B.jj_ne ha, zero_tensor, Limits.zero_comp, Limits.comp_zero]

theorem VV (i j : A.Index) :
    B.V i ≫ dagger (B.V j) = Tensor.delta i j • B.P (A.c i) := by
  by_cases he : A.ch i = A.ch j
  · rw [B.V_eq (i := i) (a := A.a i) (b := A.b i) (c := A.c i) rfl,
      B.V_eq (i := j) he.symm, dagger_comp, dagger_comp, dagger_tensorHom, dagger_dagger]
    simp only [CategoryTheory.Category.assoc]
    rw [← CategoryTheory.Category.assoc (B.j _ ⊗ₘ B.j _), tensorHom_comp_tensorHom,
      B.jj, B.jj, id_tensorHom_id, CategoryTheory.Category.id_comp,
      ← CategoryTheory.Category.assoc (B.v _ _ _ _), B.vv, ite_eq_left rfl,
      Linear.smul_comp, Linear.comp_smul, CategoryTheory.Category.id_comp]
    rfl
  · rw [B.VV_zero he, Tensor.delta, ite_eq_right (fun h => he (congrArg A.ch h)), zero_smul]


private def block (a b : A.Label) (i : A.Index) : A.S (A.c i) ⟶ A.G ⊗ A.G :=
  B.v a b (A.c i) i ≫ (B.j a ⊗ₘ B.j b)

private theorem sum_block (a b : A.Label) :
    (∑ i, dagger (B.block a b i) ≫ B.block a b i) = B.P a ⊗ₘ B.P b := by
  simp only [block, dagger_comp, CategoryTheory.Category.assoc]
  simp only [← CategoryTheory.Category.assoc (dagger (B.v _ _ _ _)) (B.v _ _ _ _),
    ← Preadditive.comp_sum, ← Preadditive.sum_comp, B.full, CategoryTheory.Category.id_comp,
    dagger_tensorHom, tensorHom_comp_tensorHom, P]

private theorem block_support {a b : A.Label} {i : A.Index} (h : B.block a b i ≠ 0) :
    A.a i = a ∧ A.b i = b := by
  have hn : B.v a b (A.c i) i ≠ 0 := by
    intro hz
    exact h (by rw [block, hz, Limits.zero_comp])
  constructor
  · exact congrArg Prod.fst (B.support hn)
  · exact congrArg (fun t => t.2.1) (B.support hn)

private theorem block_proj (i : A.Index) :
    (∑ a, ∑ b, dagger (B.block a b i) ≫ B.block a b i) = dagger (B.V i) ≫ B.V i := by
  rw [Finset.sum_eq_single (A.a i), Finset.sum_eq_single (A.b i)]
  · change _ = dagger (dagger (B.j (A.c i)) ≫ B.block (A.a i) (A.b i) i) ≫
      dagger (B.j (A.c i)) ≫ B.block (A.a i) (A.b i) i
    rw [dagger_comp, dagger_dagger, CategoryTheory.Category.assoc, B.jj_assoc]
  · intro b _ hb
    have hz : B.block (A.a i) b i = 0 := by_contra fun hn => hb (B.block_support hn).2.symm
    rw [hz, Limits.comp_zero]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    have hz : B.block a b i = 0 := by_contra fun hn => ha (B.block_support hn).1.symm
    rw [hz, Limits.comp_zero]
  · simp

theorem sumV : (∑ i, dagger (B.V i) ≫ B.V i) = 𝟙 _ := by
  simp_rw [← B.block_proj]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  simp only [B.sum_block, ← tensor_sum, ← sum_tensor, B.sumP, id_tensorHom_id]

/-- The global fusion operators satisfy the orthogonality and resolution identities. -/
theorem orth : B.fusion.Orthogonal where
  P_ne := B.P_ne
  P_dagger := B.P_dagger
  PP := B.PP
  sumP := B.sumP
  schur := B.schur_P
  VV := B.VV
  sumV := B.sumV
  VP₁ := B.VP₁
  VP₂ := B.VP₂
  PV := B.PV
  unitary_braid := A.braid_unitary _ _

end UMTC.Foundation.Raw.Basis
